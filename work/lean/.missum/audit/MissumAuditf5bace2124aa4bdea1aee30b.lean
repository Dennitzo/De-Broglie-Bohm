import Lean
import Mathlib


/-! Sonde: schliessen Polynomidentitaeten fuer formale Ableitungen und Poisson-Klammern
direkt per `decide` (Entscheidbarkeit des Polynomrings), ohne simp-Listen?

Paarstruktur: `(0,2)` und `(1,3)`. Mit
f = X2 X1 - X0 X3 und g = (1/2) X0 X2 - (1/3) X3 ist

  {f,g} = (d0 f d2 g - d2 f d0 g) + (d1 f d3 g - d3 f d1 g)
        = ( (-X3)(X0/2) - (X1)(X2/2) ) + ( (X2)(-1/3) - (-X0)(0) )
        = -X0 X3/2 - X1 X2/2 - X2/3 .
-/

noncomputable section

open MvPolynomial

namespace Probe

abbrev R := MvPolynomial (Fin 4) ℚ

def d (i : Fin 4) : R → R := fun p => (pderiv i) p

def pb (f g : R) : R :=
  (d 0 f * d 2 g - d 2 f * d 0 g) + (d 1 f * d 3 g - d 3 f * d 1 g)

def f : R := X 2 * X 1 - X 0 * X 3

def g : R := C (1 / 2) * X 0 * X 2 - C (1 / 3) * X 3

theorem sondiere_kanonisch : pb (X 0) (X 2) = 1 := by decide

theorem sondiere_klammer :
    pb f g = -(C (1 / 2) * X 0 * X 3) - C (1 / 2) * X 1 * X 2 - C (1 / 3) * X 2 := by decide

theorem sondiere_selbstklammer : pb g g = 0 := by decide

theorem sondiere_ungleich_null : pb f g ≠ 0 := by decide

theorem sondiere_auswertung :
    MvPolynomial.eval (fun i : Fin 4 => if i = 2 then (1 : ℚ) else 0) (pb f g) =
      -(1 / 3 : ℚ) := by decide

end Probe


run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.foldStage2 (fun names name ci =>
    match ci with
    | .thmInfo _ => names.push name
    | _ => names) (#[] : Array Lean.Name)
  let mut proofs : Array Lean.Json := #[]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let some info := env.find? name | continue
    let statement ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr info.type).pretty
    proofs := proofs.push (Lean.Json.mkObj [("declaration", Lean.toJson name.toString), ("statement", Lean.toJson statement), ("axioms", Lean.toJson (axioms.map Lean.Name.toString))])
  Lean.logInfo ("MISSUM_AXIOM_AUDIT:" ++ (Lean.Json.mkObj [("proofs", Lean.toJson proofs)]).compress)
