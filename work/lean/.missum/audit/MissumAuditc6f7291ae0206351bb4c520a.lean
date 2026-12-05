import Lean
import Mathlib


/-! Sonde: Index­typ Nat statt Fin, damit die Entscheidung `j = i` aus `d_X`
reduzierbar wird. Paarstruktur `(0,2)` und `(1,3)`; mit

  f = X2 X1 - X0 X3 ,   g = (1/2) X0 X2 - (1/3) X3

ist von Hand

  {f,g} = (-X3)(X0/2) - (X1)(X2/2) + (X2)(-1/3) - (-X0)(0)
        = -X0 X3/2 - X1 X2/2 - X2/3 .
-/

noncomputable section

open MvPolynomial

namespace ProbeN

abbrev R := MvPolynomial Nat ℚ

def d (i : Nat) : R → R := fun p => (pderiv i) p

theorem d_X (i j : Nat) : d i (X j) = (if j = i then (1 : R) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C (i : Nat) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul (i : Nat) (f g : R) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_add (i : Nat) (f g : R) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub (i : Nat) (f g : R) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem sondeA : (if (2 : Nat) = 9 then (1 : R) else 0) = 0 := by
  simp only [reduceIte]

theorem sondeB : (if (2 : Nat) = 2 then (1 : R) else 0) = 1 := by
  simp only [reduceIte]

def pb (f g : R) : R :=
  (d 0 f * d 2 g - d 2 f * d 0 g) + (d 1 f * d 3 g - d 3 f * d 1 g)

def fu : R := X 2 * X 1 - X 0 * X 3

def gu : R := C (1 / 2) * X 0 * X 2 - C (1 / 3) * X 3

theorem sondeC :
    pb fu gu = -(C (1 / 2) * X 0 * X 3) - C (1 / 2) * X 1 * X 2 - C (1 / 3) * X 2 := by
  unfold pb fu gu
  simp only [d_X, d_C, d_sub, d_mul, reduceIte]
  ring_nf

theorem sondeD : pb gu gu = 0 := by
  unfold pb gu
  simp only [d_X, d_C, d_sub, d_mul, reduceIte]
  ring_nf

theorem sondeE :
    MvPolynomial.eval (fun i : Nat => if i = 2 then (1 : ℚ) else 0) (pb fu gu) =
      -(1 / 3 : ℚ) := by
  rw [sondeC]
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, reduceIte]
  norm_num

end ProbeN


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
