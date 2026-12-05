import Lean
import Mathlib


namespace PlanProbe

/-!
Machbarkeitsprobe fuer die formale Absicherung der Stromrekursion.

Ausgangspunkt ist die Identitaet, dass u * v'' - v * u'' die totale Ableitung
von u * v' - v * u' ist. Hoehere Stufen derselben Rekursion erzeugen die Stroeme
zu Differentialoperatoren hoeherer Ordnung. Formulierung mit Funktions-
subtraktion, weil das Ableitungsmuster dieser Mathlib-Fassung dieser Form folgt.
-/

theorem wronskian_second_derivative
    (u v : ℝ → ℝ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (h2u : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (h2v : DifferentiableAt ℝ (deriv v) x) :
    deriv ((fun y => u y * deriv v y) - fun y => v y * deriv u y) x
      = u x * deriv (deriv v) x - v x * deriv (deriv u) x := by
  have h1 : HasDerivAt (fun y => u y * deriv v y)
      (deriv u x * deriv v x + u x * deriv (deriv v) x) x :=
    hu.hasDerivAt.mul h2v.hasDerivAt
  have h2 : HasDerivAt (fun y => v y * deriv u y)
      (deriv v x * deriv u x + v x * deriv (deriv u) x) x :=
    hv.hasDerivAt.mul h2u.hasDerivAt
  have hd := h1.sub h2
  rw [hd.deriv]
  ring

end PlanProbe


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
