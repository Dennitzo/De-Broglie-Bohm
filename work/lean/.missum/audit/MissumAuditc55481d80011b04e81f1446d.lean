import Lean
import Mathlib
/-
Beweis: Periodenbedingung exakter Formen
Kapitel: 18
Baut auf: keine
Aussage: Das Integral einer exakten Form über das entartete Intervall [a, a] verschwindet.
-/



/-!
Periodenbedingung und Exaktheit von 1-Formen

Nur der triviale Grenzfall: das Integral von dF über das entartete
Intervall [a, a] verschwindet. Die eigentliche Kurvenaussage steht in
PeriodsCurve und PeriodenKurveMehrdim.
-/

namespace Periods

/-- Entarteter Fall: Das Integral von F' über [a, a] ist null. -/
theorem integral_exact_zero (F : ℝ → ℝ) (a : ℝ)
    (_hF : Differentiable ℝ F) :
    ∫ x in a..a, deriv F x = 0 := by
  exact intervalIntegral.integral_same

end Periods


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
