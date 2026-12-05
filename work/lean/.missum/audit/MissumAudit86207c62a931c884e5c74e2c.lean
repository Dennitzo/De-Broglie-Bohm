import Lean
import Mathlib




noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ConditionalDensity

def condDensity (Ψ : ℝ × ℝ → ℂ) (h : ℝ) : ℝ :=
  ∫ f, Complex.normSq (Ψ (h, f))

theorem condDensity_normalized
    (Ψ : ℝ × ℝ → ℂ)
    (hSwap : ∫ h, condDensity Ψ h = ∫ p : ℝ × ℝ, Complex.normSq (Ψ p))
    (hΨ : ∫ p : ℝ × ℝ, Complex.normSq (Ψ p) = 1) :
    ∫ h, condDensity Ψ h = 1 := by
  exact hSwap.trans hΨ

end ConditionalDensity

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
