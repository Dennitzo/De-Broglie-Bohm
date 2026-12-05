import Lean
import Mathlib
/-
Beweis: Gegenbeispiel des Entscheidungstors zur lokalen Impulsconstraint
Kapitel: 19
Baut auf: Funktional/Konform/KonformeImpulsconstraint
Aussage: Für den einzigen Sinusmodus phi = q sin x und p_phi = p sin x ist die materielle Impulsconstraintdichte p q sin x cos x gleich (p q/2) sin 2x, ihr Integral über eine Periode verschwindet, ihr Wert bei x = pi/4 ist p q/2 und damit für p q ungleich 0 nicht null, und für p = 0,7 und q = 1,3 ist dieser Wert 0,455.
-/



noncomputable section

open Real

namespace Entscheidungstor

theorem dichte_umformung (p q x : ℝ) : p * q * sin x * cos x = p * q / 2 * sin (2 * x) := by
  rw [sin_two_mul]
  ring

/-- Das Integral der lokalen Dichte ueber den Kreis ist null: die homogene Projektion sieht
nur dieses Integral. -/
theorem integral_null (p q : ℝ) : ∫ x in (0:ℝ)..2 * π, p * q * sin x * cos x = 0 := by
  have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * π) (f := sin) (f' := cos)
    (g := fun u => p * q * u) (fun x _ => Real.hasDerivAt_sin x) (by fun_prop) (by fun_prop)
  simp only [Function.comp, sin_two_pi, sin_zero, intervalIntegral.integral_same] at this
  exact this

theorem wert_pi_viertel (p q : ℝ) : p * q * sin (π / 4) * cos (π / 4) = p * q / 2 := by
  rw [sin_pi_div_four, cos_pi_div_four]
  have h : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  linear_combination p * q / 4 * h

/-- Die lokale Dichte verschwindet nicht, sobald `p q` nicht null ist. -/
theorem lokal_nicht_null (p q : ℝ) (h : p * q ≠ 0) : p * q * sin (π / 4) * cos (π / 4) ≠ 0 := by
  rw [wert_pi_viertel]
  exact div_ne_zero h two_ne_zero

theorem zahlenwert : (7 / 10 : ℝ) * (13 / 10) / 2 = 455 / 1000 := by
  norm_num

end Entscheidungstor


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
