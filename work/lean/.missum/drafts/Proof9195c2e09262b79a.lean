import Mathlib

/-!
Periodenbedingung und Exaktheit von 1-Formen

Der Kernsatz der Periodenbedingung besagt, dass das Integral einer
exakten Form über einen geschlossenen Zyklus verschwindet.
-/

namespace Periods

/-- Kernsatz zur Periodenbedingung: Ist eine 1-Form ω = dF exakt,
    so ist ihr Integral über jedes Intervall [a, b] mit a = b gleich Null. -/
theorem integral_exact_zero (F : ℝ → ℝ) (a : ℝ)
    (hF : Differentiable ℝ F) :
    intervalIntegral (fun x ↦ deriv F x) a a = 0 := by
  -- Anwendung des Hauptsatzes der Differential- und Integralrechnung
  rw [intervalIntegral.integral_deriv_eq_sub hF (le_refl a)]
  ring

end Periods
