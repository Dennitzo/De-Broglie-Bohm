import Mathlib.MeasureTheory.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ConditionalDensity

def condDensity (Ψ : ℝ × ℝ → ℂ) (h : ℝ) : ℝ :=
  (∫ f, Complex.normSq (Ψ (h, f))).toReal

theorem condDensity_normalized
    (Ψ : ℝ × ℝ → ℂ)
    (hMeas : Measurable (fun p : ℝ × ℝ => Complex.normSq (Ψ p)))
    (hInt : Integrable (fun p : ℝ × ℝ => Complex.normSq (Ψ p)))
    (hΨ : ∫ h f, Complex.normSq (Ψ (h, f)) = 1) :
    ∫ h, condDensity Ψ h = 1 := by
  simp [condDensity]
  rw [← Integral.integral_integral_swap]
  exact hΨ

end ConditionalDensity