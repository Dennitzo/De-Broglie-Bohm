import Mathlib.MeasureTheory.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue
import Mathlib.MeasureTheory.Measure.Prod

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