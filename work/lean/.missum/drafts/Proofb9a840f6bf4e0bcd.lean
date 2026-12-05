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
    (hSwap : ∫ h, condDensity Ψ h = ∫ h f, Complex.normSq (Ψ (h, f)))
    (hΨ : ∫ h f, Complex.normSq (Ψ (h, f)) = 1) :
    ∫ h, condDensity Ψ h = 1 := by
  exact hSwap.trans hΨ

end ConditionalDensity