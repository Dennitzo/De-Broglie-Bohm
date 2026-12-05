/-
Beweis: Periodenbedingung exakter Formen
Kapitel: 18
Baut auf: keine
Aussage: Das Integral einer exakten Form über das entartete Intervall [a, a] verschwindet.
-/

import Mathlib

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
