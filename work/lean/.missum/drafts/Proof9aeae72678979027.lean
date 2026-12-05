import Mathlib
open Complex
open BigOperators

theorem conj_mul_div_normSq (z w : ℂ) (hz : z ≠ 0) :
    star z * w / Complex.normSq z = w / z := by
  rw [Complex.normSq_eq_mul_conj]
  field_simp [hz]
  ring