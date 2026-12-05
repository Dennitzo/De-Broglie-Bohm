import Mathlib
open Complex
open BigOperators

-- Kernidentität: conj(z)·w/(z·conj(z)) = w/z  für z≠0
theorem conj_mul_div_mul (z w : ℂ) (hz : z ≠ 0) :
    star z * w / (z * star z) = w / z := by
  field_simp [hz]
  ring

-- Bohmsche Geschwindigkeit: Im(conj(z)·w)/|z|² = Im(w/z) für z≠0
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    Complex.im (star z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [Complex.normSq_def]
  -- normSq z = z*star z als komplexe Zahl; Division durch reell ist komponentenweise
  rw [← Complex.div_eq_mul_inv]
  rw [← conj_mul_div_mul z w hz]