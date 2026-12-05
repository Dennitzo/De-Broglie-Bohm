import Mathlib
open Complex
open BigOperators

-- Bohmsche Geschwindigkeit: Im(conj(z)·w)/|z|² = Im(w/z) für z≠0
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    Complex.im (star z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [Complex.div_im]
  rw [Complex.normSq_apply]
  rw [Complex.star_def]
  simp [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
  field_simp [hz]
  ring