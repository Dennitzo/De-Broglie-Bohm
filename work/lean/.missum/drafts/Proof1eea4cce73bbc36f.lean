import Mathlib
open Complex
open BigOperators

-- Kernidentität: für z≠0 gilt  conj(z)·w / (z·conj(z)) = w/z
theorem conj_mul_div_mul (z w : ℂ) (hz : z ≠ 0) :
    star z * w / (z * star z) = w / z := by
  field_simp [hz]
  ring

-- Bohmsche Geschwindigkeit: Im(conj(z)·w)/|z|² = Im(w/z) für z≠0
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    Complex.im (star z * w) / (z * star z) = Complex.im (w / z) := by
  rw [← conj_mul_div_mul z w hz]

-- Paraxiale Führung: Im(u*·du)/(k·|u|²) = Im(du/u)/k für u≠0, k≠0
theorem paraxial_velocity (u du : ℂ) (k : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    Complex.im (star u * du) / (k * (u * star u)) = Complex.im (du / u) / k := by
  have h := bohm_velocity_identity u du hu
  calc
    Complex.im (star u * du) / (k * (u * star u))
        = (Complex.im (star u * du) / (u * star u)) / k := by
            field_simp [hk]
    _ = Complex.im (du / u) / k := by
            rw [← h]