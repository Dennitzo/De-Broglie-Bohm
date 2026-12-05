import Mathlib
open Complex
open BigOperators

theorem bohm_velocity_identity (z w : ℂ) :
    Complex.im (star z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [Complex.div_im]
  rw [Complex.normSq_apply]
  rw [Complex.star_def]
  simp [Complex.conj_re, Complex.conj_im, Complex.mul_im]
  field_simp
  ring

-- Paraxiale Führung: Im(u*·∂u)/(k·|u|²) = Im(∂u/u)/k  für u≠0, k≠0
theorem paraxial_velocity (u du : ℂ) (k : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    Complex.im (star u * du) / (k * Complex.normSq u) = Complex.im (du / u) / k := by
  have h := bohm_velocity_identity u du
  have hn : Complex.normSq u ≠ 0 := by
    exact Complex.normSq_ne_zero.mpr hu
  calc
    Complex.im (star u * du) / (k * Complex.normSq u)
        = (Complex.im (star u * du) / Complex.normSq u) / k := by
            field_simp [hk, hn]
    _ = Complex.im (du / u) / k := by
            rw [← h]