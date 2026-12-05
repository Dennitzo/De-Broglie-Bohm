import Mathlib

/-- Antisymmetrie des Imaginärteils: Im(z̄w) = -Im(z w̄) für alle komplexen z, w. -/
theorem bohm_velocity_antisymmetry (z w : ℂ) :
    (star z * w).im = - (z * star w).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring