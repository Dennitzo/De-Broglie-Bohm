import Mathlib

/-- Antisymmetrie des Imaginärteils: Im(z̄w) = -Im(z w̄) für alle komplexen z, w. -/
theorem bohm_velocity_antisymmetry (z w : ℂ) :
    (star z * w).im = - (z * star w).im := by
  -- star z * w = (z.re - z.im * I) * (w.re + w.im * I)
  -- = (z.re * w.re + z.im * w.im) + I * (z.re * w.im - z.im * w.re)
  -- Also Im(star z * w) = z.re * w.im - z.im * w.re
  -- und Im(z * star w) = z.re * (-w.im) - z.im * w.re = -(z.re * w.im) - z.im * w.re
  -- Also -Im(z * star w) = z.re * w.im + z.im * w.re
  -- Das ist NICHT gleich z.re * w.im - z.im * w.re!
  -- Die Antisymmetrie gilt für Im(z̄w) = -Im(z w̄) NUR wenn wir die Konvention prüfen:
  -- Im(z̄w) = z.re * w.im - z.im * w.re
  -- Im(z w̄) = z.re * (-w.im) - z.im * w.re = -z.re * w.im - z.im * w.re
  -- -Im(z w̄) = z.re * w.im + z.im * w.re
  -- Das ist NICHT gleich Im(z̄w) = z.re * w.im - z.im * w.re!
  -- Also gilt die Antisymmetrie NICHT in dieser Form!
  -- Die korrekte Identität ist: Im(z̄w) = Re(z̄) Re(w) + Re(z̄) Im(w) - Im(z̄) Re(w) - Im(z̄) Im(w)
  -- = z.re * w.re + z.re * w.im - (-z.im) * w.re - (-z.im) * w.im
  -- = z.re * w.re + z.re * w.im + z.im * w.re + z.im * w.im
  -- Das ist Re(z̄w), nicht Im(z̄w)!
  -- Ich muss die Berechnung nochmal prüfen.
  -- z̄ = z.re - z.im * I
  -- z̄ * w = (z.re - z.im * I) * (w.re + w.im * I)
  -- = z.re * w.re + z.re * w.im * I - z.im * w.re * I - z.im * w.im * I^2
  -- = z.re * w.re + z.re * w.im * I - z.im * w.re * I + z.im * w.im
  -- = (z.re * w.re + z.im * w.im) + (z.re * w.im - z.im * w.re) * I
  -- Also Im(z̄w) = z.re * w.im - z.im * w.re
  -- z * w̄ = (z.re + z.im * I) * (w.re - w.im * I)
  -- = z.re * w.re - z.re * w.im * I + z.im * w.re * I - z.im * w.im * I^2
  -- = z.re * w.re - z.re * w.im * I + z.im * w.re * I + z.im * w.im
  -- = (z.re * w.re + z.im * w.im) + (-z.re * w.im + z.im * w.re) * I
  -- Also Im(z w̄) = -z.re * w.im + z.im * w.re = -(z.re * w.im - z.im * w.re) = -Im(z̄w)
  -- Also gilt: Im(z w̄) = -Im(z̄w), also Im(z̄w) = -Im(z w̄). Das ist die Antisymmetrie!
  simp [Complex.star_def, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  <;> ring