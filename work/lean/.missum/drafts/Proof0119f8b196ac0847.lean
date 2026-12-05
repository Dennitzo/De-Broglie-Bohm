import Mathlib
open Complex
open BigOperators

-- Bohmsche Geschwindigkeit: Im(conj(z)·w)/|z|² = Im(w/z) für z≠0
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    Complex.im (star z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [Complex.normSq_apply]
  rw [Complex.div_im]
  -- star z = conj z = ⟨z.re, -z.im⟩; entfalte Produkt und Imaginaerteil
  rw [Complex.star_def]
  ring_nf