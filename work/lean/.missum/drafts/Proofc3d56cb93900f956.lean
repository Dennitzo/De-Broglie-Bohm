import Mathlib
open BigOperators
open Complex
open ComplexConjugate

-- Kernidentität der Bohmschen Geschwindigkeit:
-- Für z ≠ 0 gilt  conj(z) * w / normSq(z) = w / z   (als komplexe Zahl).
theorem conj_mul_div_normSq (z w : ℂ) (hz : z ≠ 0) :
    Complex.conj z * w / Complex.normSq z = w / z := by
  -- normSq z = z * conj z; mit z ≠ 0 ist 1/normSq z = 1/(z*conj z)
  -- und conj z / (z * conj z) = 1/z.
  have hz' : Complex.normSq z ≠ 0 := by
    exact Complex.normSq_ne_zero.mpr hz
  calc
    Complex.conj z * w / Complex.normSq z
        = Complex.conj z * w / (z * Complex.conj z) := by
            rw [← Complex.normSq_eq_mul_conj]
    _ = w / z := by
            field_simp [hz]
            ring

-- Folgerung: Im(conj(z)*w)/normSq(z) = Im(w/z) für z ≠ 0.
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    Complex.im (Complex.conj z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [← Complex.div_eq_mul_inv]
  rw [← conj_mul_div_normSq z w hz]

-- Paraxiale Führung:  Im(u*·∂_y u)/(k·|u|²) = Im(∂_y u/u)/k  für u ≠ 0, k ≠ 0.
theorem paraxial_velocity (u du : ℂ) (k : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    Complex.im (Complex.conj u * du) / (k * Complex.normSq u) = Complex.im (du / u) / k := by
  have h := bohm_velocity_identity u du hu
  -- (conj u * du)/normSq u = du / u, also links = Im(du/u)/k
  rw [← Complex.div_eq_mul_inv]
  calc
    Complex.im (Complex.conj u * du) / (k * Complex.normSq u)
        = (Complex.im (Complex.conj u * du) / Complex.normSq u) / k := by
            field_simp [hk]
    _ = Complex.im (du / u) / k := by
            rw [← Complex.div_eq_mul_inv]
            rw [← h]
            rw [Complex.div_eq_mul_inv]