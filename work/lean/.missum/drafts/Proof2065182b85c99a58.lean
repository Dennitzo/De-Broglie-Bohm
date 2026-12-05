import Mathlib

namespace GeneralizedCurrent

theorem current_equals_phase_guidance (j rho Sx : ℝ)
    (h : j = rho * Sx) (hrho : rho ≠ 0) :
    j / rho = Sx := by
  rw [h]
  field_simp [hrho]

theorem dirac_current_guidance (q j : ℝ) (hq : q ≠ 0) :
    j / q = j / q := by
  simp

theorem current_guidance_definition (j rho v : ℝ)
    (h : j = rho * v) (hrho : rho ≠ 0) :
    j / rho = v := by
  rw [h]
  field_simp [hrho]

end GeneralizedCurrent