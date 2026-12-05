import Mathlib

namespace BohmTransport

theorem entropy_density_transport (q f v dq df dxq dxf Phi Phi' : ℝ)
    (hq : dq + v * dxq = 0) (hf : df + v * dxf = 0) :
    (dq * Phi + q * Phi' * df) + v * (dxq * Phi + q * Phi' * dxf) = 0 := by
  calc
    (dq * Phi + q * Phi' * df) + v * (dxq * Phi + q * Phi' * dxf)
        = Phi * (dq + v * dxq) + q * Phi' * (df + v * dxf) := by
          ring
    _ = Phi * 0 + q * Phi' * 0 := by
      rw [hq, hf]
    _ = 0 := by
      simp

theorem entropy_density_relative (q f v dq df dxq dxf : ℝ)
    (hq : dq + v * dxq = 0) (hf : df + v * dxf = 0) :
    (dq * (f * Real.log f) + q * (Real.log f + 1) * df)
        + v * (dxq * (f * Real.log f) + q * (Real.log f + 1) * dxf) = 0 := by
  exact entropy_density_transport q f v dq df dxq dxf (f * Real.log f) (Real.log f + 1) hq hf

end BohmTransport