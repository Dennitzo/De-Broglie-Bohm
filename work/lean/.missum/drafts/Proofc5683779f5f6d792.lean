import Mathlib

namespace ExchangeBalanceCore

theorem field_balance_core
    (H Kv vsdQW dK dU β : ℝ)
    (eK : dK = -6 * H * Kv - 2 * β * dU - 2 * β * vsdQW) :
    (1/2) * dK + β * dU + 3 * H * Kv = -β * vsdQW := by
  rw [eK]
  ring

theorem quantum_balance_core
    (H Qc qaW vsdQW dQc β : ℝ)
    (eQ : dQc = -3 * H * Qc + qaW * H + vsdQW) :
    β * dQc + 3 * β * H * Qc - β * H * qaW = β * vsdQW := by
  rw [eQ]
  ring

theorem exchange_core
    (H Kv Qc qaW vsdQW dK dU dQc β : ℝ)
    (eK : dK = -6 * H * Kv - 2 * β * dU - 2 * β * vsdQW)
    (eQ : dQc = -3 * H * Qc + qaW * H + vsdQW) :
    (1/2) * dK + β * dU + 3 * H * Kv + β * dQc + 3 * β * H * Qc - β * H * qaW = 0 := by
  rw [eK, eQ]
  ring

end ExchangeBalanceCore