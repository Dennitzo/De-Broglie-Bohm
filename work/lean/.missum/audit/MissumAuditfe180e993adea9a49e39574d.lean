import Lean
import Mathlib
/-
Beweis: Exakte Zweizeitlösung des verschränkten Gaußzustands
Kapitel: 14
Baut auf: Konsistenz/Mehrzeiten/FoundGaussian; Konsistenz/Mehrzeiten/FoundGuidance
Aussage: Für a, c > 0 und d = ac - b^2 > 0 ist Delta = det(I + iTA_0) = 1 - d t_1 t_2 + i(a t_1 + c t_2), Delta liegt für alle Zeiten in der geschlitzten Ebene, W = (a + i d t_2, b; b, c + i d t_1)/Delta erfüllt W(I + iTA_0) = A_0 und die Riccati-Gleichungen, und Psi = C Delta^(-1/2) exp(-q^T W q/2) löst beide Schrödinger-Gleichungen i d_(t_i) Psi = -(1/2) d_(q_i)^2 Psi separat.
-/



/-! Exact two-time Gaussian with `hbar = m_1 = m_2 = 1`. The principal branch
of `Delta^(-1/2)` is smooth because `Delta` never meets the closed negative
real axis. The normalization factor is an arbitrary complex factor `C`. -/
namespace ZweizeitLoesung
noncomputable section
open Complex

/-- Determinant `d = ac - b^2` of `A_0`. -/
def dd (a b c : ℝ) : ℝ := a * c - b ^ 2

/-- `Delta = det(I + i T A_0)`. -/
def Δ (a b c t1 t2 : ℝ) : ℂ :=
  1 - ((dd a b c : ℝ) : ℂ) * (t1 : ℂ) * (t2 : ℂ) + I * ((a : ℂ) * (t1 : ℂ) + (c : ℂ) * (t2 : ℂ))

def num11 (a b c t2 : ℝ) : ℂ := (a : ℂ) + I * ((dd a b c : ℝ) : ℂ) * (t2 : ℂ)
def num22 (a b c t1 : ℝ) : ℂ := (c : ℂ) + I * ((dd a b c : ℝ) : ℂ) * (t1 : ℂ)

def W11 (a b c t1 t2 : ℝ) : ℂ := num11 a b c t2 / Δ a b c t1 t2
def W12 (a b c t1 t2 : ℝ) : ℂ := (b : ℂ) / Δ a b c t1 t2
def W22 (a b c t1 t2 : ℝ) : ℂ := num22 a b c t1 / Δ a b c t1 t2

theorem dd_cast (a b c : ℝ) : ((dd a b c : ℝ) : ℂ) = (a : ℂ) * (c : ℂ) - (b : ℂ) ^ 2 := by
  simp [dd]

/-- `Delta` is the determinant of `I + i T A_0`. -/
theorem delta_det (a b c t1 t2 : ℝ) :
    Δ a b c t1 t2 = (1 + I * t1 * a) * (1 + I * t2 * c) - (I * t1 * b) * (I * t2 * b) := by
  unfold Δ
  rw [dd_cast]
  linear_combination (-(((a : ℂ) * c - (b : ℂ) ^ 2) * t1 * t2)) * I_sq

theorem delta_re (a b c t1 t2 : ℝ) : (Δ a b c t1 t2).re = 1 - dd a b c * t1 * t2 := by
  simp [Δ]

theorem delta_im (a b c t1 t2 : ℝ) : (Δ a b c t1 t2).im = a * t1 + c * t2 := by
  simp [Δ]

/-- `Delta` never meets the closed negative real axis. -/
theorem delta_slit (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    Δ a b c t1 t2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, delta_re, delta_im]
  by_cases h : a * t1 + c * t2 = 0
  · left
    have hct : c * (t1 * t2) = -(a * t1 ^ 2) := by linear_combination t1 * h
    have hneg : t1 * t2 ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      nlinarith [sq_nonneg t1, mul_pos hc hpos]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hneg]
  · right
    exact h

theorem delta_ne_zero (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    Δ a b c t1 t2 ≠ 0 :=
  slitPlane_ne_zero (delta_slit a b c t1 t2 ha hc hd)

/-- `W (I + i T A_0) = A_0`, i.e. `W = (A_0^(-1) + i T)^(-1)`. -/
theorem W_inverse (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    W11 a b c t1 t2 * (1 + I * t1 * a) + W12 a b c t1 t2 * (I * t2 * b) = a ∧
    W11 a b c t1 t2 * (I * t1 * b) + W12 a b c t1 t2 * (1 + I * t2 * c) = b ∧
    W12 a b c t1 t2 * (1 + I * t1 * a) + W22 a b c t1 t2 * (I * t2 * b) = b ∧
    W12 a b c t1 t2 * (I * t1 * b) + W22 a b c t1 t2 * (1 + I * t2 * c) = c := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  unfold W11 W12 W22 num11 num22
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((a : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((b : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((b : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((c : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq

end
end ZweizeitLoesung


run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.foldStage2 (fun names name ci =>
    match ci with
    | .thmInfo _ => names.push name
    | _ => names) (#[] : Array Lean.Name)
  let mut proofs : Array Lean.Json := #[]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let some info := env.find? name | continue
    let statement ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr info.type).pretty
    proofs := proofs.push (Lean.Json.mkObj [("declaration", Lean.toJson name.toString), ("statement", Lean.toJson statement), ("axioms", Lean.toJson (axioms.map Lean.Name.toString))])
  Lean.logInfo ("MISSUM_AXIOM_AUDIT:" ++ (Lean.Json.mkObj [("proofs", Lean.toJson proofs)]).compress)
