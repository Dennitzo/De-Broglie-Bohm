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
      rcases le_or_gt (t1 * t2) 0 with h' | h'
      · exact h'
      · nlinarith [sq_nonneg t1, mul_pos hc h']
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
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((a : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((b : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((b : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
    unfold Δ
    rw [dd_cast]
    linear_combination ((c : ℂ) * t1 * t2 * ((a : ℂ) * c - (b : ℂ) ^ 2)) * I_sq

theorem ofReal_line (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
  (hasDerivAt_id t).ofReal_comp

/-- `d Delta / d t_1 = i (a + i d t_2)`. -/
theorem delta_deriv1 (a b c t1 t2 : ℝ) :
    HasDerivAt (fun s => Δ a b c s t2) (I * num11 a b c t2) t1 := by
  have hs := ofReal_line t1
  have h := (((hs.const_mul ((dd a b c : ℝ) : ℂ)).mul_const (t2 : ℂ)).const_sub 1).add
    (((hs.const_mul (a : ℂ)).add_const ((c : ℂ) * (t2 : ℂ))).const_mul I)
  refine h.congr_deriv ?_
  unfold num11
  linear_combination (-(((dd a b c : ℝ) : ℂ) * (t2 : ℂ))) * I_sq

/-- Riccati equation `d W_11 / d t_1 = -i W_11^2`. -/
theorem W11_deriv (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => W11 a b c s t2) (-I * W11 a b c t1 t2 ^ 2) t1 := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  have h := (hasDerivAt_const t1 (num11 a b c t2)).div (delta_deriv1 a b c t1 t2) hΔ
  refine h.congr_deriv ?_
  rw [W11, div_pow, mul_div_assoc']
  congr 1
  ring

/-- Riccati equation `d W_12 / d t_1 = -i W_11 W_12`. -/
theorem W12_deriv (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => W12 a b c s t2) (-I * W11 a b c t1 t2 * W12 a b c t1 t2) t1 := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  have h := (hasDerivAt_const t1 (b : ℂ)).div (delta_deriv1 a b c t1 t2) hΔ
  refine h.congr_deriv ?_
  rw [W11, W12, show -I * (num11 a b c t2 / Δ a b c t1 t2) * ((b : ℂ) / Δ a b c t1 t2) =
    (-I * num11 a b c t2 * b) / Δ a b c t1 t2 ^ 2 by ring]
  congr 1
  ring

/-- Riccati equation `d W_22 / d t_1 = -i W_12^2`. -/
theorem W22_deriv (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => W22 a b c s t2) (-I * W12 a b c t1 t2 ^ 2) t1 := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  have hn : HasDerivAt (fun s => num22 a b c s) (I * ((dd a b c : ℝ) : ℂ)) t1 := by
    have h := ((ofReal_line t1).const_mul (I * ((dd a b c : ℝ) : ℂ))).const_add (c : ℂ)
    exact h.congr_deriv (by ring)
  have h := hn.div (delta_deriv1 a b c t1 t2) hΔ
  refine h.congr_deriv ?_
  rw [W12, div_pow, mul_div_assoc']
  congr 1
  unfold Δ num11 num22
  rw [dd_cast]
  linear_combination (-I * ((a : ℂ) * c - (b : ℂ) ^ 2) ^ 2 * t1 * t2) * I_sq

/-- Gaussian exponent `-(q^T W q)/2`. -/
def expo (a b c t1 t2 x y : ℝ) : ℂ :=
  -(W11 a b c t1 t2 * (x : ℂ) ^ 2 + 2 * W12 a b c t1 t2 * ((x : ℂ) * (y : ℂ)) +
    W22 a b c t1 t2 * (y : ℂ) ^ 2) / 2

/-- Two-time wave function `Psi = C Delta^(-1/2) exp(-(q^T W q)/2)`. -/
def Ψ (C : ℂ) (a b c t1 t2 x y : ℝ) : ℂ :=
  C * Δ a b c t1 t2 ^ (-(1 / 2 : ℂ)) * cexp (expo a b c t1 t2 x y)

theorem prefactor_deriv (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => Δ a b c s t2 ^ (-(1 / 2 : ℂ)))
      (-(1 / 2) * I * W11 a b c t1 t2 * Δ a b c t1 t2 ^ (-(1 / 2 : ℂ))) t1 := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  have h := ((hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ))
    (delta_slit a b c t1 t2 ha hc hd)).hasDerivAt).comp t1 (delta_deriv1 a b c t1 t2)
  refine h.congr_deriv ?_
  rw [cpow_sub _ _ hΔ, cpow_one, W11]
  ring

theorem expo_time_deriv (a b c t1 t2 x y : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => expo a b c s t2 x y)
      (I / 2 * (W11 a b c t1 t2 * x + W12 a b c t1 t2 * y) ^ 2) t1 := by
  have h := ((((W11_deriv a b c t1 t2 ha hc hd).mul_const ((x : ℂ) ^ 2)).add
    (((W12_deriv a b c t1 t2 ha hc hd).const_mul 2).mul_const ((x : ℂ) * (y : ℂ)))).add
    ((W22_deriv a b c t1 t2 ha hc hd).mul_const ((y : ℂ) ^ 2))).neg.div_const 2
  exact h.congr_deriv (by ring)

theorem psi_time_deriv (C : ℂ) (a b c t1 t2 x y : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < dd a b c) :
    HasDerivAt (fun s => Ψ C a b c s t2 x y)
      ((-(1 / 2) * I * W11 a b c t1 t2 +
        I / 2 * (W11 a b c t1 t2 * x + W12 a b c t1 t2 * y) ^ 2) * Ψ C a b c t1 t2 x y) t1 := by
  have h := ((prefactor_deriv a b c t1 t2 ha hc hd).const_mul C).mul
    (expo_time_deriv a b c t1 t2 x y ha hc hd).cexp
  refine h.congr_deriv ?_
  unfold Ψ
  ring

theorem expo_space_deriv (a b c t1 t2 x y : ℝ) :
    HasDerivAt (fun z => expo a b c t1 t2 z y)
      (-(W11 a b c t1 t2 * x + W12 a b c t1 t2 * y)) x := by
  have hx := ofReal_line x
  have h := ((((hx.pow 2).const_mul (W11 a b c t1 t2)).add
    ((hx.mul_const (y : ℂ)).const_mul (2 * W12 a b c t1 t2))).add_const
    (W22 a b c t1 t2 * (y : ℂ) ^ 2)).neg.div_const 2
  exact h.congr_deriv (by ring)

theorem psi_space_deriv (C : ℂ) (a b c t1 t2 x y : ℝ) :
    HasDerivAt (fun z => Ψ C a b c t1 t2 z y)
      (-(W11 a b c t1 t2 * x + W12 a b c t1 t2 * y) * Ψ C a b c t1 t2 x y) x := by
  have h := (expo_space_deriv a b c t1 t2 x y).cexp.const_mul
    (C * Δ a b c t1 t2 ^ (-(1 / 2 : ℂ)))
  refine h.congr_deriv ?_
  unfold Ψ
  ring

theorem psi_space_second (C : ℂ) (a b c t1 t2 x y : ℝ) :
    HasDerivAt (fun z => deriv (fun w => Ψ C a b c t1 t2 w y) z)
      (((W11 a b c t1 t2 * x + W12 a b c t1 t2 * y) ^ 2 - W11 a b c t1 t2) *
        Ψ C a b c t1 t2 x y) x := by
  have heq : (fun z => deriv (fun w => Ψ C a b c t1 t2 w y) z) =
      fun z => -(W11 a b c t1 t2 * z + W12 a b c t1 t2 * y) * Ψ C a b c t1 t2 z y := by
    funext z
    exact (psi_space_deriv C a b c t1 t2 z y).deriv
  rw [heq]
  have h := ((((ofReal_line x).const_mul (W11 a b c t1 t2)).add_const
    (W12 a b c t1 t2 * (y : ℂ))).neg).mul (psi_space_deriv C a b c t1 t2 x y)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- First Schrödinger equation `i d_(t_1) Psi = -(1/2) d_(q_1)^2 Psi`. -/
theorem schroedinger_first (C : ℂ) (a b c t1 t2 q1 q2 : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < dd a b c) :
    I * deriv (fun s => Ψ C a b c s t2 q1 q2) t1 =
      -(1 / 2) * deriv (fun x => deriv (fun z => Ψ C a b c t1 t2 z q2) x) q1 := by
  rw [(psi_time_deriv C a b c t1 t2 q1 q2 ha hc hd).deriv,
    (psi_space_second C a b c t1 t2 q1 q2).deriv]
  linear_combination ((((W11 a b c t1 t2 * q1 + W12 a b c t1 t2 * q2) ^ 2 -
    W11 a b c t1 t2) * Ψ C a b c t1 t2 q1 q2) / 2) * I_sq

theorem dd_swap (a b c : ℝ) : dd c b a = dd a b c := by
  unfold dd
  ring

theorem delta_swap (a b c t1 t2 : ℝ) : Δ c b a t2 t1 = Δ a b c t1 t2 := by
  unfold Δ
  rw [dd_swap]
  ring

/-- Exchanging the two subsystems: `Psi(a,b,c; t_1,t_2; q_1,q_2) = Psi(c,b,a; t_2,t_1; q_2,q_1)`. -/
theorem psi_swap (C : ℂ) (a b c t1 t2 x y : ℝ) :
    Ψ C c b a t2 t1 y x = Ψ C a b c t1 t2 x y := by
  unfold Ψ expo W11 W12 W22 num11 num22
  rw [delta_swap, dd_swap]
  ring_nf

/-- Second Schrödinger equation `i d_(t_2) Psi = -(1/2) d_(q_2)^2 Psi`. -/
theorem schroedinger_second (C : ℂ) (a b c t1 t2 q1 q2 : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < dd a b c) :
    I * deriv (fun s => Ψ C a b c t1 s q1 q2) t2 =
      -(1 / 2) * deriv (fun x => deriv (fun z => Ψ C a b c t1 t2 q1 z) x) q2 := by
  have h1 : (fun s => Ψ C a b c t1 s q1 q2) = fun s => Ψ C c b a s t1 q2 q1 := by
    funext s
    rw [psi_swap]
  have h2 : (fun x => deriv (fun z => Ψ C a b c t1 t2 q1 z) x) =
      fun x => deriv (fun z => Ψ C c b a t2 t1 z q1) x := by
    funext x
    congr 1
    funext z
    rw [psi_swap]
  rw [h1, h2]
  exact schroedinger_first C c b a t2 t1 q2 q1 hc ha (by rw [dd_swap]; exact hd)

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
