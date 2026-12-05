import Lean
import Mathlib
/-
Beweis: Exakte Zweizeitlösung des verschränkten Gaußzustands
Kapitel: 14
Baut auf: Konsistenz/Mehrzeiten/FoundGaussian; Konsistenz/Mehrzeiten/FoundGuidance
Aussage: Für a, c > 0 und d = ac - b^2 > 0 ist Delta = det(I + iTA_0) = 1 - d t_1 t_2 + i(a t_1 + c t_2), Delta liegt für alle Zeiten in der geschlitzten Ebene, W = (a + i d t_2, b; b, c + i d t_1)/Delta erfüllt W(I + iTA_0) = A_0 und die Riccati-Gleichungen, Psi = C Delta^(-1/2) exp(-q^T W q/2) löst beide Schrödinger-Gleichungen separat; mit v = -(Im W) q gilt bei t = 0 X_i(v_j) = -d_j Q_i und [X_1, X_2] = (Kq) mit K = (-b^2, -bc; ab, b^2); Sigma = (A_0^(-1) + T A_0 T)/2 ist die Inverse von 2 Re W und erfüllt längs jeder Uhr die Transportgleichung dSigma = M Sigma + Sigma M^T; die Uhren t_(1,2)(s) = s +- (eta/pi) sin(pi s) laufen für |eta| < 1 mit Rate mindestens 1 - |eta| > 0 vorwärts.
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

/-! Initial commutator of the two transport fields from the exact solution. -/

theorem delta_zero (a b c : ℝ) : Δ a b c 0 0 = 1 := by
  simp [Δ]

theorem W_zero (a b c : ℝ) :
    W11 a b c 0 0 = a ∧ W12 a b c 0 0 = b ∧ W22 a b c 0 0 = c := by
  simp [W11, W12, W22, num11, num22, delta_zero]

theorem im_deriv {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa using this

/-- Velocity `v = d_q S = -(Im W) q`. -/
def v1 (a b c t1 t2 q1 q2 : ℝ) : ℝ := -((W11 a b c t1 t2).im * q1 + (W12 a b c t1 t2).im * q2)
def v2 (a b c t1 t2 q1 q2 : ℝ) : ℝ := -((W12 a b c t1 t2).im * q1 + (W22 a b c t1 t2).im * q2)

theorem velocity_zero (a b c q1 q2 : ℝ) : v1 a b c 0 0 q1 q2 = 0 ∧ v2 a b c 0 0 q1 q2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := W_zero a b c
  simp [v1, v2, h1, h2, h3]

/-- `X_1(v_2)` at `t = 0`: since `v = 0` there, it is `d_(t_1) v_2 = b (a q_1 + b q_2)`. -/
theorem X1_v2_initial (a b c q1 q2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => v2 a b c s 0 q1 q2) (b * (a * q1 + b * q2)) 0 := by
  obtain ⟨h1, h2, _⟩ := W_zero a b c
  have h := (((im_deriv (W12_deriv a b c 0 0 ha hc hd)).mul_const q1).add
    ((im_deriv (W22_deriv a b c 0 0 ha hc hd)).mul_const q2)).neg
  refine h.congr_deriv ?_
  rw [h1, h2]
  simp
  rw [← ofReal_pow, ofReal_re]
  ring

theorem W11_swap (a b c t1 t2 : ℝ) : W11 a b c t1 t2 = W22 c b a t2 t1 := by
  unfold W11 W22 num11 num22
  rw [delta_swap, dd_swap]

theorem W12_swap (a b c t1 t2 : ℝ) : W12 a b c t1 t2 = W12 c b a t2 t1 := by
  unfold W12
  rw [delta_swap]

/-- `X_2(v_1)` at `t = 0`: `d_(t_2) v_1 = b (b q_1 + c q_2)`. -/
theorem X2_v1_initial (a b c q1 q2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => v1 a b c 0 s q1 q2) (b * (b * q1 + c * q2)) 0 := by
  have hd' : 0 < dd c b a := by rw [dd_swap]; exact hd
  obtain ⟨h1, h2, _⟩ := W_zero c b a
  have hfun : (fun s => v1 a b c 0 s q1 q2) =
      fun s => -((W22 c b a s 0).im * q1 + (W12 c b a s 0).im * q2) := by
    funext s
    unfold v1
    rw [W11_swap, W12_swap]
  rw [hfun]
  have h := (((im_deriv (W22_deriv c b a 0 0 hc ha hd')).mul_const q1).add
    ((im_deriv (W12_deriv c b a 0 0 hc ha hd')).mul_const q2)).neg
  refine h.congr_deriv ?_
  rw [h1, h2]
  simp
  rw [← ofReal_pow, ofReal_re]
  ring

/-- Initial quantum potentials `Q_1 = a/2 - (a q_1 + b q_2)^2/2`, `Q_2 = c/2 - (b q_1 + c q_2)^2/2`. -/
def Q1 (a b q1 q2 : ℝ) : ℝ := a / 2 - (a * q1 + b * q2) ^ 2 / 2
def Q2 (b c q1 q2 : ℝ) : ℝ := c / 2 - (b * q1 + c * q2) ^ 2 / 2

theorem Q1_dq2 (a b q1 q2 : ℝ) :
    HasDerivAt (fun y => Q1 a b q1 y) (-(b * (a * q1 + b * q2))) q2 := by
  have h := ((((hasDerivAt_id q2).const_mul b).const_add (a * q1)).pow 2).div_const 2
  exact (h.const_sub (a / 2)).congr_deriv (by simp only [id]; ring)

theorem Q2_dq1 (b c q1 q2 : ℝ) :
    HasDerivAt (fun x => Q2 b c x q2) (-(b * (b * q1 + c * q2))) q1 := by
  have h := ((((hasDerivAt_id q1).const_mul b).add_const (c * q2)).pow 2).div_const 2
  exact (h.const_sub (c / 2)).congr_deriv (by simp only [id]; ring)

/-- `X_i(v_j) = -d_(q_j) Q_i` at `t = 0`, and the commutator
`[X_1,X_2] = X_1(v_2) d_2 - X_2(v_1) d_1` has components `K q` with
`K = (-b^2, -bc; ab, b^2)`. -/
theorem initial_commutator (a b c q1 q2 : ℝ) :
    b * (a * q1 + b * q2) = -deriv (fun y => Q1 a b q1 y) q2 ∧
    b * (b * q1 + c * q2) = -deriv (fun x => Q2 b c x q2) q1 ∧
    (-(b * (b * q1 + c * q2)), b * (a * q1 + b * q2)) =
      (-b ^ 2 * q1 + -(b * c) * q2, a * b * q1 + b ^ 2 * q2) := by
  rw [(Q1_dq2 a b q1 q2).deriv, (Q2_dq1 b c q1 q2).deriv]
  refine ⟨by ring, by ring, ?_⟩
  congr 1 <;> ring

/-! Real and imaginary parts of `W`, the Born covariance and its transport. -/

def Rr (a b c t1 t2 : ℝ) : ℝ := 1 - dd a b c * t1 * t2
def Jr (a c t1 t2 : ℝ) : ℝ := a * t1 + c * t2
def N2 (a b c t1 t2 : ℝ) : ℝ := Rr a b c t1 t2 ^ 2 + Jr a c t1 t2 ^ 2

def ReW11 (a b c t1 t2 : ℝ) : ℝ :=
  (a * Rr a b c t1 t2 + dd a b c * t2 * Jr a c t1 t2) / N2 a b c t1 t2
def ImW11 (a b c t1 t2 : ℝ) : ℝ :=
  (dd a b c * t2 * Rr a b c t1 t2 - a * Jr a c t1 t2) / N2 a b c t1 t2
def ReW12 (a b c t1 t2 : ℝ) : ℝ := b * Rr a b c t1 t2 / N2 a b c t1 t2
def ImW12 (a b c t1 t2 : ℝ) : ℝ := -(b * Jr a c t1 t2) / N2 a b c t1 t2
def ReW22 (a b c t1 t2 : ℝ) : ℝ :=
  (c * Rr a b c t1 t2 + dd a b c * t1 * Jr a c t1 t2) / N2 a b c t1 t2
def ImW22 (a b c t1 t2 : ℝ) : ℝ :=
  (dd a b c * t1 * Rr a b c t1 t2 - c * Jr a c t1 t2) / N2 a b c t1 t2

theorem N2_pos (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    0 < N2 a b c t1 t2 := by
  have h := normSq_pos.mpr (delta_ne_zero a b c t1 t2 ha hc hd)
  rw [normSq_apply, delta_re, delta_im] at h
  unfold N2 Rr Jr
  nlinarith [h]

theorem W_parts (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    W11 a b c t1 t2 = (ReW11 a b c t1 t2 : ℂ) + I * (ImW11 a b c t1 t2 : ℂ) ∧
    W12 a b c t1 t2 = (ReW12 a b c t1 t2 : ℂ) + I * (ImW12 a b c t1 t2 : ℂ) ∧
    W22 a b c t1 t2 = (ReW22 a b c t1 t2 : ℂ) + I * (ImW22 a b c t1 t2 : ℂ) := by
  have hΔ := delta_ne_zero a b c t1 t2 ha hc hd
  have hN := (N2_pos a b c t1 t2 ha hc hd).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [W11, div_eq_iff hΔ]
    apply Complex.ext <;>
    simp [Δ, num11, ReW11, ImW11] <;>
    field_simp <;>
    unfold N2 Rr Jr <;>
    ring
  · rw [W12, div_eq_iff hΔ]
    apply Complex.ext <;>
    simp [Δ, ReW12, ImW12] <;>
    field_simp <;>
    unfold N2 Rr Jr <;>
    ring
  · rw [W22, div_eq_iff hΔ]
    apply Complex.ext <;>
    simp [Δ, num22, ReW22, ImW22] <;>
    field_simp <;>
    unfold N2 Rr Jr <;>
    ring

/-- Born covariance `Sigma = (A_0^(-1) + T A_0 T)/2`. -/
def S11 (a b c t1 _t2 : ℝ) : ℝ := (c / dd a b c + a * t1 ^ 2) / 2
def S12 (a b c t1 t2 : ℝ) : ℝ := (-b / dd a b c + b * t1 * t2) / 2
def S22 (a b c _t1 t2 : ℝ) : ℝ := (a / dd a b c + c * t2 ^ 2) / 2

/-- `Sigma` is the inverse of `2 Re W`, the covariance of `|Psi|^2`. -/
theorem covariance_inverse (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    2 * (ReW11 a b c t1 t2 * S11 a b c t1 t2 + ReW12 a b c t1 t2 * S12 a b c t1 t2) = 1 ∧
    2 * (ReW11 a b c t1 t2 * S12 a b c t1 t2 + ReW12 a b c t1 t2 * S22 a b c t1 t2) = 0 ∧
    2 * (ReW12 a b c t1 t2 * S12 a b c t1 t2 + ReW22 a b c t1 t2 * S22 a b c t1 t2) = 1 := by
  have hN := (N2_pos a b c t1 t2 ha hc hd).ne'
  have hd0 := hd.ne'
  unfold ReW11 ReW12 ReW22 S11 S12 S22
  refine ⟨?_, ?_, ?_⟩ <;>
  · field_simp
    unfold N2 Rr Jr dd
    ring

/-- Equivariance along the first clock: `d Sigma / d t_1 = M Sigma + Sigma M^T`
with `M = -E_1 Im W` (only `q_1` moves). -/
theorem lyapunov_first (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => S11 a b c s t2)
      (-2 * (ImW11 a b c t1 t2 * S11 a b c t1 t2 + ImW12 a b c t1 t2 * S12 a b c t1 t2)) t1 ∧
    HasDerivAt (fun s => S12 a b c s t2)
      (-(ImW11 a b c t1 t2 * S12 a b c t1 t2 + ImW12 a b c t1 t2 * S22 a b c t1 t2)) t1 ∧
    HasDerivAt (fun s => S22 a b c s t2) 0 t1 := by
  have hN := (N2_pos a b c t1 t2 ha hc hd).ne'
  have hd0 := hd.ne'
  refine ⟨?_, ?_, hasDerivAt_const _ _⟩
  · have h := ((((hasDerivAt_id t1).pow 2).const_mul a).const_add (c / dd a b c)).div_const 2
    refine h.congr_deriv ?_
    unfold ImW11 ImW12 S11 S12
    simp only [id]
    field_simp
    unfold N2 Rr Jr dd
    ring
  · have h := ((((hasDerivAt_id t1).const_mul b).mul_const t2).const_add
      (-b / dd a b c)).div_const 2
    refine h.congr_deriv ?_
    unfold ImW11 ImW12 S12 S22
    field_simp
    unfold N2 Rr Jr dd
    ring

/-- Equivariance along the second clock: `M = -E_2 Im W` (only `q_2` moves). -/
theorem lyapunov_second (a b c t1 t2 : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < dd a b c) :
    HasDerivAt (fun s => S22 a b c t1 s)
      (-2 * (ImW12 a b c t1 t2 * S12 a b c t1 t2 + ImW22 a b c t1 t2 * S22 a b c t1 t2)) t2 ∧
    HasDerivAt (fun s => S12 a b c t1 s)
      (-(ImW12 a b c t1 t2 * S11 a b c t1 t2 + ImW22 a b c t1 t2 * S12 a b c t1 t2)) t2 ∧
    HasDerivAt (fun s => S11 a b c t1 s) 0 t2 := by
  have hN := (N2_pos a b c t1 t2 ha hc hd).ne'
  have hd0 := hd.ne'
  refine ⟨?_, ?_, hasDerivAt_const _ _⟩
  · have h := ((((hasDerivAt_id t2).pow 2).const_mul c).const_add (a / dd a b c)).div_const 2
    refine h.congr_deriv ?_
    unfold ImW12 ImW22 S12 S22
    simp only [id]
    field_simp
    unfold N2 Rr Jr dd
    ring
  · have h := ((((hasDerivAt_id t2).const_mul (b * t1))).const_add
      (-b / dd a b c)).div_const 2
    refine h.congr_deriv ?_
    unfold ImW12 ImW22 S11 S12
    field_simp
    unfold N2 Rr Jr dd
    ring

/-! Forward running clocks. -/

theorem clock_rates (η s : ℝ) (hη : |η| < 1) :
    HasDerivAt (fun r => r + η / Real.pi * Real.sin (Real.pi * r)) (1 + η * Real.cos (Real.pi * s)) s ∧
    HasDerivAt (fun r => r - η / Real.pi * Real.sin (Real.pi * r)) (1 - η * Real.cos (Real.pi * s)) s ∧
    1 - |η| ≤ 1 + η * Real.cos (Real.pi * s) ∧ 1 - |η| ≤ 1 - η * Real.cos (Real.pi * s) ∧ 0 < 1 - |η| := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin := (((hasDerivAt_id s).const_mul Real.pi).sin).const_mul (η / Real.pi)
  have hbound : |η * Real.cos (Real.pi * s)| ≤ |η| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg η) (Real.abs_cos_le_one _)
  have hb := abs_le.mp hbound
  refine ⟨?_, ?_, by linarith [hb.1], by linarith [hb.2], by linarith⟩
  · refine ((hasDerivAt_id s).add hsin).congr_deriv ?_
    simp only [id]
    field_simp
  · refine ((hasDerivAt_id s).sub hsin).congr_deriv ?_
    simp only [id]
    field_simp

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
