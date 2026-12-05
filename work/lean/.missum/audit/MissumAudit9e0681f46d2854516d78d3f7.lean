import Lean
import Mathlib
/-
Beweis: Supremumsschranken des Duhamel-Operators, Volterra-Struktur und Konstante A_3
Kapitel: 12
Baut auf: Bounce/DuhamelRauteNeumann; Bounce/Fortsetzung/DuhamelKern
Aussage: Ist |g| auf der Raute |alpha-alpha_0| <= T, |phi| <= R+T-|alpha-alpha_0| durch M beschränkt, so ist das Dreiecksintegral G in jedem Rautepunkt durch M T^2 beschränkt (Dreiecksfläche exakt (alpha-alpha_0)^2, beide Orientierungen), jedes Kantenintegral E(h,+-) durch 2 T M, und der Duhamel-Operator -(1/hbar^2) G(P u) durch (T^2 P_max/hbar^2) sup|u|; ist |g| <= K (s-alpha_0)^(2k), so ist |G| <= 2K(alpha-alpha_0)^(2k+2)/((2k+1)(2k+2)), was mit der Fakultätsidentität die Volterra-Schranke U(2c)^k (alpha-alpha_0)^(2k)/(2k)! fortschreibt, und die Reihe der x^k/(2k)! ist für jedes x >= 0 summierbar; aus den Ordnungsschranken T^2 g_0, 2T g_0, 2g_0+2T g_1, 2g_1+2T g_2 und g_j <= K folgt die Schranke (T^2+6T+4) K, die Produktregel liefert die Faktoren 2 und 4; A_3 = 4(T^2+6T+4) hat für T = 0,05; 0,1; 0,2; 0,3 die Werte 17,21; 18,44; 20,96; 23,56, die angegebenen Dezimalwerte von C^2-Norm, B_0 und B_3 sind untereinander rundungskonsistent, und lambda_* = hbar^2/(A_3 |P|) vervierfacht sich von hbar = 1 auf hbar = 2.
-/



open MeasureTheory Set

namespace DuhamelSchranken
noncomputable section

def Gc (g : ℝ → ℝ → ℂ) (a α φ : ℝ) : ℂ :=
  ∫ s in a..α, ∫ y in (φ - (α - s))..(φ + (α - s)), g s y

theorem inner_bound (g : ℝ → ℝ → ℂ) (α φ s mval : ℝ)
    (h : ∀ y, |y - φ| ≤ |α - s| → ‖g s y‖ ≤ mval) :
    ‖∫ y in (φ - (α - s))..(φ + (α - s)), g s y‖ ≤ 2 * |α - s| * mval := by
  have hb : ∀ y ∈ uIoc (φ - (α - s)) (φ + (α - s)), ‖g s y‖ ≤ mval := by
    intro y hy
    apply h
    have hy' := uIoc_subset_uIcc hy
    rw [mem_uIcc] at hy'
    rw [abs_le]
    rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [le_abs_self (α - s), neg_abs_le (α - s)]
    · constructor <;> linarith [le_abs_self (α - s), neg_abs_le (α - s)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc _ ≤ mval * |φ + (α - s) - (φ - (α - s))| := this
    _ = 2 * |α - s| * mval := by
      rw [show φ + (α - s) - (φ - (α - s)) = 2 * (α - s) by ring, abs_mul]
      norm_num; ring

theorem G_bound_var (g : ℝ → ℝ → ℂ) (m : ℝ → ℝ) (hm : Continuous m) (a α φ : ℝ)
    (h : ∀ s ∈ uIcc a α, ∀ y, |y - φ| ≤ |α - s| → ‖g s y‖ ≤ m s) :
    ‖Gc g a α φ‖ ≤ abs (∫ s in a..α, 2 * |α - s| * m s) := by
  unfold Gc
  apply intervalIntegral.norm_integral_le_abs_of_norm_le
  · exact ae_restrict_of_forall_mem measurableSet_uIoc
      (fun s hs => inner_bound g α φ s (m s) (h s (uIoc_subset_uIcc hs)))
  · exact (by fun_prop : Continuous fun s => 2 * |α - s| * m s).intervalIntegrable _ _

theorem flaeche (a α : ℝ) : abs (∫ s in a..α, 2 * |α - s|) = (α - a) ^ 2 := by
  rcases le_total a α with h | h
  · have e : ∫ s in a..α, 2 * |α - s| = ∫ s in a..α, 2 * (α - s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le h] at hs
      simp only
      rw [abs_of_nonneg (by linarith [hs.2])]
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => x), integral_id]
    rw [abs_of_nonneg (by nlinarith)]
    ring
  · have e : ∫ s in a..α, 2 * |α - s| = ∫ s in a..α, 2 * (s - α) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge h] at hs
      simp only
      rw [abs_of_nonpos (by linarith [hs.1])]
      ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x), integral_id]
    rw [abs_of_nonpos (by nlinarith)]
    ring

theorem raute_inkl {a T R α φ s y : ℝ}
    (hα : |α - a| ≤ T) (hφ : |φ| ≤ R + T - |α - a|)
    (hs : s ∈ uIcc a α) (hy : |y - φ| ≤ |α - s|) :
    |s - a| ≤ T ∧ |y| ≤ R + T - |s - a| := by
  obtain ⟨hφℓ, hφr⟩ := abs_le.mp hφ
  obtain ⟨hyℓ, hyr⟩ := abs_le.mp hy
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hαeq : |α - a| = α - a := abs_of_nonneg (by linarith)
    have hs0 : |s - a| = s - a := abs_of_nonneg (by linarith)
    have has : |α - s| = α - s := abs_of_nonneg (by linarith)
    rw [hαeq] at hα hφℓ hφr
    rw [has] at hyℓ hyr
    refine ⟨by rw [hs0]; linarith, ?_⟩
    rw [hs0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hαeq : |α - a| = -(α - a) := abs_of_nonpos (by linarith)
    have hs0 : |s - a| = -(s - a) := abs_of_nonpos (by linarith)
    have has : |α - s| = -(α - s) := abs_of_nonpos (by linarith)
    rw [hαeq] at hα hφℓ hφr
    rw [has] at hyℓ hyr
    refine ⟨by rw [hs0]; linarith, ?_⟩
    rw [hs0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem G_sup {g : ℝ → ℝ → ℂ} {a T R α φ M : ℝ}
    (hα : |α - a| ≤ T) (hφ : |φ| ≤ R + T - |α - a|) (hM : 0 ≤ M)
    (hg : ∀ s y, |s - a| ≤ T → |y| ≤ R + T - |s - a| → ‖g s y‖ ≤ M) :
    ‖Gc g a α φ‖ ≤ M * T ^ 2 := by
  have h := G_bound_var g (fun _ => M) continuous_const a α φ
    (fun s hs y hy => by
      obtain ⟨h1, h2⟩ := raute_inkl hα hφ hs hy
      exact hg s y h1 h2)
  have e : ∫ s in a..α, 2 * |α - s| * M = (∫ s in a..α, 2 * |α - s|) * M :=
    intervalIntegral.integral_mul_const M _
  rw [e, abs_mul, flaeche, abs_of_nonneg hM] at h
  have : (α - a) ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  nlinarith

theorem T_sup {P : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℂ} {a T R α φ ħ Pm U : ℝ}
    (hα : |α - a| ≤ T) (hφ : |φ| ≤ R + T - |α - a|) (hPm : 0 ≤ Pm) (hU : 0 ≤ U)
    (hP : ∀ s y, |s - a| ≤ T → |y| ≤ R + T - |s - a| → |P s y| ≤ Pm)
    (hu : ∀ s y, |s - a| ≤ T → |y| ≤ R + T - |s - a| → ‖u s y‖ ≤ U) :
    ‖(-(1 / ħ ^ 2) : ℂ) * Gc (fun s y => (P s y : ℂ) * u s y) a α φ‖
      ≤ T ^ 2 * Pm / ħ ^ 2 * U := by
  have hG := G_sup (g := fun s y => (P s y : ℂ) * u s y) hα hφ (mul_nonneg hPm hU)
    (fun s y h1 h2 => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hP s y h1 h2) (hu s y h1 h2) (norm_nonneg _) hPm)
  rw [norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  calc 1 / ħ ^ 2 * ‖Gc (fun s y => (P s y : ℂ) * u s y) a α φ‖
      ≤ 1 / ħ ^ 2 * (Pm * U * T ^ 2) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = T ^ 2 * Pm / ħ ^ 2 * U := by ring


def Ec (σ : ℂ) (h : ℝ → ℝ → ℂ) (a α φ : ℝ) : ℂ :=
  ∫ s in a..α, (h s (φ + (α - s)) + σ * h s (φ - (α - s)))

theorem E_sup {h : ℝ → ℝ → ℂ} {σ : ℂ} (hσ : ‖σ‖ = 1) {a T R α φ M : ℝ}
    (hα : |α - a| ≤ T) (hφ : |φ| ≤ R + T - |α - a|)
    (hh : ∀ s y, |s - a| ≤ T → |y| ≤ R + T - |s - a| → ‖h s y‖ ≤ M) :
    ‖Ec σ h a α φ‖ ≤ 2 * T * M := by
  have hb : ∀ s ∈ uIoc a α, ‖h s (φ + (α - s)) + σ * h s (φ - (α - s))‖ ≤ 2 * M := by
    intro s hs
    have hs' := uIoc_subset_uIcc hs
    have p1 := raute_inkl hα hφ hs' (y := φ + (α - s)) (by simp)
    have p2 := raute_inkl hα hφ hs' (y := φ - (α - s)) (by
      rw [show φ - (α - s) - φ = -(α - s) by ring, abs_neg])
    calc _ ≤ ‖h s (φ + (α - s))‖ + ‖σ * h s (φ - (α - s))‖ := norm_add_le _ _
      _ ≤ M + M := by
        rw [norm_mul, hσ, one_mul]
        exact add_le_add (hh _ _ p1.1 p1.2) (hh _ _ p2.1 p2.2)
      _ = 2 * M := by ring
  have hM : 0 ≤ M := by
    have p := raute_inkl hα hφ (left_mem_uIcc) (y := φ) (by simp)
    exact (norm_nonneg _).trans (hh a φ p.1 p.2)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  unfold Ec
  calc _ ≤ 2 * M * |α - a| := this
    _ ≤ 2 * M * T := mul_le_mul_of_nonneg_left hα (by linarith)
    _ = 2 * T * M := by ring

theorem volterra_integral (a α K : ℝ) (k : ℕ) :
    ∫ s in a..α, 2 * (α - s) * (K * (s - a) ^ (2 * k))
      = 2 * K * (α - a) ^ (2 * k + 2) / ((2 * k + 1) * (2 * k + 2)) := by
  have e : ∀ s : ℝ, 2 * (α - s) * (K * (s - a) ^ (2 * k))
      = 2 * K * (α - a) * (s - a) ^ (2 * k) - 2 * K * (s - a) ^ (2 * k + 1) := by
    intro s; rw [pow_succ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x ^ (2 * k)), intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => x ^ (2 * k + 1)), integral_pow, integral_pow]
  · simp only [sub_self, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
      zero_pow]
    push_cast
    field_simp
    ring
  · exact (by fun_prop : Continuous fun s : ℝ => 2 * K * (α - a) * (s - a) ^ (2 * k)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun s : ℝ => 2 * K * (s - a) ^ (2 * k + 1)).intervalIntegrable _ _

theorem volterra_schritt {g : ℝ → ℝ → ℂ} {a α φ K : ℝ} (k : ℕ) (hα : a ≤ α) (hK : 0 ≤ K)
    (hg : ∀ s ∈ uIcc a α, ∀ y, |y - φ| ≤ |α - s| → ‖g s y‖ ≤ K * (s - a) ^ (2 * k)) :
    ‖Gc g a α φ‖ ≤ 2 * K * (α - a) ^ (2 * k + 2) / ((2 * k + 1) * (2 * k + 2)) := by
  have h := G_bound_var g (fun s => K * (s - a) ^ (2 * k)) (by fun_prop) a α φ hg
  have e : ∫ s in a..α, 2 * |α - s| * (K * (s - a) ^ (2 * k))
      = ∫ s in a..α, 2 * (α - s) * (K * (s - a) ^ (2 * k)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hα] at hs
    simp only
    rw [abs_of_nonneg (by linarith [hs.2])]
  rw [e, volterra_integral] at h
  refine h.trans (le_of_eq (abs_of_nonneg ?_))
  positivity

theorem fakultaet_schritt (c U L : ℝ) (k : ℕ) :
    2 * (c * (U * (2 * c) ^ k / (2 * k).factorial)) * L ^ (2 * k + 2) / ((2 * k + 1) * (2 * k + 2))
      = U * (2 * c) ^ (k + 1) * L ^ (2 * (k + 1)) / (2 * (k + 1)).factorial := by
  have h : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  rw [h]
  push_cast
  have h1 : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  field_simp
  ring

theorem volterra_summierbar (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x ^ k / (2 * k).factorial) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial x)
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)
  exact_mod_cast Nat.factorial_le (by omega)

theorem A3_schranke {T g0 g1 g2 G0 G1 G2 G3 K : ℝ} (hT : 0 ≤ T) (hg0 : 0 ≤ g0)
    (h0 : G0 ≤ T ^ 2 * g0) (h1 : G1 ≤ 2 * T * g0) (h2 : G2 ≤ 2 * g0 + 2 * T * g1)
    (h3 : G3 ≤ 2 * g1 + 2 * T * g2) (k0 : g0 ≤ K) (k1 : g1 ≤ K) (k2 : g2 ≤ K) :
    max (max G0 G1) (max G2 G3) ≤ (T ^ 2 + 6 * T + 4) * K := by
  have hK : 0 ≤ K := hg0.trans k0
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith

theorem produkt_ordnung2 {p pa pb pab u ua ub uab Pn Un : ℝ}
    (hp : |p| ≤ Pn) (hpa : |pa| ≤ Pn) (hpb : |pb| ≤ Pn) (hpab : |pab| ≤ Pn)
    (hu : |u| ≤ Un) (hua : |ua| ≤ Un) (hub : |ub| ≤ Un) (huab : |uab| ≤ Un) :
    |pab * u + pa * ub + pb * ua + p * uab| ≤ 4 * Pn * Un := by
  have hP : 0 ≤ Pn := (abs_nonneg _).trans hp
  have hU : 0 ≤ Un := (abs_nonneg _).trans hu
  have e1 : |pab * u| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hpab hu (abs_nonneg _) hP
  have e2 : |pa * ub| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hpa hub (abs_nonneg _) hP
  have e3 : |pb * ua| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hpb hua (abs_nonneg _) hP
  have e4 : |p * uab| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hp huab (abs_nonneg _) hP
  calc _ ≤ |pab * u + pa * ub + pb * ua| + |p * uab| := abs_add_le _ _
    _ ≤ |pab * u + pa * ub| + |pb * ua| + |p * uab| := by gcongr; exact abs_add_le _ _
    _ ≤ |pab * u| + |pa * ub| + |pb * ua| + |p * uab| := by gcongr; exact abs_add_le _ _
    _ ≤ 4 * Pn * Un := by linarith

theorem produkt_ordnung1 {p pa u ua Pn Un : ℝ}
    (hp : |p| ≤ Pn) (hpa : |pa| ≤ Pn) (hu : |u| ≤ Un) (hua : |ua| ≤ Un) :
    |pa * u + p * ua| ≤ 2 * Pn * Un := by
  have hP : 0 ≤ Pn := (abs_nonneg _).trans hp
  have e1 : |pa * u| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hpa hu (abs_nonneg _) hP
  have e2 : |p * ua| ≤ Pn * Un := by rw [abs_mul]; exact mul_le_mul hp hua (abs_nonneg _) hP
  calc _ ≤ |pa * u| + |p * ua| := abs_add_le _ _
    _ ≤ 2 * Pn * Un := by linarith

theorem A3_werte :
    4 * ((1 / 20 : ℝ) ^ 2 + 6 * (1 / 20) + 4) = 1721 / 100 ∧
    4 * ((1 / 10 : ℝ) ^ 2 + 6 * (1 / 10) + 4) = 1844 / 100 ∧
    4 * ((2 / 10 : ℝ) ^ 2 + 6 * (2 / 10) + 4) = 2096 / 100 ∧
    4 * ((3 / 10 : ℝ) ^ 2 + 6 * (3 / 10) + 4) = 2356 / 100 := by
  norm_num

theorem zahlen_konsistenz :
    |36 * (0.98114 : ℝ) - 35.321| < 0.001 ∧ |36 * (1.32440 : ℝ) - 47.678| < 0.001 ∧
    |36 * (2.41321 : ℝ) - 86.876| < 0.001 ∧ |36 * (4.39716 : ℝ) - 158.298| < 0.001 ∧
    |(0.05 : ℝ) ^ 2 * 0.98114 - 0.0024528| < 0.000001 ∧
    |(0.1 : ℝ) ^ 2 * 1.32440 - 0.013244| < 0.000001 ∧
    |(0.2 : ℝ) ^ 2 * 2.41321 - 0.096528| < 0.000001 ∧
    |(0.3 : ℝ) ^ 2 * 4.39716 - 0.39574| < 0.00001 ∧
    |17.21 * (35.321 : ℝ) - 607.87| < 0.01 ∧ |18.44 * (47.678 : ℝ) - 879.19| < 0.01 ∧
    |20.96 * (86.876 : ℝ) - 1820.91| < 0.02 ∧ |23.56 * (158.298 : ℝ) - 3729.49| < 0.02 := by
  norm_num [abs_lt]

theorem lambda_stern_hbar (A Pn ħ : ℝ) (hA : 0 < A) (hP : 0 < Pn) (hħ : ħ ≠ 0) :
    1 / (A * Pn / ħ ^ 2) = ħ ^ 2 * (1 / (A * Pn)) ∧
    1 / (A * Pn / 2 ^ 2) = 4 * (1 / (A * Pn / 1 ^ 2)) := by
  constructor
  · field_simp
  · field_simp
    ring

end
end DuhamelSchranken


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
