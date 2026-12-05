import Lean
import Mathlib
/-
Beweis: Regulierte Gaußfamilie mit Familienexponent b, renormiertes Moden-Quantenpotential und Kraftmajorante
Kapitel: 16
Baut auf: Konsistenz/Grenzuebergang/QuantenpotentialGrenze; Quantenfeld/Gauss/GaussProduktfluss
Aussage: Für die Gaußmode r(q) = exp(-(q-c)^2/(2σ^2)) mit σ ≠ 0 gilt r''/r = (q-c)^2/σ^4 - 1/σ^2, das Quantenpotential Q = -(ħ^2/2)r''/r hat die Kraft F = -Q' = ħ^2(q-c)/σ^4 = ħ^2(ln r)'(ln r)''; die Subtraktion des Zentrumswerts ħ^2/(2σ_v^2) ändert die Kraft nicht, die Subtraktion der vollen Vakuumfunktion weicht davon um ħ^2(q-c)^2/(2σ_v^4) mit der Zusatzkraft -ħ^2(q-c)/σ_v^4 ab; für die Familie σ = Lħ^{b/2}, σ_v = L_vħ^{b/2} mit ħ, L, L_v > 0 ist Q_ren = -ħ^{2-2b}(q-c)^2/(2L^4) + ħ^{2-b}(1/(2L^2) - 1/(2L_v^2)) und F = ħ^{2-2b}(q-c)/L^4, die Rate ħ^{2-2b} geht für ħ → 0+ bei b < 1 gegen null, ist bei b = 1 gleich eins und divergiert bei b > 1, für b < 0 ist 2 - 2b = 2 + 2|b| und ħ^{2-2b} ≤ ħ^2 auf (0, 1]; auf |q-c| ≤ R gelten die Schranken |F| ≤ ħ^{2-2b}R/L^4 und |Q_ren| ≤ ħ^{2-2b}R^2/(2L^4) + ħ^{2-b}|1/(2L^2) - 1/(2L_v^2)|; für endliche Modensummen mit σ_n ≥ σ_min > 0 gilt (Σ F_n a_n)^2 ≤ (ħ^2/σ_min^4)^2 Σ(q_n-c_n)^2 Σ a_n^2; für Produktamplituden ist der Laplace-Quotient und damit Q modenweise additiv; die Zahlenkontrolle mit ħ = 1, σ_1^2 = 2, c_1 = 1/2, q_1 = 1, σ_2^2 = 3, c_2 = -1, q_2 = 1/2 ergibt Q_1 = 7/32, Q_2 = 1/24, Q = 25/96, F_1 = 1/8, F_2 = 1/6 und bei gleichen Breiten Q_ren = -5/32.
-/



open Filter Topology

namespace GaussFamilieSkalierung

/-- Gaußamplitude einer Mode mit Zentrum c und Breite σ. -/
noncomputable def amp (c σ q : ℝ) : ℝ := Real.exp (-(q - c) ^ 2 / (2 * σ ^ 2))

/-- Quantenpotential der Gaußmode, Q = -(ħ^2/2) r''/r. -/
noncomputable def Qg (ħ c σ q : ℝ) : ℝ := -(ħ ^ 2 / 2) * ((q - c) ^ 2 / σ ^ 4 - 1 / σ ^ 2)

/-- Renormiertes Quantenpotential: Abzug des Zentrumswerts des Vakuums der Breite σ_v. -/
noncomputable def Qren (ħ c σ σv q : ℝ) : ℝ := Qg ħ c σ q - ħ ^ 2 / (2 * σv ^ 2)

theorem amp_pos (c σ q : ℝ) : 0 < amp c σ q := Real.exp_pos _

theorem amp_first (c σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (amp c σ) (-(q - c) / σ ^ 2 * amp c σ q) q := by
  have h : HasDerivAt (fun x : ℝ => -(x - c) ^ 2 / (2 * σ ^ 2))
      (-((2 : ℕ) * (q - c) ^ (2 - 1) * 1) / (2 * σ ^ 2)) q :=
    (((hasDerivAt_id' q).sub_const c).pow 2).neg.div_const (2 * σ ^ 2)
  have h2 := h.exp
  unfold amp
  convert h2 using 1
  field_simp
  ring

theorem amp_second (c σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun x => -(x - c) / σ ^ 2 * amp c σ x)
      (((q - c) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * amp c σ q) q := by
  have h1 : HasDerivAt (fun x : ℝ => -(x - c) / σ ^ 2) (-1 / σ ^ 2) q := by
    have := (((hasDerivAt_id' q).sub_const c).neg).div_const (σ ^ 2)
    convert this using 1
  have h := h1.mul (amp_first c σ q hσ)
  convert h using 1
  field_simp
  ring

/-- Q = -(ħ^2/2) r''/r ist die geschlossene Gaußform. -/
theorem quantum_potential (ħ c σ q : ℝ) :
    -(ħ ^ 2 / 2) * ((((q - c) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * amp c σ q) / amp c σ q)
      = Qg ħ c σ q := by
  have h := (amp_pos c σ q).ne'
  unfold Qg
  rw [mul_div_assoc, div_self h, mul_one]

/-- Ableitungen des Logarithmus der Amplitude: (ln r)' = -(q-c)/σ^2, (ln r)'' = -1/σ^2. -/
theorem log_amp_derivs (c σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun x => Real.log (amp c σ x)) (-(q - c) / σ ^ 2) q ∧
      HasDerivAt (fun x : ℝ => -(x - c) / σ ^ 2) (-1 / σ ^ 2) q := by
  constructor
  · have h := (amp_first c σ q hσ).log (amp_pos c σ q).ne'
    convert h using 1
    field_simp [(amp_pos c σ q).ne']
  · have := (((hasDerivAt_id' q).sub_const c).neg).div_const (σ ^ 2)
    convert this using 1

/-- Die Kraft ist F = ħ^2 (ln r)'(ln r)'' = ħ^2 (q-c)/σ^4. -/
theorem force_log_form (ħ c σ q : ℝ) :
    ħ ^ 2 * (-(q - c) / σ ^ 2) * (-1 / σ ^ 2) = ħ ^ 2 * (q - c) / σ ^ 4 := by
  ring

/-- F = -Q' = ħ^2 (q-c)/σ^4. -/
theorem force (ħ c σ q : ℝ) :
    HasDerivAt (Qg ħ c σ) (-(ħ ^ 2 * (q - c) / σ ^ 4)) q := by
  have h := ((((hasDerivAt_id' q).sub_const c).pow 2).div_const (σ ^ 4)).sub_const
    (1 / σ ^ 2) |>.const_mul (-(ħ ^ 2 / 2))
  have e : Qg ħ c σ = fun x => -(ħ ^ 2 / 2) * ((x - c) ^ 2 / σ ^ 4 - 1 / σ ^ 2) := rfl
  rw [e]
  convert h using 1
  push_cast
  ring

/-- Die Subtraktion des Zentrumswerts ändert die Kraft nicht. -/
theorem center_subtraction_force (ħ c σ σv q : ℝ) :
    HasDerivAt (Qren ħ c σ σv) (-(ħ ^ 2 * (q - c) / σ ^ 4)) q :=
  (force ħ c σ q).sub_const _

/-- Volle minus Zentrumssubtraktion: Differenz ħ^2 (q-c)^2/(2σ_v^4). -/
theorem full_vs_center (ħ c σ σv q : ℝ) (hσv : σv ≠ 0) :
    (Qg ħ c σ q - Qg ħ c σv q) - Qren ħ c σ σv q = ħ ^ 2 * (q - c) ^ 2 / (2 * σv ^ 4) := by
  unfold Qren Qg
  field_simp
  ring

/-- Die volle Subtraktion bringt die Zusatzkraft -ħ^2(q-c)/σ_v^4, die für ħ ≠ 0, q ≠ c
nicht verschwindet. -/
theorem full_vs_center_force (ħ c σ σv q : ℝ) (hσv : σv ≠ 0) (hħ : ħ ≠ 0) (hq : q ≠ c) :
    HasDerivAt (fun x => (Qg ħ c σ x - Qg ħ c σv x) - Qren ħ c σ σv x)
      (ħ ^ 2 * (q - c) / σv ^ 4) q ∧ ħ ^ 2 * (q - c) / σv ^ 4 ≠ 0 := by
  constructor
  · have h := ((force ħ c σ q).sub (force ħ c σv q)).sub (center_subtraction_force ħ c σ σv q)
    convert h using 1
    ring
  · have h1 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    have h2 : q - c ≠ 0 := sub_ne_zero.mpr hq
    have h3 : σv ^ 4 ≠ 0 := pow_ne_zero 4 hσv
    exact div_ne_zero (mul_ne_zero h1 h2) h3

/-- Kohärente Familie (σ = σ_v): reine Zentrumsabweichung. -/
theorem coherent (ħ c σ q : ℝ) (hσ : σ ≠ 0) :
    Qren ħ c σ σ q = -(ħ ^ 2 / 2) * (q - c) ^ 2 / σ ^ 4 := by
  unfold Qren Qg
  field_simp
  ring

theorem pow_four (ħ b : ℝ) (hħ : 0 < ħ) : (ħ ^ (b / 2)) ^ 4 = ħ ^ (2 * b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hħ.le]
  norm_num
  ring_nf

theorem pow_two' (ħ b : ℝ) (hħ : 0 < ħ) : (ħ ^ (b / 2)) ^ 2 = ħ ^ b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hħ.le]
  norm_num

/-- ħ^2/σ^4 = ħ^{2-2b}/L^4 für σ = Lħ^{b/2}. -/
theorem ratio_four (ħ b L : ℝ) (hħ : 0 < ħ) (hL : 0 < L) :
    ħ ^ 2 / (L * ħ ^ (b / 2)) ^ 4 = ħ ^ (2 - 2 * b) / L ^ 4 := by
  have hp : 0 < ħ ^ (2 * b) := Real.rpow_pos_of_pos hħ _
  rw [mul_pow, pow_four ħ b hħ, Real.rpow_sub hħ, Real.rpow_two]
  field_simp

/-- ħ^2/σ^2 = ħ^{2-b}/L^2 für σ = Lħ^{b/2}. -/
theorem ratio_two (ħ b L : ℝ) (hħ : 0 < ħ) (hL : 0 < L) :
    ħ ^ 2 / (L * ħ ^ (b / 2)) ^ 2 = ħ ^ (2 - b) / L ^ 2 := by
  have hp : 0 < ħ ^ b := Real.rpow_pos_of_pos hħ _
  rw [mul_pow, pow_two' ħ b hħ, Real.rpow_sub hħ, Real.rpow_two]
  field_simp

/-- Renormiertes Quantenpotential der Familie σ = Lħ^{b/2}, σ_v = L_vħ^{b/2}. -/
theorem family_potential (ħ b c L Lv q : ℝ) (hħ : 0 < ħ) (hL : 0 < L) (hLv : 0 < Lv) :
    Qren ħ c (L * ħ ^ (b / 2)) (Lv * ħ ^ (b / 2)) q
      = -(ħ ^ (2 - 2 * b) / (2 * L ^ 4)) * (q - c) ^ 2
        + ħ ^ (2 - b) * (1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2)) := by
  have key : Qren ħ c (L * ħ ^ (b / 2)) (Lv * ħ ^ (b / 2)) q
      = -(1 / 2) * (q - c) ^ 2 * (ħ ^ 2 / (L * ħ ^ (b / 2)) ^ 4)
        + (1 / 2) * (ħ ^ 2 / (L * ħ ^ (b / 2)) ^ 2)
        - (1 / 2) * (ħ ^ 2 / (Lv * ħ ^ (b / 2)) ^ 2) := by
    unfold Qren Qg
    ring
  rw [key, ratio_four ħ b L hħ hL, ratio_two ħ b L hħ hL, ratio_two ħ b Lv hħ hLv]
  ring

/-- Renormierte Kraft der Familie: F = ħ^{2-2b}(q-c)/L^4. -/
theorem family_force (ħ b c L σv q : ℝ) (hħ : 0 < ħ) (hL : 0 < L) :
    HasDerivAt (Qren ħ c (L * ħ ^ (b / 2)) σv) (-(ħ ^ (2 - 2 * b) * (q - c) / L ^ 4)) q := by
  have h := center_subtraction_force ħ c (L * ħ ^ (b / 2)) σv q
  convert h using 1
  have e : ħ ^ 2 * (q - c) / (L * ħ ^ (b / 2)) ^ 4
      = (ħ ^ 2 / (L * ħ ^ (b / 2)) ^ 4) * (q - c) := by ring
  rw [e, ratio_four ħ b L hħ hL]
  ring

/-- Für b < 1 verschwindet die Rate ħ^{2-2b} für ħ → 0+. -/
theorem rate_vanishes (b : ℝ) (hb : b < 1) :
    Tendsto (fun ħ : ℝ => ħ ^ (2 - 2 * b)) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 2 - 2 * b := by linarith
  have h := Real.continuousAt_rpow_const 0 (2 - 2 * b) (Or.inr hp.le)
  have h2 : Tendsto (fun x : ℝ => x ^ (2 - 2 * b)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - 2 * b))) := h
  rw [Real.zero_rpow hp.ne'] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- Für b = 1 ist die Rate von ħ unabhängig gleich eins. -/
theorem rate_constant (ħ : ℝ) : ħ ^ (2 - 2 * (1 : ℝ)) = 1 := by
  norm_num

/-- Für b > 1 divergiert die Kraftskala für ħ → 0+. -/
theorem rate_diverges (b : ℝ) (hb : 1 < b) :
    Tendsto (fun ħ : ℝ => ħ ^ (2 - 2 * b)) (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- Breite Familie b < 0: Exponent 2 + 2|b| und ħ^{2-2b} ≤ ħ^2 auf (0, 1]. -/
theorem broad_family (b : ℝ) (hb : b < 0) :
    2 - 2 * b = 2 + 2 * |b| ∧ ∀ ħ : ℝ, 0 < ħ → ħ ≤ 1 → ħ ^ (2 - 2 * b) ≤ ħ ^ 2 := by
  refine ⟨by rw [abs_of_neg hb]; ring, fun ħ hħ h1 => ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_ge hħ h1 (show (2 : ℝ) ≤ 2 - 2 * b by linarith)
  rwa [Real.rpow_two] at h

/-- Kraftschranke auf dem Bereich |q - c| ≤ R. -/
theorem force_bound (ħ b c L q R : ℝ) (hħ : 0 < ħ) (hL : 0 < L) (hq : |q - c| ≤ R) :
    |ħ ^ (2 - 2 * b) * (q - c) / L ^ 4| ≤ ħ ^ (2 - 2 * b) * R / L ^ 4 := by
  have hp : 0 < ħ ^ (2 - 2 * b) := Real.rpow_pos_of_pos hħ _
  have hL4 : 0 < L ^ 4 := by positivity
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hL4]
  gcongr

/-- Potentialschranke auf dem Bereich |q - c| ≤ R. -/
theorem potential_bound (ħ b c L Lv q R : ℝ) (hħ : 0 < ħ) (hL : 0 < L) (hLv : 0 < Lv)
    (hq : |q - c| ≤ R) :
    |Qren ħ c (L * ħ ^ (b / 2)) (Lv * ħ ^ (b / 2)) q|
      ≤ ħ ^ (2 - 2 * b) * R ^ 2 / (2 * L ^ 4)
        + ħ ^ (2 - b) * |1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2)| := by
  rw [family_potential ħ b c L Lv q hħ hL hLv]
  have hp : 0 < ħ ^ (2 - 2 * b) := Real.rpow_pos_of_pos hħ _
  have hp2 : 0 < ħ ^ (2 - b) := Real.rpow_pos_of_pos hħ _
  have hL4 : 0 < 2 * L ^ 4 := by positivity
  have hq2 : (q - c) ^ 2 ≤ R ^ 2 := by
    nlinarith [abs_nonneg (q - c), sq_abs (q - c)]
  have hA : |-(ħ ^ (2 - 2 * b) / (2 * L ^ 4)) * (q - c) ^ 2|
      ≤ ħ ^ (2 - 2 * b) * R ^ 2 / (2 * L ^ 4) := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hp hL4), abs_of_nonneg (sq_nonneg _)]
    rw [div_mul_eq_mul_div]
    gcongr
  have hB : |ħ ^ (2 - b) * (1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2))|
      = ħ ^ (2 - b) * |1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2)| := by
    rw [abs_mul, abs_of_pos hp2]
  calc _ ≤ |-(ħ ^ (2 - 2 * b) / (2 * L ^ 4)) * (q - c) ^ 2|
        + |ħ ^ (2 - b) * (1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2))| := abs_add_le _ _
    _ ≤ _ := by rw [hB]; linarith

/-- Majorante der Modenkraftdichte für endliche Modensummen mit σ_n ≥ σ_min > 0. -/
theorem majorant {ι : Type*} (s : Finset ι) (ħ σmin : ℝ) (hmin : 0 < σmin)
    (σ q c a : ι → ℝ) (hσ : ∀ i ∈ s, σmin ≤ σ i) :
    (∑ i ∈ s, ħ ^ 2 * (q i - c i) / σ i ^ 4 * a i) ^ 2
      ≤ (ħ ^ 2 / σmin ^ 4) ^ 2 * (∑ i ∈ s, (q i - c i) ^ 2) * ∑ i ∈ s, a i ^ 2 := by
  have hterm : ∀ i ∈ s, (ħ ^ 2 * (q i - c i) / σ i ^ 4) ^ 2
      ≤ (ħ ^ 2 / σmin ^ 4) ^ 2 * (q i - c i) ^ 2 := by
    intro i hi
    have hpos : 0 < σmin ^ 4 := by positivity
    have h4 : σmin ^ 4 ≤ σ i ^ 4 := pow_le_pow_left₀ hmin.le (hσ i hi) 4
    have hd : ħ ^ 2 / σ i ^ 4 ≤ ħ ^ 2 / σmin ^ 4 :=
      div_le_div_of_nonneg_left (sq_nonneg ħ) hpos h4
    have hd0 : 0 ≤ ħ ^ 2 / σ i ^ 4 := by positivity
    have e : ħ ^ 2 * (q i - c i) / σ i ^ 4 = (ħ ^ 2 / σ i ^ 4) * (q i - c i) := by ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hd 2) (sq_nonneg _)
  calc _ ≤ (∑ i ∈ s, (ħ ^ 2 * (q i - c i) / σ i ^ 4) ^ 2) * ∑ i ∈ s, a i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ ((ħ ^ 2 / σmin ^ 4) ^ 2 * ∑ i ∈ s, (q i - c i) ^ 2) * ∑ i ∈ s, a i ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ = _ := by ring

/-- Produktamplitude R = r_1 r_2: Laplace-Quotient und Quantenpotential sind additiv. -/
theorem product_additive (ħ r1 r2 r1'' r2'' : ℝ) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    (r1'' * r2 + r1 * r2'') / (r1 * r2) = r1'' / r1 + r2'' / r2 ∧
      -(ħ ^ 2 / 2) * ((r1'' * r2 + r1 * r2'') / (r1 * r2))
        = -(ħ ^ 2 / 2) * (r1'' / r1) + -(ħ ^ 2 / 2) * (r2'' / r2) := by
  have e : (r1'' * r2 + r1 * r2'') / (r1 * r2) = r1'' / r1 + r2'' / r2 := by
    field_simp
  exact ⟨e, by rw [e]; ring⟩

/-- Zahlenkontrolle (ħ = 1): Q_1 = 7/32, Q_2 = 1/24, Summe 25/96, Kräfte 1/8 und 1/6,
renormierte Summe bei gleichen Breiten -5/32. -/
theorem control_values :
    Qg 1 (1 / 2) (Real.sqrt 2) 1 = 7 / 32 ∧ Qg 1 (-1) (Real.sqrt 3) (1 / 2) = 1 / 24 ∧
      Qg 1 (1 / 2) (Real.sqrt 2) 1 + Qg 1 (-1) (Real.sqrt 3) (1 / 2) = 25 / 96 ∧
      (1 : ℝ) ^ 2 * (1 - 1 / 2) / Real.sqrt 2 ^ 4 = 1 / 8 ∧
      (1 : ℝ) ^ 2 * (1 / 2 - (-1)) / Real.sqrt 3 ^ 4 = 1 / 6 ∧
      Qren 1 (1 / 2) (Real.sqrt 2) (Real.sqrt 2) 1
        + Qren 1 (-1) (Real.sqrt 3) (Real.sqrt 3) (1 / 2) = -5 / 32 := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have f2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s2]; norm_num
  have f3 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s3]; norm_num
  unfold Qren Qg
  rw [f2, f3, s2, s3]
  norm_num

end GaussFamilieSkalierung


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
