import Lean
import Mathlib
/-
Beweis: Kontrollierter klassischer Grenzübergang der Reglerfamilie: Newton-Gleichung, Verträglichkeit, Raten, Vergleichsfunktion, Fokussierung und Zahlenkontrolle
Kapitel: 20
Baut auf: Funktional/Modenturm/GaussFamilieSkalierung; Konsistenz/Grenzuebergang/QuantenpotentialGrenze; Basis/Gauss/GausspaketBahn
Aussage: Ist die Hesse-Matrix der Phase symmetrisch und die Leitung der Phasengradient, so folgt aus dem Feldgradienten der Hamilton-Jacobi-Gleichung die Newton-Gleichung der Moden (die beiden Ableitungsterme des kinetischen Quadrats heben sich exakt weg); eine konstante Leitung p ist mit der Newton-Gleichung nur verträglich, wenn -V' + F = 0 gilt, was das mitbewegte harmonische Potential hbar^2(x-c)^2/(2 sigma^4) erfüllt; der Quantenanteil hbar^(2-2b) fällt genau für b < 1/2 schneller als linear, für 1/2 <= b gilt hbar <= hbar^(2-2b) auf (0, 1], und der Restterm der Ordnung hbar^(2-b) verschwindet genau bei L = L_v; u(t) = (B/a)(cosh(sqrt a t) - 1) löst u'' = a u + B mit u(0) = u'(0) = 0, B t^2/2 löst u'' = B, und der Quotient (cosh(sqrt a t) - 1)/a strebt für a gegen 0+ gegen t^2/2; die Ermakov-Breite fokussiert für 0 <= epsilon <= 1 bei t = pi/(2 omega) auf sigma_0 sqrt epsilon = hbar/(omega sigma_0), auf dem mitbewegten Gebiet |x-c| <= k sigma ist die Kraftschranke k hbar^(2-3b/2)/L^3, die freie Bahn c + p t + (X_0 - c) sqrt(1 + hbar^2 t^2/sigma_0^4) löst die Leitung p + (x - c - p t) hbar^2 t/(sigma_0^4 + hbar^2 t^2), und für b = 1 ist ihre Abweichung von der klassischen Bahn durch k L hbar^(1/2)(sqrt(1 + t^2/L^4) - 1) beschränkt; die Zahlenkontrolle mit hbar = 1/100, b = -1, L = 1, L_v = 13/10 ergibt sigma = 10, sigma_v = 13, die Raten 10^(-8) und 10^(-6), die Werte Q(x) = -x^2/(2 10^8) + 69/(338 10^6), die Schranke 2,0914201183...e-7, das tatsächliche Supremum 69/(338 10^6) = 2,0414...e-7 bei x = 0 sowie die Hierarchiewerte 10^(-4), 0,1584 < 10^(-0,8) < 0,1586 und 100.
-/



open Real Filter Topology

noncomputable section

namespace KlassischerGrenzuebergang

/-! Kürzungsidentität und Newton-Gleichung -/

/-- Kürzungsidentität: mit Leitung v = grad S und symmetrischer Hesse-Matrix ist die
materielle Ableitung des Gradienten gleich Zeitableitung plus Gradient des kinetischen Quadrats. -/
theorem cancellation {n : ℕ} (g dtGrad : Fin n → ℝ) (Hess : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, Hess i j = Hess j i) (i : Fin n) :
    (dtGrad i + ∑ m, Hess i m * g m) - (dtGrad i + ∑ m, g m * Hess m i) = 0 := by
  have : ∑ m, Hess i m * g m = ∑ m, g m * Hess m i :=
    Finset.sum_congr rfl (fun m _ => by rw [hsym i m]; ring)
  rw [this]; ring

/-- Newton-Gleichung des Turms aus dem Feldgradienten der Hamilton-Jacobi-Gleichung. -/
theorem newton_from_hj {n : ℕ} (g dtGrad dV dQ : Fin n → ℝ) (Hess : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, Hess i j = Hess j i)
    (hHJ : ∀ i, dtGrad i + ∑ m, g m * Hess m i + dV i + dQ i = 0) (i : Fin n) :
    dtGrad i + ∑ m, Hess i m * g m = -dV i - dQ i := by
  have h := cancellation g dtGrad Hess hsym i
  have h2 := hHJ i
  linarith

/-- Konstante Leitung und Newton-Gleichung sind nur verträglich, wenn -V' + F = 0 ist. -/
theorem constant_guidance_compat (x : ℝ → ℝ) (p : ℝ) (force : ℝ → ℝ) (t : ℝ)
    (hv : ∀ s, HasDerivAt x p s)
    (hN : HasDerivAt (fun s => deriv x s) (force (x t)) t) :
    force (x t) = 0 := by
  have hd : (fun s => deriv x s) = fun _ => p := by
    funext s; exact (hv s).deriv
  rw [hd] at hN
  exact hN.unique (hasDerivAt_const t p)

/-- Das mitbewegte harmonische Potential hat genau die renormierte Kraft als Gradienten. -/
theorem comoving_potential (ħ c σ K x : ℝ) :
    HasDerivAt (fun y => ħ ^ 2 * (y - c) ^ 2 / (2 * σ ^ 4) + K) (ħ ^ 2 * (x - c) / σ ^ 4) x := by
  have h1 : HasDerivAt (fun y => (y - c) ^ 2) (2 * (x - c) ^ 1 * 1) x :=
    ((hasDerivAt_id x).sub_const c).pow 2
  have h2 := (h1.mul_const (ħ ^ 2 / (2 * σ ^ 4))).add_const K
  convert h2 using 1
  · funext y; ring
  · ring

/-! Raten der Familie -/

theorem faster_than_linear_iff (b : ℝ) : 1 < 2 - 2 * b ↔ b < 1 / 2 := by
  constructor <;> intro h <;> linarith

theorem faster_than_linear (b : ℝ) (hb : b < 1 / 2) :
    Tendsto (fun ħ : ℝ => ħ ^ (2 - 2 * b) / ħ) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < 1 - 2 * b := by linarith
  have h : Tendsto (fun ħ : ℝ => ħ ^ (1 - 2 * b)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 - 2 * b) (Or.inr hpos.le)).tendsto
    rw [Real.zero_rpow hpos.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  rw [show (2 : ℝ) - 2 * b = (1 - 2 * b) + 1 by ring, Real.rpow_add hħ', Real.rpow_one]
  field_simp

theorem not_faster_than_linear (b ħ : ℝ) (hb : 1 / 2 ≤ b) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) :
    ħ ≤ ħ ^ (2 - 2 * b) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hħ hħ1 (show 2 - 2 * b ≤ 1 by linarith)
  rwa [Real.rpow_one] at h

/-- Der Restterm der Ordnung hbar^(2-b) verschwindet genau bei gleicher Vakuum- und Familienbreite. -/
theorem remainder_zero_iff (ħ b L Lv : ℝ) (hħ : 0 < ħ) (hL : 0 < L) (hLv : 0 < Lv) :
    ħ ^ (2 - b) * (1 / (2 * L ^ 2) - 1 / (2 * Lv ^ 2)) = 0 ↔ L = Lv := by
  have hp : ħ ^ (2 - b) ≠ 0 := (Real.rpow_pos_of_pos hħ _).ne'
  rw [mul_eq_zero, or_iff_right hp, sub_eq_zero]
  constructor
  · intro h
    have h2 : L ^ 2 = Lv ^ 2 := by
      field_simp at h; linarith
    nlinarith [sq_nonneg (L - Lv), sq_nonneg (L + Lv)]
  · intro h; rw [h]

/-! Vergleichsfunktion -/

/-- Vergleichsfunktion u(t) = (B/a)(cosh(sqrt a t) - 1). -/
def u (a B t : ℝ) : ℝ := B / a * (cosh (sqrt a * t) - 1)

theorem u_deriv (a B t : ℝ) (ha : 0 < a) :
    HasDerivAt (u a B) (B / sqrt a * sinh (sqrt a * t)) t := by
  have h1 : HasDerivAt (fun s => cosh (sqrt a * s)) (sinh (sqrt a * t) * sqrt a) t := by
    have := (Real.hasDerivAt_cosh (sqrt a * t)).comp t ((hasDerivAt_id t).const_mul (sqrt a))
    simpa using this
  have h2 := (h1.sub_const 1).const_mul (B / a)
  have hs : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq : sqrt a * sqrt a = a := Real.mul_self_sqrt ha.le
  convert h2 using 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hs ha.ne']
  linear_combination (-(B * sinh (sqrt a * t))) * hsq

theorem u_second (a B t : ℝ) (ha : 0 < a) :
    HasDerivAt (fun s => B / sqrt a * sinh (sqrt a * s)) (a * u a B t + B) t := by
  have h1 : HasDerivAt (fun s => sinh (sqrt a * s)) (cosh (sqrt a * t) * sqrt a) t := by
    have := (Real.hasDerivAt_sinh (sqrt a * t)).comp t ((hasDerivAt_id t).const_mul (sqrt a))
    simpa using this
  have h2 := h1.const_mul (B / sqrt a)
  have hs : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  convert h2 using 1
  unfold u
  field_simp
  ring

theorem u_initial (a B : ℝ) : u a B 0 = 0 ∧ B / sqrt a * sinh (sqrt a * 0) = 0 := by
  unfold u; simp

/-- Grenzfall verschwindender Lipschitz-Konstante: u(t) = B t^2/2 löst u'' = B. -/
theorem u_zero_case (B t : ℝ) :
    HasDerivAt (fun s => B * s ^ 2 / 2) (B * t) t ∧ HasDerivAt (fun s => B * s) B t := by
  constructor
  · have := ((hasDerivAt_pow 2 t).const_mul B).div_const 2
    convert this using 1; push_cast; ring
  · simpa using (hasDerivAt_id t).const_mul B

theorem sinh_slope : Tendsto (fun z : ℝ => sinh z / z) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0)
  rw [hasDerivAt_iff_tendsto_slope] at h
  simp only [Real.cosh_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp [slope_def_field]

theorem cosh_quot : Tendsto (fun y : ℝ => (cosh y - 1) / y ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hz : Tendsto (fun y : ℝ => y / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℝ => y / 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa using hy
  have h := (sinh_slope.comp hz).pow 2 |>.const_mul (1 / 2 : ℝ)
  simp only [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := hy
  have hc : cosh y = 1 + 2 * sinh (y / 2) ^ 2 := by
    have := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at this
    rw [this, Real.cosh_sq]; ring
  simp only [Function.comp]
  rw [hc]; field_simp; ring

/-- Für a gegen 0+ strebt der Quotient (cosh(sqrt a t) - 1)/a gegen t^2/2. -/
theorem u_limit (t : ℝ) :
    Tendsto (fun a : ℝ => (cosh (sqrt a * t) - 1) / a) (𝓝[>] 0) (𝓝 (t ^ 2 / 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hy : Tendsto (fun a : ℝ => sqrt a * t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun a : ℝ => sqrt a * t) (𝓝 0) (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.mul continuous_const).tendsto (0 : ℝ) :
          Tendsto (fun a : ℝ => sqrt a * t) (𝓝 0) (𝓝 (sqrt 0 * t)))
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : (0 : ℝ) < a := ha
      exact mul_ne_zero (Real.sqrt_pos.mpr ha').ne' ht
  have h := (cosh_quot.comp hy).const_mul (t ^ 2)
  rw [show t ^ 2 * (1 / 2) = t ^ 2 / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  have hsq : sqrt a ^ 2 = a := Real.sq_sqrt ha'.le
  simp only [Function.comp]
  rw [mul_pow, hsq]
  field_simp

/-! Berichtigung: Fokussierung, mitbewegtes Gebiet, kohärente Familie -/

theorem ermakov_focus (σ0 ε ω : ℝ) (hω : ω ≠ 0) :
    σ0 ^ 2 * (cos (ω * (π / (2 * ω))) ^ 2 + ε * sin (ω * (π / (2 * ω))) ^ 2) = σ0 ^ 2 * ε := by
  rw [show ω * (π / (2 * ω)) = π / 2 by field_simp]
  simp

theorem ermakov_min (ε s : ℝ) (hε1 : ε ≤ 1) :
    ε ≤ cos s ^ 2 + ε * sin s ^ 2 := by
  have h := Real.cos_sq_add_sin_sq s
  nlinarith [sq_nonneg (cos s)]

theorem focus_width (ħ b L ω : ℝ) (hħ : 0 < ħ) (hL : 0 < L) (hω : 0 < ω) :
    L * ħ ^ (b / 2) * sqrt (ħ ^ (2 - 2 * b) / (ω ^ 2 * L ^ 4)) = ħ / (ω * (L * ħ ^ (b / 2))) := by
  have hq : 0 < ħ ^ (b / 2) := Real.rpow_pos_of_pos hħ _
  have h4 : (ħ ^ (b / 2)) ^ 4 = ħ ^ (2 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hħ.le]; ring_nf
  have hr : ħ ^ (2 - 2 * b) = ħ ^ 2 / (ħ ^ (b / 2)) ^ 4 := by
    rw [h4, eq_div_iff (Real.rpow_pos_of_pos hħ _).ne', ← Real.rpow_add hħ]
    rw [show (2 : ℝ) - 2 * b + 2 * b = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hb : ħ ^ (2 - 2 * b) / (ω ^ 2 * L ^ 4) = (ħ / (ω * L ^ 2 * (ħ ^ (b / 2)) ^ 2)) ^ 2 := by
    rw [hr]; field_simp
  have hpos : 0 ≤ ħ / (ω * L ^ 2 * (ħ ^ (b / 2)) ^ 2) := by positivity
  rw [hb, Real.sqrt_sq hpos]
  field_simp

theorem comoving_force_bound (ħ b L k : ℝ) (hħ : 0 < ħ) (hL : 0 < L) :
    ħ ^ (2 - 2 * b) * (k * (L * ħ ^ (b / 2))) / L ^ 4 = k * ħ ^ (2 - 3 * b / 2) / L ^ 3 := by
  have h : ħ ^ (2 - 2 * b) * ħ ^ (b / 2) = ħ ^ (2 - 3 * b / 2) := by
    rw [← Real.rpow_add hħ]; ring_nf
  rw [← h]; field_simp

/-- Die freie Bahn löst die Leitung des tatsächlich entwickelten freien Pakets. -/
theorem free_trajectory (ħ σ0 c p X0 t : ℝ) (hσ : 0 < σ0) :
    HasDerivAt (fun s => c + p * s + (X0 - c) * sqrt (1 + ħ ^ 2 * s ^ 2 / σ0 ^ 4))
      (p + ((c + p * t + (X0 - c) * sqrt (1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4)) - c - p * t) *
        ħ ^ 2 * t / (σ0 ^ 4 + ħ ^ 2 * t ^ 2)) t := by
  have hA : 0 < 1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4 := by positivity
  have h1 : HasDerivAt (fun s => 1 + ħ ^ 2 * s ^ 2 / σ0 ^ 4) (ħ ^ 2 * (2 * t) / σ0 ^ 4) t := by
    have := (((hasDerivAt_pow 2 t).const_mul (ħ ^ 2)).div_const (σ0 ^ 4)).const_add 1
    convert this using 1; push_cast; ring
  have h2 := (h1.sqrt hA.ne').const_mul (X0 - c)
  have h3 := (((hasDerivAt_id t).const_mul p).const_add c).add h2
  convert h3 using 1
  have hs : 0 < sqrt (1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4) := Real.sqrt_pos.mpr hA
  have hsq : sqrt (1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4) ^ 2 = 1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4 :=
    Real.sq_sqrt hA.le
  have hσ4 : 0 < σ0 ^ 4 := by positivity
  have hden : σ0 ^ 4 + ħ ^ 2 * t ^ 2 = σ0 ^ 4 * sqrt (1 + ħ ^ 2 * t ^ 2 / σ0 ^ 4) ^ 2 := by
    rw [hsq]; field_simp
  rw [hden]
  field_simp
  ring

/-- Kohärente Familie b = 1: die freie Bahnabweichung ist von der Ordnung hbar^(1/2). -/
theorem coherent_deviation (ħ L k X0 c t : ℝ) (hħ : 0 < ħ) (hL : 0 < L)
    (hX : |X0 - c| ≤ k * (L * ħ ^ ((1 : ℝ) / 2))) :
    |(X0 - c) * (sqrt (1 + ħ ^ 2 * t ^ 2 / (L * ħ ^ ((1 : ℝ) / 2)) ^ 4) - 1)| ≤
      k * L * ħ ^ ((1 : ℝ) / 2) * (sqrt (1 + t ^ 2 / L ^ 4) - 1) := by
  have hq : (ħ ^ ((1 : ℝ) / 2)) ^ 2 = ħ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hħ.le]; norm_num
  have h4 : (L * ħ ^ ((1 : ℝ) / 2)) ^ 4 = L ^ 4 * ħ ^ 2 := by
    rw [show (L * ħ ^ ((1 : ℝ) / 2)) ^ 4 = L ^ 4 * ((ħ ^ ((1 : ℝ) / 2)) ^ 2) ^ 2 by ring, hq]
  have he : ħ ^ 2 * t ^ 2 / (L * ħ ^ ((1 : ℝ) / 2)) ^ 4 = t ^ 2 / L ^ 4 := by
    rw [h4]; field_simp
  rw [he, abs_mul]
  have hge : 0 ≤ sqrt (1 + t ^ 2 / L ^ 4) - 1 := by
    have : 1 ≤ sqrt (1 + t ^ 2 / L ^ 4) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 0 ≤ t ^ 2 / L ^ 4 := by positivity
      linarith
    linarith
  rw [abs_of_nonneg hge]
  have := mul_le_mul_of_nonneg_right hX hge
  linarith

/-! Zahlenkontrolle -/

theorem sigma_value : (1 : ℝ) * (1 / 100 : ℝ) ^ ((-1 : ℝ) / 2) = 10 := by
  have hx : 0 < (1 / 100 : ℝ) ^ ((-1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : ((1 / 100 : ℝ) ^ ((-1 : ℝ) / 2)) ^ 2 = 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [h2, hx]

theorem sigma_v_value : (13 / 10 : ℝ) * (1 / 100 : ℝ) ^ ((-1 : ℝ) / 2) = 13 := by
  have h := sigma_value
  linarith

theorem rate_values :
    (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * (-1)) = 1 / 10 ^ 8 ∧
      (1 / 100 : ℝ) ^ ((2 : ℝ) - (-1)) = 1 / 10 ^ 6 := by
  constructor
  · rw [show (2 : ℝ) - 2 * (-1) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  · rw [show (2 : ℝ) - (-1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

/-- Q_ren der Kontrolle in geschlossener Form (x = phi - c). -/
def Qc (x : ℝ) : ℝ := -(1 / 10 ^ 8) * x ^ 2 / (2 * 1 ^ 4) +
  (1 / 10 ^ 6) * (1 / (2 * 1 ^ 2) - 1 / (2 * (13 / 10) ^ 2))

theorem Qc_closed (x : ℝ) : Qc x = -x ^ 2 / (2 * 10 ^ 8) + 69 / (338 * 10 ^ 6) := by
  unfold Qc; ring

theorem Qc_samples :
    1991420 / 10 ^ 13 < Qc 1 ∧ Qc 1 < 1991421 / 10 ^ 13 ∧
    2028920 / 10 ^ 13 < Qc (1 / 2) ∧ Qc (1 / 2) < 2028921 / 10 ^ 13 ∧
    2041420 / 10 ^ 13 < Qc 0 ∧ Qc 0 < 2041421 / 10 ^ 13 ∧
    Qc (-1) = Qc 1 ∧ Qc (-1 / 2) = Qc (1 / 2) := by
  simp only [Qc_closed]; norm_num

/-- Die Hauptschranke (3) der Kontrolle. -/
theorem main_bound_value :
    2091420118343 / 10 ^ 19 < (1 / 10 ^ 8) * 1 ^ 2 / (2 * 1 ^ 4) +
      (1 / 10 ^ 6) * |1 / (2 * 1 ^ 2) - 1 / (2 * (13 / 10 : ℝ) ^ 2)| ∧
    (1 / 10 ^ 8) * 1 ^ 2 / (2 * 1 ^ 4) +
      (1 / 10 ^ 6) * |1 / (2 * 1 ^ 2) - 1 / (2 * (13 / 10 : ℝ) ^ 2)| < 2091420118344 / 10 ^ 19 := by
  rw [abs_of_pos (by norm_num)]; norm_num

/-- Das tatsächliche Supremum von |Q_ren| auf |x| <= 1 ist Q(0) = 69/(338 10^6), echt kleiner als die Schranke. -/
theorem actual_sup (x : ℝ) (hx : |x| ≤ 1) :
    |Qc x| ≤ Qc 0 ∧ Qc 0 = 69 / (338 * 10 ^ 6) ∧ Qc 0 < 2091420118343 / 10 ^ 19 := by
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  refine ⟨?_, by rw [Qc_closed]; norm_num, by rw [Qc_closed]; norm_num⟩
  rw [Qc_closed, Qc_closed, abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem force_bound_value : (1 / 100 : ℝ) ^ (4 : ℕ) * 1 / 1 ^ 4 = 1 / 10 ^ 8 := by norm_num

theorem hierarchy_b0 :
    (1 : ℝ) * (1 / 100 : ℝ) ^ ((0 : ℝ) / 2) = 1 ∧ (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * 0) = 1 / 10 ^ 4 := by
  constructor
  · simp
  · rw [show (2 : ℝ) - 2 * 0 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

theorem hierarchy_b08 :
    (1 / 100 : ℝ) ^ ((4 / 5 : ℝ) / 2) = (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * (4 / 5)) ∧
    1584 / 10000 < (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * (4 / 5)) ∧
    (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * (4 / 5)) < 1586 / 10000 := by
  have he : (2 : ℝ) - 2 * (4 / 5) = 2 / 5 := by norm_num
  refine ⟨by rw [he]; norm_num, ?_⟩
  rw [he]
  set x := (1 / 100 : ℝ) ^ ((2 : ℝ) / 5) with hxdef
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : x ^ 5 = 1 / 10000 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hx.le (not_lt.mp h) 5
    rw [h5] at this; norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 5
    rw [h5] at this; norm_num at this

theorem hierarchy_b15 : (1 / 100 : ℝ) ^ ((2 : ℝ) - 2 * (3 / 2)) = 100 := by
  rw [show (2 : ℝ) - 2 * (3 / 2) = -1 by norm_num, Real.rpow_neg_one]; norm_num

end KlassischerGrenzuebergang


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
