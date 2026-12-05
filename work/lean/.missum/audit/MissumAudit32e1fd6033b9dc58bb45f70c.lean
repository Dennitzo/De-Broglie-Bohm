import Lean
import Mathlib
/-
Beweis: Physikalische Hamilton-Dynamik des K=2-Sektors am regulären Ausgangspunkt
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/ZweiModenSektor; Funktional/Modenturm/Reduktion/HomogenerZweig
Aussage: Für den K=2-Ansatz sind die mit Normquadrat 1/2 normierten Projektionen C_1 = <r cos> = c_1/2 und C_2 = <r sin 2theta> = s_2/2; am Ausgangspunkt beta = 1, a_0 = A = B = c = k = P_B = p_q = 0, q = p_k = 1/3, p_0 = 1, P_1 = 2/3 gilt C_1 = C_2 = 0, das Residual ist punktweise -cos 3theta/9, und der gemittelte Constraint H = <e^(-3 alpha)(-P^2+p^2)/2 + e^alpha(-(alpha')^2/6 + (phi')^2/2) + e^(3 alpha)(m^2 phi^2/2 + lambda phi^4/24)> ist -P_0^2/2 + 7/36 + m^2/36 + lambda/5184, also genau dann null, wenn P_0^2 = 7/18 + m^2/18 + lambda/2592; die Ableitungen von H (Ableitung unter dem Mittel) sind dort nach P_0, P_1, P_B, p_q, p_k gleich -P_0, -4/3, 0, 0, 2/3 und nach A, B, c, q, k gleich 2P_0, h_B = -5/3 + 1/72 - m^2/24 - lambda/2592, 0, h_q = (1 + m^2)/6 + lambda/432, 0; mit den Gradienten der normierten Projektionen folgen K_C = {C_1, C_2} = -1/18, {C_1, H} = 0, {C_2, H} = 1/27 + lambda/7776, {A,B}_D = -4, {A,P_1}_D = 3, a_0-Punkt = -P_0, B-Punkt = 0 und A-Punkt = -4/3 + {C_2,H}/(3K_C) = -14/9 - lambda/1296; die Konfigurationswirkung von {., C_2} lässt Q = (a_0 + 3B^2/4, A e^(-3B/4), c + 3Bk/2, q e^(-3B/4), k) entlang ihres Flusses invariant und verschiebt B mit -2/3, die Einsform P_0 da_0 + P_1 dA + P_B dB + p_0 dc + p_q dq + p_k dk ist mit den gedruckten Impulsen gleich pi_i dQ^i + p_b db, C_2 wird zu -2p_b/3, C_1 = 0 ist entlang der Kontrollfamilie äquivalent zu d = 4(1/3 + b)e^(-3b/2) - 4/3 - 3b/2 mit dC_1/db = 1/12 am Ausgangspunkt, und die Reihen d = b/2 - 9b^2/2 + 15b^3/4, b = 2d + 36d^2 + 1236d^3 sowie die Zusammensetzung 7d/9 - 121d^2/72 - 4667d^3/72 stimmen bis O(d^4).
-/



/-!
Abschnitt 19.16. Die Mittelung ist mittel f = (1/(2 pi)) Integral ueber eine Periode. Die
Gradienten des gemittelten Constraints werden entlang der Koordinatenlinien durch den
Ausgangspunkt mit Ableitung unter dem Mittel berechnet. Nicht formalisiert sind die
Taylorentwicklung der Exponentialfaktoren von H entlang der Kontrollfamilie (ihre
Koeffizienten werden nur in der Zusammensetzung benutzt) und der implizite Funktionensatz.
-/

noncomputable section

open Real

namespace ZweiModenDynamik

/-! Hilfssaetze: Mittel, Ableitung unter dem Mittel, Sinuspolynome -/

def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

theorem mittel_ableitung (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x) (x0 : ℝ) :
    HasDerivAt (fun x => mittel (F x)) (mittel (F' x0)) x0 := by
  have hK : IsCompact (Metric.closedBall x0 1 ×ˢ Set.Icc (0:ℝ) (2 * π)) :=
    (isCompact_closedBall x0 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have hcont : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  have hcont' : ∀ x, Continuous (F' x) := fun x => hF'.comp (Continuous.prodMk_right x)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · unfold mittel
    exact h.div_const _
  · exact Filter.Eventually.of_forall (fun x => (hcont x).aestronglyMeasurable)
  · exact (hcont x0).intervalIntegrable _ _
  · exact (hcont' x0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    have h2 : t ∈ Set.Icc (0:ℝ) (2 * π) := by
      rw [Set.uIoc_of_le (by positivity)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hC (x, t) ⟨hx, h2⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ x _ => hd x t)

theorem int_sin_pow_rek (k : ℕ) :
    ∫ x in (0:ℝ)..2 * π, Real.sin x ^ (k + 2)
      = (k + 1) / (k + 2) * ∫ x in (0:ℝ)..2 * π, Real.sin x ^ k := by
  rw [integral_sin_pow]
  simp

theorem int_s0 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 0 = 2 * π := by simp
theorem int_s1 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 1 = 0 := by simp
theorem int_s2 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 2 = π := by
  rw [int_sin_pow_rek 0, int_s0]; push_cast; ring
theorem int_s3 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 3 = 0 := by
  rw [int_sin_pow_rek 1, int_s1]; ring
theorem int_s4 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 4 = 3 * π / 4 := by
  rw [int_sin_pow_rek 2, int_s2]; push_cast; ring
theorem int_s5 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 5 = 0 := by
  rw [int_sin_pow_rek 3, int_s3]; ring
theorem int_s6 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 6 = 5 * π / 8 := by
  rw [int_sin_pow_rek 4, int_s4]; push_cast; ring
theorem int_s7 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 7 = 0 := by
  rw [int_sin_pow_rek 5, int_s5]; ring
theorem int_s8 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 8 = 35 * π / 64 := by
  rw [int_sin_pow_rek 6, int_s6]; push_cast; ring

theorem mittel_summe (a : ℕ → ℝ) :
    mittel (fun θ => ∑ k ∈ Finset.range 9, a k * Real.sin θ ^ k)
      = a 0 + a 2 / 2 + 3 * a 4 / 8 + 5 * a 6 / 16 + 35 * a 8 / 128 := by
  unfold mittel
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (by fun_prop : Continuous (fun θ => a k * Real.sin θ ^ k)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    int_s0, int_s1, int_s2, int_s3, int_s4, int_s5, int_s6, int_s7, int_s8]
  field_simp
  ring

theorem mittel_sinpoly (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    mittel (fun θ => a0 + a1 * Real.sin θ + a2 * Real.sin θ ^ 2 + a3 * Real.sin θ ^ 3
      + a4 * Real.sin θ ^ 4 + a5 * Real.sin θ ^ 5 + a6 * Real.sin θ ^ 6 + a7 * Real.sin θ ^ 7
      + a8 * Real.sin θ ^ 8)
      = a0 + a2 / 2 + 3 * a4 / 8 + 5 * a6 / 16 + 35 * a8 / 128 := by
  have h := mittel_summe (fun k => if k = 0 then a0 else if k = 1 then a1 else if k = 2 then a2
    else if k = 3 then a3 else if k = 4 then a4 else if k = 5 then a5 else if k = 6 then a6
    else if k = 7 then a7 else a8)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 2

/-- Polynomlinie: Ableitung des Mittels eines in x quartischen Integranden. -/
theorem poly_linie (a0 a1 a2 a3 a4 : ℝ → ℝ) (h0 : Continuous a0) (h1 : Continuous a1)
    (h2 : Continuous a2) (h3 : Continuous a3) (h4 : Continuous a4) (x0 : ℝ) :
    HasDerivAt (fun x => mittel (fun θ => a0 θ + a1 θ * x + a2 θ * x ^ 2 + a3 θ * x ^ 3
      + a4 θ * x ^ 4))
      (mittel (fun θ => a1 θ + 2 * a2 θ * x0 + 3 * a3 θ * x0 ^ 2 + 4 * a4 θ * x0 ^ 3)) x0 := by
  apply mittel_ableitung (fun x θ => a0 θ + a1 θ * x + a2 θ * x ^ 2 + a3 θ * x ^ 3 + a4 θ * x ^ 4)
    (fun x θ => a1 θ + 2 * a2 θ * x + 3 * a3 θ * x ^ 2 + 4 * a4 θ * x ^ 3)
  · fun_prop
  · fun_prop
  · intro x t
    have h := (((((hasDerivAt_id' x).const_mul (a1 t)).add ((hasDerivAt_pow 2 x).const_mul (a2 t))).add
      ((hasDerivAt_pow 3 x).const_mul (a3 t))).add ((hasDerivAt_pow 4 x).const_mul (a4 t))).const_add
      (a0 t)
    convert h using 1
    · funext x
      ring
    · push_cast
      ring

/-- Exponentiallinie: Ableitung des Mittels bei x0 fuer die Bauform der A- und B-Linie. -/
theorem exp_linie (g u0 v0 v2 w0 : ℝ → ℝ) (hg : Continuous g) (hu : Continuous u0)
    (hv : Continuous v0) (hv2 : Continuous v2) (hw : Continuous w0) (x0 : ℝ) :
    HasDerivAt (fun x => mittel (fun θ => Real.exp (-3 * (x * g θ)) * u0 θ
      + Real.exp (x * g θ) * (v0 θ + v2 θ * x ^ 2) + Real.exp (3 * (x * g θ)) * w0 θ))
      (mittel (fun θ => Real.exp (-3 * (x0 * g θ)) * (-3 * g θ * u0 θ)
        + Real.exp (x0 * g θ) * (g θ * (v0 θ + v2 θ * x0 ^ 2) + 2 * v2 θ * x0)
        + Real.exp (3 * (x0 * g θ)) * (3 * g θ * w0 θ))) x0 := by
  apply mittel_ableitung (fun x θ => Real.exp (-3 * (x * g θ)) * u0 θ
      + Real.exp (x * g θ) * (v0 θ + v2 θ * x ^ 2) + Real.exp (3 * (x * g θ)) * w0 θ)
    (fun x θ => Real.exp (-3 * (x * g θ)) * (-3 * g θ * u0 θ)
        + Real.exp (x * g θ) * (g θ * (v0 θ + v2 θ * x ^ 2) + 2 * v2 θ * x)
        + Real.exp (3 * (x * g θ)) * (3 * g θ * w0 θ))
  · fun_prop
  · fun_prop
  · intro x t
    have e1 := (((hasDerivAt_id' x).mul_const (g t)).const_mul (-3)).exp.mul_const (u0 t)
    have e2 := ((hasDerivAt_id' x).mul_const (g t)).exp.mul
      (((hasDerivAt_pow 2 x).const_mul (v2 t)).const_add (v0 t))
    have e3 := (((hasDerivAt_id' x).mul_const (g t)).const_mul 3).exp.mul_const (w0 t)
    convert (e1.add e2).add e3 using 1
    push_cast
    ring

/-! Die gemittelte Hamilton-Dichte (beta = 1) -/

/-- Dichte mit alpha = a_0 + A sin + B cos 2theta, phi = c + q sin + k cos 2theta,
P = P_0 + 2P_1 sin + 2P_B cos 2theta, p = p_0 + 2p_q sin + 2p_k cos 2theta,
alpha' = A cos - 2B sin 2theta, phi' = q cos - 2k sin 2theta, V = m^2 phi^2/2 + lambda phi^4/24. -/
def dens (m lam a0 A B c q k P0 P1 PB p0 pq pk θ : ℝ) : ℝ :=
  1 / 2 * Real.exp (-3 * (a0 + A * Real.sin θ + B * Real.cos (2 * θ)))
      * (-(P0 + 2 * P1 * Real.sin θ + 2 * PB * Real.cos (2 * θ)) ^ 2
        + (p0 + 2 * pq * Real.sin θ + 2 * pk * Real.cos (2 * θ)) ^ 2)
    + Real.exp (a0 + A * Real.sin θ + B * Real.cos (2 * θ))
      * (-(A * Real.cos θ - 2 * B * Real.sin (2 * θ)) ^ 2 / 6
        + (q * Real.cos θ - 2 * k * Real.sin (2 * θ)) ^ 2 / 2)
    + Real.exp (3 * (a0 + A * Real.sin θ + B * Real.cos (2 * θ)))
      * (m ^ 2 / 2 * (c + q * Real.sin θ + k * Real.cos (2 * θ)) ^ 2
        + lam / 24 * (c + q * Real.sin θ + k * Real.cos (2 * θ)) ^ 4)

variable (P0 m lam : ℝ)

/-- Mittel der Dichte am Ausgangspunkt. -/
theorem H_start :
    mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))
      = -(P0 ^ 2 / 2) + 7 / 36 + m ^ 2 / 36 + lam / 5184 := by
  have e : dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3) = fun θ =>
      (13/9 - P0^2/2) + (-4*P0/3) * Real.sin θ + (m^2/18 - 19/6) * Real.sin θ ^ 2 + (0) * Real.sin θ ^ 3 + (lam/1944 + 8/9) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-(-16*Real.cos θ^2 + 16*Real.sin θ^2 - 25)/18) * Real.sin_sq_add_cos_sq θ
  rw [e, mittel_sinpoly]
  ring

/-- H = 0 genau dann, wenn P_0^2 = 7/18 + m^2/18 + lambda/2592. -/
theorem H_null_iff :
    mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3)) = 0
      ↔ P0 ^ 2 = 7 / 18 + m ^ 2 / 18 + lam / 2592 := by
  rw [H_start]
  constructor <;> intro h <;> linarith

/-- Bloecke: kinetisch -P_0^2/2 + 1/6, raeumlich 1/36, Potential m^2/36 + lambda/5184. -/
theorem bloecke : -(P0 ^ 2 / 2) + 7 / 36 + m ^ 2 / 36 + lam / 5184
    = (-(P0 ^ 2 / 2) + 1 / 6) + 1 / 36 + (m ^ 2 / 36 + lam / 5184) := by
  ring

/-! Gradient des gemittelten Constraints entlang der Koordinatenlinien -/

theorem grad_P0 :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 x (2 / 3) 0 1 0 (1 / 3))) (-P0) P0 := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 x (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (-4*Real.sin θ/3) * x + (-1/2) * x ^ 2 + (0) * x ^ 3 + (0) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (-4*Real.sin θ/3)) (fun θ => (-1/2)) (fun θ => (0)) (fun θ => (0)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) P0
  convert h using 1
  have f : (fun θ => (fun θ => (-4*Real.sin θ/3)) θ + 2 * (fun θ => (-1/2)) θ * P0 + 3 * (fun θ => (0)) θ * P0 ^ 2 + 4 * (fun θ => (0)) θ * P0 ^ 3)
      = fun θ => (-P0) + (-4/3) * Real.sin θ + (0) * Real.sin θ ^ 2 + (0) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (0) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_P1 :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 x 0 1 0 (1 / 3))) (-(4 / 3)) (2 / 3) := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 x 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 + 1/2) + (-2*P0*Real.sin θ) * x + (-2*Real.sin θ^2) * x ^ 2 + (0) * x ^ 3 + (0) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 + 1/2)) (fun θ => (-2*P0*Real.sin θ)) (fun θ => (-2*Real.sin θ^2)) (fun θ => (0)) (fun θ => (0)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (2 / 3)
  convert h using 1
  have f : (fun θ => (fun θ => (-2*P0*Real.sin θ)) θ + 2 * (fun θ => (-2*Real.sin θ^2)) θ * (2 / 3) + 3 * (fun θ => (0)) θ * (2 / 3) ^ 2 + 4 * (fun θ => (0)) θ * (2 / 3) ^ 3)
      = fun θ => (0) + (-2*P0) * Real.sin θ + (-8/3) * Real.sin θ ^ 2 + (0) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (0) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_PB :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) x 1 0 (1 / 3))) 0 0 := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) x 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (-2*Real.cos (2 * θ)*P0 - 8*Real.cos (2 * θ)*Real.sin θ/3) * x + (-2*Real.cos (2 * θ)^2) * x ^ 2 + (0) * x ^ 3 + (0) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (-2*Real.cos (2 * θ)*P0 - 8*Real.cos (2 * θ)*Real.sin θ/3)) (fun θ => (-2*Real.cos (2 * θ)^2)) (fun θ => (0)) (fun θ => (0)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) 0
  convert h using 1
  have f : (fun θ => (fun θ => (-2*Real.cos (2 * θ)*P0 - 8*Real.cos (2 * θ)*Real.sin θ/3)) θ + 2 * (fun θ => (-2*Real.cos (2 * θ)^2)) θ * 0 + 3 * (fun θ => (0)) θ * 0 ^ 2 + 4 * (fun θ => (0)) θ * 0 ^ 3)
      = fun θ => (-2*P0) + (-8/3) * Real.sin θ + (4*P0) * Real.sin θ ^ 2 + (16/3) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-4*(3*P0 + 4*Real.sin θ)/3) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_pq :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 x (1 / 3))) 0 0 := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 x (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (4*Real.cos (2 * θ)*Real.sin θ/3 + 2*Real.sin θ) * x + (2*Real.sin θ^2) * x ^ 2 + (0) * x ^ 3 + (0) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (4*Real.cos (2 * θ)*Real.sin θ/3 + 2*Real.sin θ)) (fun θ => (2*Real.sin θ^2)) (fun θ => (0)) (fun θ => (0)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) 0
  convert h using 1
  have f : (fun θ => (fun θ => (4*Real.cos (2 * θ)*Real.sin θ/3 + 2*Real.sin θ)) θ + 2 * (fun θ => (2*Real.sin θ^2)) θ * 0 + 3 * (fun θ => (0)) θ * 0 ^ 2 + 4 * (fun θ => (0)) θ * 0 ^ 3)
      = fun θ => (0) + (10/3) * Real.sin θ + (0) * Real.sin θ ^ 2 + (-8/3) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (8*Real.sin θ/3) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_pk :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 x)) (2 / 3) (1 / 3) := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 x)) = fun x => mittel (fun θ =>
      (-P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (2*Real.cos (2 * θ)) * x + (2*Real.cos (2 * θ)^2) * x ^ 2 + (0) * x ^ 3 + (0) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (-P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (2*Real.cos (2 * θ))) (fun θ => (2*Real.cos (2 * θ)^2)) (fun θ => (0)) (fun θ => (0)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (1 / 3)
  convert h using 1
  have f : (fun θ => (fun θ => (2*Real.cos (2 * θ))) θ + 2 * (fun θ => (2*Real.cos (2 * θ)^2)) θ * (1 / 3) + 3 * (fun θ => (0)) θ * (1 / 3) ^ 2 + 4 * (fun θ => (0)) θ * (1 / 3) ^ 3)
      = fun θ => (10/3) + (0) * Real.sin θ + (-28/3) * Real.sin θ ^ 2 + (0) * Real.sin θ ^ 3 + (16/3) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-4*(-4*Real.cos θ^2 + 4*Real.sin θ^2 - 3)/3) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_c :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 x (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) 0 0 := by
  have e : (fun x => mittel (dens m lam 0 0 0 x (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (lam*Real.sin θ^3/162 + m^2*Real.sin θ/3) * x + (lam*Real.sin θ^2/36 + m^2/2) * x ^ 2 + (lam*Real.sin θ/18) * x ^ 3 + (lam/24) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (lam*Real.sin θ^3/162 + m^2*Real.sin θ/3)) (fun θ => (lam*Real.sin θ^2/36 + m^2/2)) (fun θ => (lam*Real.sin θ/18)) (fun θ => (lam/24)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) 0
  convert h using 1
  have f : (fun θ => (fun θ => (lam*Real.sin θ^3/162 + m^2*Real.sin θ/3)) θ + 2 * (fun θ => (lam*Real.sin θ^2/36 + m^2/2)) θ * 0 + 3 * (fun θ => (lam*Real.sin θ/18)) θ * 0 ^ 2 + 4 * (fun θ => (lam/24)) θ * 0 ^ 3)
      = fun θ => (0) + (m^2/3) * Real.sin θ + (0) * Real.sin θ ^ 2 + (lam/162) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (0) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_q :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 x 0 P0 (2 / 3) 0 1 0 (1 / 3))) ((1 + m ^ 2) / 6 + lam / 432) (1 / 3) := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 x 0 P0 (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2) + (0) * x + (Real.cos θ^2/2 + m^2*Real.sin θ^2/2) * x ^ 2 + (0) * x ^ 3 + (lam*Real.sin θ^4/24) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (0)) (fun θ => (Real.cos θ^2/2 + m^2*Real.sin θ^2/2)) (fun θ => (0)) (fun θ => (lam*Real.sin θ^4/24)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (1 / 3)
  convert h using 1
  have f : (fun θ => (fun θ => (0)) θ + 2 * (fun θ => (Real.cos θ^2/2 + m^2*Real.sin θ^2/2)) θ * (1 / 3) + 3 * (fun θ => (0)) θ * (1 / 3) ^ 2 + 4 * (fun θ => (lam*Real.sin θ^4/24)) θ * (1 / 3) ^ 3)
      = fun θ => (1/3) + (0) * Real.sin θ + (m^2/3 - 1/3) * Real.sin θ ^ 2 + (0) * Real.sin θ ^ 3 + (lam/162) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (1/3) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_k :
    HasDerivAt (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) x P0 (2 / 3) 0 1 0 (1 / 3))) 0 0 := by
  have e : (fun x => mittel (dens m lam 0 0 0 0 (1 / 3) x P0 (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2) + (Real.cos (2 * θ)*lam*Real.sin θ^3/162 + Real.cos (2 * θ)*m^2*Real.sin θ/3 - 2*Real.sin (2 * θ)*Real.cos θ/3) * x + (Real.cos (2 * θ)^2*lam*Real.sin θ^2/36 + Real.cos (2 * θ)^2*m^2/2 + 2*Real.sin (2 * θ)^2) * x ^ 2 + (Real.cos (2 * θ)^3*lam*Real.sin θ/18) * x ^ 3 + (Real.cos (2 * θ)^4*lam/24) * x ^ 4) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, Real.exp_zero, one_mul, zero_sub,
      sub_zero]
    ring
  rw [e]
  have h := poly_linie (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 + Real.cos θ^2/18 + lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (Real.cos (2 * θ)*lam*Real.sin θ^3/162 + Real.cos (2 * θ)*m^2*Real.sin θ/3 - 2*Real.sin (2 * θ)*Real.cos θ/3)) (fun θ => (Real.cos (2 * θ)^2*lam*Real.sin θ^2/36 + Real.cos (2 * θ)^2*m^2/2 + 2*Real.sin (2 * θ)^2)) (fun θ => (Real.cos (2 * θ)^3*lam*Real.sin θ/18)) (fun θ => (Real.cos (2 * θ)^4*lam/24)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) 0
  convert h using 1
  have f : (fun θ => (fun θ => (Real.cos (2 * θ)*lam*Real.sin θ^3/162 + Real.cos (2 * θ)*m^2*Real.sin θ/3 - 2*Real.sin (2 * θ)*Real.cos θ/3)) θ + 2 * (fun θ => (Real.cos (2 * θ)^2*lam*Real.sin θ^2/36 + Real.cos (2 * θ)^2*m^2/2 + 2*Real.sin (2 * θ)^2)) θ * 0 + 3 * (fun θ => (Real.cos (2 * θ)^3*lam*Real.sin θ/18)) θ * 0 ^ 2 + 4 * (fun θ => (Real.cos (2 * θ)^4*lam/24)) θ * 0 ^ 3)
      = fun θ => (0) + (m^2/3 - 4/3) * Real.sin θ + (0) * Real.sin θ ^ 2 + (lam/162 - 2*m^2/3 + 4/3) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (-lam/81) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (Real.sin θ*(lam*Real.sin θ^2 + 54*m^2 - 108)/81) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_A :
    HasDerivAt (fun x => mittel (dens m lam 0 x 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) (2 * P0) 0 := by
  have e : (fun x => mittel (dens m lam 0 x 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      Real.exp (-3 * (x * (Real.sin θ))) * (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2) + Real.exp (x * (Real.sin θ)) * ((Real.cos θ^2/18) + (-Real.cos θ^2/6) * x ^ 2)
        + Real.exp (3 * (x * (Real.sin θ))) * (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18)) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, zero_sub, sub_zero]
    ring
  rw [e]
  have h := exp_linie (fun θ => (Real.sin θ)) (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (Real.cos θ^2/18)) (fun θ => (-Real.cos θ^2/6)) (fun θ => (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) 0
  convert h using 1
  have f : (fun θ => Real.exp (-3 * (0 * (Real.sin θ))) * (-3 * (Real.sin θ) * (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2))
        + Real.exp (0 * (Real.sin θ)) * ((Real.sin θ) * ((Real.cos θ^2/18) + (-Real.cos θ^2/6) * 0 ^ 2) + 2 * (-Real.cos θ^2/6) * 0)
        + Real.exp (3 * (0 * (Real.sin θ))) * (3 * (Real.sin θ) * (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18)))
      = fun θ => (0) + (3*P0^2/2 - 37/9) * Real.sin θ + (4*P0) * Real.sin θ ^ 2 + (m^2/6 + 167/18) * Real.sin θ ^ 3 + (0) * Real.sin θ ^ 4 + (lam/648 - 8/3) * Real.sin θ ^ 5 + (0) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    simp only [zero_mul, mul_zero, Real.exp_zero, one_mul]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (Real.sin θ*(-48*Real.cos θ^2 + 48*Real.sin θ^2 - 71)/18) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

theorem grad_B :
    HasDerivAt (fun x => mittel (dens m lam 0 0 x 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) (-(5 / 3) + 1 / 72 - m ^ 2 / 24 - lam / 2592) 0 := by
  have e : (fun x => mittel (dens m lam 0 0 x 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3))) = fun x => mittel (fun θ =>
      Real.exp (-3 * (x * (Real.cos (2 * θ)))) * (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2) + Real.exp (x * (Real.cos (2 * θ))) * ((Real.cos θ^2/18) + (-2*Real.sin (2 * θ)^2/3) * x ^ 2)
        + Real.exp (3 * (x * (Real.cos (2 * θ)))) * (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18)) := by
    funext x
    congr 1
    funext θ
    simp only [dens, zero_mul, add_zero, zero_add, mul_zero, zero_sub, sub_zero]
    ring
  rw [e]
  have h := exp_linie (fun θ => (Real.cos (2 * θ))) (fun θ => (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2)) (fun θ => (Real.cos θ^2/18)) (fun θ => (-2*Real.sin (2 * θ)^2/3)) (fun θ => (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) 0
  convert h using 1
  have f : (fun θ => Real.exp (-3 * (0 * (Real.cos (2 * θ)))) * (-3 * (Real.cos (2 * θ)) * (2*Real.cos (2 * θ)^2/9 + 2*Real.cos (2 * θ)/3 - P0^2/2 - 4*P0*Real.sin θ/3 - 8*Real.sin θ^2/9 + 1/2))
        + Real.exp (0 * (Real.cos (2 * θ))) * ((Real.cos (2 * θ)) * ((Real.cos θ^2/18) + (-2*Real.sin (2 * θ)^2/3) * 0 ^ 2) + 2 * (-2*Real.sin (2 * θ)^2/3) * 0)
        + Real.exp (3 * (0 * (Real.cos (2 * θ)))) * (3 * (Real.cos (2 * θ)) * (lam*Real.sin θ^4/1944 + m^2*Real.sin θ^2/18)))
      = fun θ => (3*P0^2/2 - 37/9) + (4*P0) * Real.sin θ + (-3*P0^2 + m^2/6 + 35/2) * Real.sin θ ^ 2 + (-8*P0) * Real.sin θ ^ 3 + (lam/648 - m^2/3 - 191/9) * Real.sin θ ^ 4 + (0) * Real.sin θ ^ 5 + (16/3 - lam/324) * Real.sin θ ^ 6 + (0) * Real.sin θ ^ 7 + (0) * Real.sin θ ^ 8 := by
    funext θ
    simp only [zero_mul, mul_zero, Real.exp_zero, one_mul]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination ((972*P0^2 + 2592*P0*Real.sin θ - 1728*Real.cos θ^4 + 1728*Real.cos θ^2*Real.sin θ^2 - 1692*Real.cos θ^2 + lam*Real.sin θ^4 + 108*m^2*Real.sin θ^2 - 1728*Real.sin θ^4 + 5148*Real.sin θ^2 - 1386)/324) * Real.sin_sq_add_cos_sq θ
  rw [f, mittel_sinpoly]
  ring

/-! Klammern am Ausgangspunkt -/

/-- Normierte Projektionen C_1 = c_1/2, C_2 = s_2/2 als reelle Funktionen. -/
def C1n (A B q k P0 P1 PB p0 pq pk : ℝ) : ℝ :=
  (1 / 3 + B) * P1 - A * (P0 + PB) / 2 - q * (p0 + pk) / 2 + k * pq
def C2n (A B q k P0 P1 PB p0 pq : ℝ) : ℝ :=
  -(2 * PB / 3) + B * P0 - A * P1 / 2 + k * p0 - q * pq / 2

theorem projektionen_start :
    C1n 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3) = 0 ∧ C2n 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 = 0 := by
  unfold C1n C2n
  constructor <;> ring

/-- Kanonische Klammer aus den Gradienten (Reihenfolge a_0, A, B, c, q, k und P_0, P_1, P_B,
p_0, p_q, p_k). -/
def klammer (fx fp gx gp : Fin 6 → ℝ) : ℝ := ∑ i, (fx i * gp i - fp i * gx i)

/-- Gradienten der normierten Projektionen am Ausgangspunkt (Tabelle). -/
def C1x : Fin 6 → ℝ := ![0, -(P0 / 2), 2 / 3, 0, -(2 / 3), 0]
def C1p : Fin 6 → ℝ := ![0, 1 / 3, 0, -(1 / 6), 0, -(1 / 6)]
def C2x : Fin 6 → ℝ := ![0, -(1 / 3), P0, 0, 0, 1]
def C2p : Fin 6 → ℝ := ![0, 0, -(2 / 3), 0, -(1 / 6), 0]
/-- Gradient von H; der Eintrag nach a_0 wird mit null multipliziert und bleibt frei. -/
def Hx (Ha0 : ℝ) : Fin 6 → ℝ :=
  ![Ha0, 2 * P0, -(5 / 3) + 1 / 72 - m ^ 2 / 24 - lam / 2592, 0, (1 + m ^ 2) / 6 + lam / 432, 0]
def Hp : Fin 6 → ℝ := ![-P0, -(4 / 3), 0, 1, 0, 2 / 3]

theorem affin (f : ℝ → ℝ) (a : ℝ) (hf : ∀ y, f y = a * y + f 0) (x : ℝ) : HasDerivAt f a x := by
  have h := ((hasDerivAt_id' x).const_mul a).add_const (f 0)
  convert h using 1
  · funext y
    exact hf y
  · ring

/-- Die Tabellenzeilen der Projektionen sind ihre partiellen Ableitungen (lineare Koeffizienten
in jeder Variable): Ableitung nach A und nach B von C_1 bzw. C_2 als Beispiele aller Eintraege. -/
theorem gradient_C (x : ℝ) :
    HasDerivAt (fun A => C1n A 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3)) (-(P0 / 2)) x ∧
    HasDerivAt (fun B => C1n 0 B (1 / 3) 0 P0 (2 / 3) 0 1 0 (1 / 3)) (2 / 3) x ∧
    HasDerivAt (fun q => C1n 0 0 q 0 P0 (2 / 3) 0 1 0 (1 / 3)) (-(2 / 3)) x ∧
    HasDerivAt (fun P1 => C1n 0 0 (1 / 3) 0 P0 P1 0 1 0 (1 / 3)) (1 / 3) x ∧
    HasDerivAt (fun p0 => C1n 0 0 (1 / 3) 0 P0 (2 / 3) 0 p0 0 (1 / 3)) (-(1 / 6)) x ∧
    HasDerivAt (fun pk => C1n 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 0 pk) (-(1 / 6)) x ∧
    HasDerivAt (fun A => C2n A 0 (1 / 3) 0 P0 (2 / 3) 0 1 0) (-(1 / 3)) x ∧
    HasDerivAt (fun B => C2n 0 B (1 / 3) 0 P0 (2 / 3) 0 1 0) P0 x ∧
    HasDerivAt (fun k => C2n 0 0 (1 / 3) k P0 (2 / 3) 0 1 0) 1 x ∧
    HasDerivAt (fun PB => C2n 0 0 (1 / 3) 0 P0 (2 / 3) PB 1 0) (-(2 / 3)) x ∧
    HasDerivAt (fun pq => C2n 0 0 (1 / 3) 0 P0 (2 / 3) 0 1 pq) (-(1 / 6)) x := by
  refine ⟨affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x,
    affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x,
    affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x,
    affin _ _ (fun y => ?_) x, affin _ _ (fun y => ?_) x⟩ <;> simp only [C1n, C2n] <;> ring

theorem K_C : klammer (C1x P0) C1p (C2x P0) C2p = -(1 / 18) := by
  simp [klammer, Fin.sum_univ_succ, C1x, C1p, C2x, C2p]
  norm_num

theorem C1_H (Ha0 : ℝ) : klammer (C1x P0) C1p (Hx P0 m lam Ha0) (Hp P0) = 0 := by
  simp [klammer, Fin.sum_univ_succ, C1x, C1p, Hx, Hp]
  ring

theorem C2_H (Ha0 : ℝ) : klammer (C2x P0) C2p (Hx P0 m lam Ha0) (Hp P0) = 1 / 27 + lam / 7776 := by
  simp [klammer, Fin.sum_univ_succ, C2x, C2p, Hx, Hp]
  ring

/-- Dirac-Klammern und Bewegung bei N = 1: {A,B}_D = -4, {A,P_1}_D = 3, a_0-Punkt = -P_0,
B-Punkt = 0, A-Punkt = -14/9 - lambda/1296. -/
theorem dirac_start (Ha0 : ℝ) :
    let KC := klammer (C1x P0) C1p (C2x P0) C2p
    let C1H := klammer (C1x P0) C1p (Hx P0 m lam Ha0) (Hp P0)
    let C2H := klammer (C2x P0) C2p (Hx P0 m lam Ha0) (Hp P0)
    0 + (C1p 1 * (-C2p 2) - C2p 1 * (-C1p 2)) / KC = -4 ∧
    1 + (C1p 1 * C2x P0 1 - C2p 1 * C1x P0 1) / KC = 3 ∧
    Hp P0 0 + (C1p 0 * C2H - C2p 0 * C1H) / KC = -P0 ∧
    Hp P0 2 + (C1p 2 * C2H - C2p 2 * C1H) / KC = 0 ∧
    Hp P0 1 + (C1p 1 * C2H - C2p 1 * C1H) / KC = -(14 / 9) - lam / 1296 := by
  intro KC C1H C2H
  simp only [KC, C1H, C2H, K_C, C1_H, C2_H]
  simp [C1p, C2p, C1x, C2x, Hp]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-! Kanonische Karte aus dem Fluss von C_2 -/

/-- Fluss der Konfigurationswirkung B d_a0 - (A/2) d_A - (2/3) d_B + k d_c - (q/2) d_q. -/
theorem fluss (a0 A B c q k t : ℝ) :
    HasDerivAt (fun t => a0 + B * t - t ^ 2 / 3) (B - 2 / 3 * t) t ∧
    HasDerivAt (fun t => A * Real.exp (-(t / 2))) (-(A * Real.exp (-(t / 2)) / 2)) t ∧
    HasDerivAt (fun t => c + k * t) k t ∧
    HasDerivAt (fun t => q * Real.exp (-(t / 2))) (-(q * Real.exp (-(t / 2)) / 2)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).const_mul B).const_add a0).sub ((hasDerivAt_pow 2 t).div_const 3)
    convert h using 1
    push_cast
    ring
  · have h := ((hasDerivAt_id' t).div_const 2).neg.exp.const_mul A
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' t).const_mul k).const_add c
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' t).div_const 2).neg.exp.const_mul q
    convert h using 1
    ring

/-- Entlang des Flusses (B(t) = B - 2t/3) bleiben die neuen Koordinaten Q konstant. -/
theorem fluss_invariant (a0 A B c q k t : ℝ) :
    (a0 + B * t - t ^ 2 / 3) + 3 / 4 * (B - 2 / 3 * t) ^ 2 = a0 + 3 / 4 * B ^ 2 ∧
    A * Real.exp (-(t / 2)) * Real.exp (-(3 / 4) * (B - 2 / 3 * t)) = A * Real.exp (-(3 / 4) * B) ∧
    (c + k * t) + 3 / 2 * (B - 2 / 3 * t) * k = c + 3 / 2 * B * k ∧
    q * Real.exp (-(t / 2)) * Real.exp (-(3 / 4) * (B - 2 / 3 * t)) = q * Real.exp (-(3 / 4) * B) := by
  have e : Real.exp (-(t / 2)) * Real.exp (-(3 / 4) * (B - 2 / 3 * t)) = Real.exp (-(3 / 4) * B) := by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨by ring, ?_, by ring, ?_⟩
  · rw [mul_assoc, e]
  · rw [mul_assoc, e]

/-- dB-Koeffizient der Einsform: die partiellen Ableitungen der neuen Koordinaten nach B,
gewichtet mit den neuen Impulsen, plus p_b ergeben P_B. -/
theorem einsform_dB (a0 A B c q k pa pA pc pq pk pb : ℝ) :
    HasDerivAt (fun B => a0 + 3 / 4 * B ^ 2) (3 / 2 * B) B ∧
    HasDerivAt (fun B => A * Real.exp (-(3 / 4) * B)) (-(3 / 4) * (A * Real.exp (-(3 / 4) * B))) B ∧
    HasDerivAt (fun B => c + 3 / 2 * B * k) (3 / 2 * k) B ∧
    HasDerivAt (fun B => q * Real.exp (-(3 / 4) * B)) (-(3 / 4) * (q * Real.exp (-(3 / 4) * B))) B ∧
    pa * (3 / 2 * B) + pA * (-(3 / 4) * (A * Real.exp (-(3 / 4) * B))) + pc * (3 / 2 * k)
      + pq * (-(3 / 4) * (q * Real.exp (-(3 / 4) * B))) + pk * 0 + pb
      = pb + 3 / 2 * B * pa - 3 / 4 * ((A * Real.exp (-(3 / 4) * B)) * pA
        + (q * Real.exp (-(3 / 4) * B)) * pq) + 3 / 2 * k * pc := by
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · have h := ((hasDerivAt_pow 2 B).const_mul (3 / 4)).const_add a0
    convert h using 1
    push_cast
    ring
  · have h := ((hasDerivAt_id' B).const_mul (-(3 / 4))).exp.const_mul A
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' B).mul_const k |>.const_mul (3 / 2)).const_add c
    convert h using 1
    · funext B
      ring
    · ring
  · have h := ((hasDerivAt_id' B).const_mul (-(3 / 4))).exp.const_mul q
    convert h using 1
    ring

/-- In den neuen Variablen wird C_2 = -2 p_b/3. -/
theorem C2_neu (b Ab qb kb pa pA pc pq pk pb : ℝ) :
    C2n (Real.exp (3 * b / 4) * Ab) b (Real.exp (3 * b / 4) * qb) kb pa
      (Real.exp (-(3 * b / 4)) * pA)
      (pb + 3 / 2 * b * pa - 3 / 4 * (Ab * pA + qb * pq) + 3 / 2 * kb * pc) pc
      (Real.exp (-(3 * b / 4)) * pq) = -(2 * pb / 3) := by
  have e : Real.exp (3 * b / 4) * Real.exp (-(3 * b / 4)) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold C2n
  linear_combination (-(Ab * pA) / 2 - qb * pq / 2) * e

/-- Kontrollfamilie (A-bar = 0, q-bar = 1/3, pi_A = 2/3, pi_c = 1, pi_q = 0, pi_k = 1/3 + d,
k-bar = 0, p_b = 0): C_1 = 0 genau dann, wenn d = 4(1/3+b)e^(-3b/2) - 4/3 - 3b/2. -/
def C1fam (b d : ℝ) : ℝ :=
  C1n 0 b (Real.exp (3 * b / 4) * (1 / 3)) 0 P0 (Real.exp (-(3 * b / 4)) * (2 / 3)) 0 1 0
    (1 / 3 + d + 3 / 2 * b * 1)

theorem C1fam_null_iff (b d : ℝ) :
    C1fam P0 b d = 0 ↔ d = 4 * (1 / 3 + b) * Real.exp (-(3 * b / 2)) - 4 / 3 - 3 * b / 2 := by
  have e1 : Real.exp (-(3 * b / 2)) = Real.exp (-(3 * b / 4)) * Real.exp (-(3 * b / 4)) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp (3 * b / 4) * Real.exp (-(3 * b / 4)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hp : 0 < Real.exp (3 * b / 4) := Real.exp_pos _
  unfold C1fam C1n
  rw [e1]
  constructor
  · intro h
    have h2 : Real.exp (-(3 * b / 4)) * (Real.exp (3 * b / 4) * (1 / 6)
        * (4 * (1 / 3 + b) * Real.exp (-(3 * b / 4)) * Real.exp (-(3 * b / 4)) - 4 / 3 - 3 * b / 2
          - d)) = 0 := by
      linear_combination (Real.exp (-(3 * b / 4))) * h
        + (-(2 / 3) * (1 / 3 + b) * Real.exp (-(3 * b / 4)) * Real.exp (-(3 * b / 4))
          + (1 / 6) * (4 / 3 + 3 * b / 2 + d)) * e2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (Real.exp_pos _).ne'
    rcases mul_eq_zero.mp h3 with h4 | h4
    · nlinarith
    · linarith
  · intro h
    rw [h]
    linear_combination (-(1 / 6) * 4 * (1 / 3 + b) * Real.exp (-(3 * b / 4))) * e2

/-- dC_1/db = 1/12 am Ausgangspunkt (b = d = 0), also -3K_C/2. -/
theorem C1fam_ableitung : HasDerivAt (fun b => C1fam P0 b 0) (1 / 12) 0 := by
  unfold C1fam C1n
  have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul (3 / 4)).exp
  have h2 := ((hasDerivAt_id' (0:ℝ)).const_mul (-(3 / 4))).exp
  have h := ((((hasDerivAt_id' (0:ℝ)).const_add (1 / 3)).mul (h2.mul_const (2 / 3))).sub
    ((h1.mul_const (1 / 3)).mul (((hasDerivAt_id' (0:ℝ)).const_mul (3 / 2)).const_add
      (1 + (1 / 3 + 0))) |>.div_const 2))
  convert h using 1
  · funext b
    ring_nf
  · simp
    norm_num

/-- Exakte Ableitung von d(b) bei 0: 1/2. -/
theorem d_ableitung :
    HasDerivAt (fun b => 4 * (1 / 3 + b) * Real.exp (-(3 * b / 2)) - 4 / 3 - 3 * b / 2) (1 / 2) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).const_add (1 / 3)).const_mul 4).mul
    (((hasDerivAt_id' (0:ℝ)).const_mul 3).div_const 2).neg.exp).sub_const (4 / 3) |>.sub
      (((hasDerivAt_id' (0:ℝ)).const_mul 3).div_const 2)
  convert h using 1
  · funext b
    ring_nf
  · simp
    norm_num

/-- Reiheninversion: d(b(d)) = d + O(d^4) fuer d(b) = b/2 - 9b^2/2 + 15b^3/4 und
b(d) = 2d + 36d^2 + 1236d^3. -/
theorem reiheninversion (d : ℝ) :
    let b := 2 * d + 36 * d ^ 2 + 1236 * d ^ 3
    b / 2 - 9 * b ^ 2 / 2 + 15 / 4 * b ^ 3 - d
      = d ^ 4 * (7080870960 * d ^ 5 + 618716880 * d ^ 4 + 52394040 * d ^ 3 - 4697352 * d ^ 2
        - 315684 * d - 26460) := by
  intro b
  simp only [b]
  ring

/-- Zusammensetzung: H(b(d)) = 7d/9 - 121d^2/72 - 4667d^3/72 + O(d^4) fuer
H(b) = 7b/18 - 1129b^2/288 + 1369b^3/576. -/
theorem zusammensetzung (d : ℝ) :
    let b := 2 * d + 36 * d ^ 2 + 1236 * d ^ 3
    7 * b / 18 - 1129 * b ^ 2 / 288 + 1369 * b ^ 3 / 576
      - (7 * d / 9 - 121 * d ^ 2 / 72 - 4667 * d ^ 3 / 72)
      = d ^ 4 * (4487829789 * d ^ 5 + 392140467 * d ^ 4 + 66414297 / 2 * d ^ 3
        - 9217657 / 2 * d ^ 2 - 1180511 / 4 * d - 281219 / 12) := by
  intro b
  simp only [b]
  ring

end ZweiModenDynamik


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
