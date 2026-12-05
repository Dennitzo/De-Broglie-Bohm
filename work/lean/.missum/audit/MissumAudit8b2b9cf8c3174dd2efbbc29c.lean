import Lean
import Mathlib
/-
Beweis: Homogener Zweig des korrigierten K=1-Modells: Kettenidentität und Transversale
Kapitel: 19
Baut auf: Funktional/Modenturm/Reduktion/KanonischeTransformation; Funktional/Modenturm/Trimmung/GalerkinProjektionen
Aussage: Für die über eine Periode gemittelte Hamilton-Dichte des Paritätssektors in den transformierten Variablen, mit alpha = n - 3A^2/4 + A sin, P = K_0 + 2(Pi + 3(K_0 A + k_0 q)/2) sin, p = k_0 + 2(k_p + 3A k_0/2) sin, phi = n_c - 3Aq/2 + q sin und H = <beta e^(-3 alpha)(-P^2+p^2)/2 - e^alpha (alpha')^2/(6 beta) + e^alpha (phi')^2/(2 beta) + m^2 e^(3 alpha) phi^2/(2 beta)>, ist H nach A zweimal differenzierbar mit Ableitung unter dem Mittel, D = -(1/3) dH/dA verschwindet bei A = 0 für alle Werte der übrigen Variablen und für freies Pi, die Transversale ist dD/dA(0) = (540 Pi^2 beta^2 + 1620 Pi beta^2 k_0 q + 1215 beta^2 k_0^2 q^2 - 540 beta^2 k_p^2 + 81 m^2 q^2 e^(6n) + 15 q^2 e^(4n) + 8 e^(4n)) e^(-3n)/(144 beta), bei Pi = 0 also die gedruckte Formel, bei nichtverschwindender Transversale ist A = 0 lokal die einzige Nullstelle von D, am Referenzpunkt gilt H = 0, d^2H/dA^2 = -1/6, dD/dA = 1/18, W = -1/54, {Pi, D} = -1/18, bei A = 0 und Pi = 0 ist H die homogene Funktion H_hom mit den Impulsableitungen -1 und +1 am Referenzpunkt, und auf der Constraintfläche P_1 = 3(P_0 A + p_0 q)/2 ist das Residual der Impulsconstraint exakt -(3A^2 P_0/2 + 3A p_0 q/2 + p_q q) sin 2theta, in reduzierten Variablen mit der Amplitude -3K_0 A^2/2 - 3A k_0 n_q - k_p n_q, bei A = 0 also -k_p n_q.
-/



/-!
Abschnitt 19.12: Hauptsatz des homogenen Zweigs.

Die Mittelung ist mittel f = (1/(2 pi)) Integral von 0 bis 2 pi. Die Vertauschung von
Ableitung nach A und Mittelung wird mit dominierter Konvergenz begruendet: der Integrand
und seine A-Ableitungen sind auf jedem Kompaktum in (A, theta) stetig und damit beschraenkt.
Bei A = 0 werden alle Exponentialfaktoren konstant in theta, und der Integrand ist ein
Polynom in sin theta (cos^2 = 1 - sin^2); seine Mittel folgen aus der Reduktionsformel der
Sinuspotenzen. Die Besselform der Abschnittsrechnung wird dabei nicht benutzt.
-/

noncomputable section

open Real Filter Topology

namespace HomogenerZweig

/-! Hilfssaetze: Ableitung unter dem Mittel und Mittel von Sinuspolynomen -/

/-- Ableitung eines Periodenintegrals nach einem Parameter bei stetiger Parameterableitung. -/
theorem ableitung_integral (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x) (x0 : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..2 * π, F x t) (∫ t in (0:ℝ)..2 * π, F' x0 t) x0 := by
  have hK : IsCompact (Metric.closedBall x0 1 ×ˢ Set.Icc (0:ℝ) (2 * π)) :=
    (isCompact_closedBall x0 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have hcont : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  have hcont' : ∀ x, Continuous (F' x) := fun x => hF'.comp (Continuous.prodMk_right x)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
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

/-- Mittel ueber eine Periode. -/
def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

theorem mittel_ableitung (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x) (x0 : ℝ) :
    HasDerivAt (fun x => mittel (F x)) (mittel (F' x0)) x0 := by
  unfold mittel
  exact (ableitung_integral F F' hF hF' hd x0).div_const _

theorem int_sin_pow_rek (k : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin x ^ (k + 2) = (k + 1) / (k + 2) * ∫ x in (0:ℝ)..2 * π, sin x ^ k := by
  rw [integral_sin_pow]
  simp

theorem int_s0 : ∫ x in (0:ℝ)..2 * π, sin x ^ 0 = 2 * π := by simp
theorem int_s1 : ∫ x in (0:ℝ)..2 * π, sin x ^ 1 = 0 := by simp
theorem int_s2 : ∫ x in (0:ℝ)..2 * π, sin x ^ 2 = π := by
  rw [int_sin_pow_rek 0, int_s0]; push_cast; ring
theorem int_s3 : ∫ x in (0:ℝ)..2 * π, sin x ^ 3 = 0 := by
  rw [int_sin_pow_rek 1, int_s1]; ring
theorem int_s4 : ∫ x in (0:ℝ)..2 * π, sin x ^ 4 = 3 * π / 4 := by
  rw [int_sin_pow_rek 2, int_s2]; push_cast; ring

theorem mittel_summe (a : ℕ → ℝ) :
    mittel (fun θ => ∑ k ∈ Finset.range 5, a k * sin θ ^ k) = a 0 + a 2 / 2 + 3 * a 4 / 8 := by
  unfold mittel
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (by fun_prop : Continuous (fun θ => a k * sin θ ^ k)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    int_s0, int_s1, int_s2, int_s3, int_s4]
  field_simp
  ring

/-- Mittel eines Sinuspolynoms vom Grad hoechstens vier. -/
theorem mittel_poly4 (a0 a1 a2 a3 a4 : ℝ) :
    mittel (fun θ => a0 + a1 * sin θ + a2 * sin θ ^ 2 + a3 * sin θ ^ 3 + a4 * sin θ ^ 4)
      = a0 + a2 / 2 + 3 * a4 / 8 := by
  have h := mittel_summe (fun k => if k = 0 then a0 else if k = 1 then a1 else if k = 2 then a2
    else if k = 3 then a3 else a4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 2

/-- Ableitung eines Exponentialterms e^(k a(A)) X(A). -/
theorem exp_term (k : ℝ) (a X : ℝ → ℝ) (a1 x1 A : ℝ) (ha : HasDerivAt a a1 A)
    (hX : HasDerivAt X x1 A) :
    HasDerivAt (fun A => exp (k * a A) * X A) (exp (k * a A) * (k * a1 * X A + x1)) A := by
  have h := ((ha.const_mul k).exp).mul hX
  convert h using 1
  ring

theorem lin_deriv (u v A : ℝ) : HasDerivAt (fun A => u + v * A) v A := by
  simpa using ((hasDerivAt_id A).const_mul v).const_add u

/-! Felder des Paritaetssektors in den transformierten Variablen -/

variable (β n K0 Pv k0 kp nc q m : ℝ)

def al (A θ : ℝ) : ℝ := n - 3 / 4 * A ^ 2 + A * sin θ
def alA (A θ : ℝ) : ℝ := -(3 / 2) * A + sin θ
def PP (A θ : ℝ) : ℝ := K0 + 2 * (Pv + 3 / 2 * (K0 * A + k0 * q)) * sin θ
def pp (A θ : ℝ) : ℝ := k0 + 2 * (kp + 3 / 2 * A * k0) * sin θ
def ph (A θ : ℝ) : ℝ := nc - 3 / 2 * A * q + q * sin θ

/-- Die raeumlichen Ableitungen der Felder: alpha' = A cos, phi' = q cos. -/
theorem al_strich (A θ : ℝ) : HasDerivAt (fun θ => al n A θ) (A * cos θ) θ := by
  unfold al
  simpa using ((hasDerivAt_sin θ).const_mul A).const_add (n - 3 / 4 * A ^ 2)

theorem ph_strich (A θ : ℝ) : HasDerivAt (fun θ => ph nc q A θ) (q * cos θ) θ := by
  unfold ph
  simpa using ((hasDerivAt_sin θ).const_mul q).const_add (nc - 3 / 2 * A * q)

/-- Die drei Bloecke der Dichte und ihre A-Ableitungen. -/
def X1 (A θ : ℝ) : ℝ := β / 2 * (-(PP K0 Pv k0 q A θ) ^ 2 + (pp k0 kp A θ) ^ 2)
def X1d (A θ : ℝ) : ℝ :=
  β / 2 * (-(2 * PP K0 Pv k0 q A θ * (3 * K0 * sin θ)) + 2 * pp k0 kp A θ * (3 * k0 * sin θ))
def X1dd (θ : ℝ) : ℝ := β / 2 * (-(2 * (3 * K0 * sin θ) ^ 2) + 2 * (3 * k0 * sin θ) ^ 2)
def X2 (A θ : ℝ) : ℝ := -(A * cos θ) ^ 2 / (6 * β) + (q * cos θ) ^ 2 / (2 * β)
def X2d (A θ : ℝ) : ℝ := -(2 * A * cos θ ^ 2) / (6 * β)
def X2dd (θ : ℝ) : ℝ := -(2 * cos θ ^ 2) / (6 * β)
def X3 (A θ : ℝ) : ℝ := m ^ 2 / (2 * β) * (ph nc q A θ) ^ 2
def X3d (A θ : ℝ) : ℝ := m ^ 2 / (2 * β) * (2 * ph nc q A θ * (-(3 / 2) * q))
def X3dd : ℝ := m ^ 2 / (2 * β) * (2 * (-(3 / 2) * q) ^ 2)

/-- Gemittelte Hamilton-Dichte (Integrand). -/
def dichte (A θ : ℝ) : ℝ :=
  exp (-3 * al n A θ) * X1 β K0 Pv k0 kp q A θ + exp (1 * al n A θ) * X2 β q A θ
    + exp (3 * al n A θ) * X3 β nc q m A θ

def dichteA (A θ : ℝ) : ℝ :=
  exp (-3 * al n A θ) * (-3 * alA A θ * X1 β K0 Pv k0 kp q A θ + X1d β K0 Pv k0 kp q A θ)
    + exp (1 * al n A θ) * (1 * alA A θ * X2 β q A θ + X2d β A θ)
    + exp (3 * al n A θ) * (3 * alA A θ * X3 β nc q m A θ + X3d β nc q m A θ)

def dichteAA (A θ : ℝ) : ℝ :=
  exp (-3 * al n A θ) * (-3 * alA A θ * (-3 * alA A θ * X1 β K0 Pv k0 kp q A θ
      + X1d β K0 Pv k0 kp q A θ) + (-3 * (-(3 / 2)) * X1 β K0 Pv k0 kp q A θ
      + -3 * alA A θ * X1d β K0 Pv k0 kp q A θ + X1dd β K0 k0 θ))
  + exp (1 * al n A θ) * (1 * alA A θ * (1 * alA A θ * X2 β q A θ + X2d β A θ)
      + (1 * (-(3 / 2)) * X2 β q A θ + 1 * alA A θ * X2d β A θ + X2dd β θ))
  + exp (3 * al n A θ) * (3 * alA A θ * (3 * alA A θ * X3 β nc q m A θ + X3d β nc q m A θ)
      + (3 * (-(3 / 2)) * X3 β nc q m A θ + 3 * alA A θ * X3d β nc q m A θ + X3dd β q m))

/-! Punktweise Ableitungen nach A -/

theorem al_d (A θ : ℝ) : HasDerivAt (fun A => al n A θ) (alA A θ) A := by
  unfold al alA
  have h := (((hasDerivAt_id A).pow 2).const_mul (3 / 4)).neg.add ((hasDerivAt_id A).mul_const
    (sin θ))
  have h2 := h.const_add n
  convert h2 using 1
  · funext A
    simp
    ring
  · simp
    ring

theorem alA_d (A θ : ℝ) : HasDerivAt (fun A => alA A θ) (-(3 / 2)) A := by
  unfold alA
  have h := lin_deriv (sin θ) (-(3 / 2)) A
  convert h using 1
  funext A
  ring

theorem PP_d (A θ : ℝ) : HasDerivAt (fun A => PP K0 Pv k0 q A θ) (3 * K0 * sin θ) A := by
  have h := lin_deriv (K0 + 2 * (Pv + 3 / 2 * (k0 * q)) * sin θ) (3 * K0 * sin θ) A
  convert h using 1
  funext A
  unfold PP
  ring

theorem pp_d (A θ : ℝ) : HasDerivAt (fun A => pp k0 kp A θ) (3 * k0 * sin θ) A := by
  have h := lin_deriv (k0 + 2 * kp * sin θ) (3 * k0 * sin θ) A
  convert h using 1
  funext A
  unfold pp
  ring

theorem ph_d (A θ : ℝ) : HasDerivAt (fun A => ph nc q A θ) (-(3 / 2) * q) A := by
  have h := lin_deriv (nc + q * sin θ) (-(3 / 2) * q) A
  convert h using 1
  funext A
  unfold ph
  ring

theorem X1_d (A θ : ℝ) :
    HasDerivAt (fun A => X1 β K0 Pv k0 kp q A θ) (X1d β K0 Pv k0 kp q A θ) A := by
  have h := (((PP_d K0 Pv k0 q A θ).mul (PP_d K0 Pv k0 q A θ)).neg.add
    ((pp_d k0 kp A θ).mul (pp_d k0 kp A θ))).const_mul (β / 2)
  unfold X1 X1d
  convert h using 1
  · funext A
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
    ring
  · ring

theorem X1d_d (A θ : ℝ) :
    HasDerivAt (fun A => X1d β K0 Pv k0 kp q A θ) (X1dd β K0 k0 θ) A := by
  have h := ((((PP_d K0 Pv k0 q A θ).mul_const (3 * K0 * sin θ)).const_mul 2).neg.add
    (((pp_d k0 kp A θ).mul_const (3 * k0 * sin θ)).const_mul 2)).const_mul (β / 2)
  unfold X1d X1dd
  convert h using 1
  · funext A
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  · ring

theorem X2_d (A θ : ℝ) : HasDerivAt (fun A => X2 β q A θ) (X2d β A θ) A := by
  have h := ((((hasDerivAt_id A).mul (hasDerivAt_id A)).mul_const (cos θ ^ 2)).neg.div_const
    (6 * β)).add_const ((q * cos θ) ^ 2 / (2 * β))
  unfold X2 X2d
  convert h using 1
  · funext A
    simp
    ring
  · simp
    ring

theorem X2d_d (A θ : ℝ) : HasDerivAt (fun A => X2d β A θ) (X2dd β θ) A := by
  have h := ((((hasDerivAt_id A).const_mul 2).mul_const (cos θ ^ 2)).neg.div_const (6 * β))
  unfold X2d X2dd
  convert h using 1
  ring

theorem X3_d (A θ : ℝ) : HasDerivAt (fun A => X3 β nc q m A θ) (X3d β nc q m A θ) A := by
  have h := ((ph_d nc q A θ).mul (ph_d nc q A θ)).const_mul (m ^ 2 / (2 * β))
  unfold X3 X3d
  convert h using 1
  · funext A
    simp only [Pi.mul_apply]
    ring
  · ring

theorem X3d_d (A θ : ℝ) : HasDerivAt (fun A => X3d β nc q m A θ) (X3dd β q m) A := by
  have h := (((ph_d nc q A θ).const_mul 2).mul_const (-(3 / 2) * q)).const_mul (m ^ 2 / (2 * β))
  unfold X3d X3dd
  convert h using 1
  ring

theorem dichte_d (A θ : ℝ) :
    HasDerivAt (fun A => dichte β n K0 Pv k0 kp nc q m A θ)
      (dichteA β n K0 Pv k0 kp nc q m A θ) A := by
  have h1 := exp_term (-3) (fun A => al n A θ) (fun A => X1 β K0 Pv k0 kp q A θ) _ _ A
    (al_d n A θ) (X1_d β K0 Pv k0 kp q A θ)
  have h2 := exp_term 1 (fun A => al n A θ) (fun A => X2 β q A θ) _ _ A
    (al_d n A θ) (X2_d β q A θ)
  have h3 := exp_term 3 (fun A => al n A θ) (fun A => X3 β nc q m A θ) _ _ A
    (al_d n A θ) (X3_d β nc q m A θ)
  exact (h1.add h2).add h3

theorem dichteA_d (A θ : ℝ) :
    HasDerivAt (fun A => dichteA β n K0 Pv k0 kp nc q m A θ)
      (dichteAA β n K0 Pv k0 kp nc q m A θ) A := by
  have y1 := (((alA_d A θ).const_mul (-3)).mul (X1_d β K0 Pv k0 kp q A θ)).add
    (X1d_d β K0 Pv k0 kp q A θ)
  have y2 := (((alA_d A θ).const_mul 1).mul (X2_d β q A θ)).add (X2d_d β A θ)
  have y3 := (((alA_d A θ).const_mul 3).mul (X3_d β nc q m A θ)).add (X3d_d β nc q m A θ)
  have h1 := exp_term (-3) (fun A => al n A θ)
    (fun A => -3 * alA A θ * X1 β K0 Pv k0 kp q A θ + X1d β K0 Pv k0 kp q A θ) _ _ A
    (al_d n A θ) y1
  have h2 := exp_term 1 (fun A => al n A θ)
    (fun A => 1 * alA A θ * X2 β q A θ + X2d β A θ) _ _ A (al_d n A θ) y2
  have h3 := exp_term 3 (fun A => al n A θ)
    (fun A => 3 * alA A θ * X3 β nc q m A θ + X3d β nc q m A θ) _ _ A (al_d n A θ) y3
  have h := (h1.add h2).add h3
  unfold dichteA dichteAA
  convert h using 1

theorem dichte_stetig :
    Continuous (fun p : ℝ × ℝ => dichte β n K0 Pv k0 kp nc q m p.1 p.2) := by
  unfold dichte X1 X2 X3 al PP pp ph
  fun_prop

theorem dichteA_stetig :
    Continuous (fun p : ℝ × ℝ => dichteA β n K0 Pv k0 kp nc q m p.1 p.2) := by
  unfold dichteA X1 X2 X3 X1d X2d X3d al alA PP pp ph
  fun_prop

theorem dichteAA_stetig :
    Continuous (fun p : ℝ × ℝ => dichteAA β n K0 Pv k0 kp nc q m p.1 p.2) := by
  unfold dichteAA X1 X2 X3 X1d X2d X3d X1dd X2dd X3dd al alA PP pp ph
  fun_prop

/-! Gemittelter Hamiltonian, Kettenelement D und Ableitungen -/

/-- H(A) = < Dichte > bei festgehaltenen transformierten Variablen. -/
def Hq (A : ℝ) : ℝ := mittel (dichte β n K0 Pv k0 kp nc q m A)

/-- D = {C_c, H} = -(1/3) dH/dA (Kettenform aus der kanonischen Transformation). -/
def D (A : ℝ) : ℝ := -(1 / 3) * mittel (dichteA β n K0 Pv k0 kp nc q m A)

theorem Hq_ableitung (A : ℝ) :
    HasDerivAt (Hq β n K0 Pv k0 kp nc q m) (mittel (dichteA β n K0 Pv k0 kp nc q m A)) A :=
  mittel_ableitung _ _ (dichte_stetig β n K0 Pv k0 kp nc q m)
    (dichteA_stetig β n K0 Pv k0 kp nc q m) (dichte_d β n K0 Pv k0 kp nc q m) A

theorem D_ableitung (A : ℝ) :
    HasDerivAt (D β n K0 Pv k0 kp nc q m)
      (-(1 / 3) * mittel (dichteAA β n K0 Pv k0 kp nc q m A)) A :=
  (mittel_ableitung _ _ (dichteA_stetig β n K0 Pv k0 kp nc q m)
    (dichteAA_stetig β n K0 Pv k0 kp nc q m) (dichteA_d β n K0 Pv k0 kp nc q m) A).const_mul _

theorem al_null (θ : ℝ) : al n 0 θ = n := by
  unfold al
  ring

theorem alA_null (θ : ℝ) : alA 0 θ = sin θ := by
  unfold alA
  ring

/-- Mittel der Dichte bei A = 0. -/
theorem mittel_dichte_null :
    mittel (dichte β n K0 Pv k0 kp nc q m 0)
      = exp n * β⁻¹ * q ^ 2 / 4 + exp (3 * n) * β⁻¹ * m ^ 2 * nc ^ 2 / 2
        + exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 4 - exp (-3 * n) * K0 ^ 2 * β / 2
        - exp (-3 * n) * Pv ^ 2 * β - 3 * exp (-3 * n) * Pv * β * k0 * q
        - 9 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 4 + exp (-3 * n) * β * k0 ^ 2 / 2
        + exp (-3 * n) * β * kp ^ 2 := by
  have h : dichte β n K0 Pv k0 kp nc q m 0 = fun θ =>
      (exp n * β⁻¹ * q ^ 2 / 2 + exp (3 * n) * β⁻¹ * m ^ 2 * nc ^ 2 / 2
        - exp (-3 * n) * K0 ^ 2 * β / 2 + exp (-3 * n) * β * k0 ^ 2 / 2)
      + (exp (3 * n) * β⁻¹ * m ^ 2 * nc * q - 2 * exp (-3 * n) * K0 * Pv * β
        - 3 * exp (-3 * n) * K0 * β * k0 * q + 2 * exp (-3 * n) * β * k0 * kp) * sin θ
      + (-exp n * β⁻¹ * q ^ 2 / 2 + exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 2
        - 2 * exp (-3 * n) * Pv ^ 2 * β - 6 * exp (-3 * n) * Pv * β * k0 * q
        - 9 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 2 + 2 * exp (-3 * n) * β * kp ^ 2) * sin θ ^ 2
      + 0 * sin θ ^ 3 + 0 * sin θ ^ 4 := by
    funext θ
    simp only [dichte, al_null, X1, X2, X3, PP, pp, ph, mul_pow, cos_sq', one_mul]
    ring
  rw [h, mittel_poly4]
  ring

/-- Hauptsatz: D verschwindet bei A = 0 fuer alle Werte der uebrigen Variablen, auch bei
freiem Pi. -/
theorem hauptsatz : D β n K0 Pv k0 kp nc q m 0 = 0 := by
  have h : dichteA β n K0 Pv k0 kp nc q m 0 = fun θ =>
      (-3 * exp (3 * n) * β⁻¹ * m ^ 2 * nc * q / 2)
      + (exp n * β⁻¹ * q ^ 2 / 2 + 3 * exp (3 * n) * β⁻¹ * m ^ 2 * nc ^ 2 / 2
        - 3 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 2 - 3 * exp (-3 * n) * K0 ^ 2 * β / 2
        + 3 * exp (-3 * n) * β * k0 ^ 2 / 2) * sin θ
      + (3 * exp (3 * n) * β⁻¹ * m ^ 2 * nc * q) * sin θ ^ 2
      + (-exp n * β⁻¹ * q ^ 2 / 2 + 3 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 2
        + 6 * exp (-3 * n) * Pv ^ 2 * β + 18 * exp (-3 * n) * Pv * β * k0 * q
        + 27 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 2 - 6 * exp (-3 * n) * β * kp ^ 2) * sin θ ^ 3
      + 0 * sin θ ^ 4 := by
    funext θ
    simp only [dichteA, al_null, alA_null, X1, X2, X3, X1d, X2d, X3d, PP, pp, ph, mul_pow,
      cos_sq', one_mul]
    ring
  unfold D
  rw [h, mittel_poly4]
  ring

/-- Mittel der zweiten A-Ableitung der Dichte bei A = 0. -/
theorem mittel_dichteAA_null :
    mittel (dichteAA β n K0 Pv k0 kp nc q m 0)
      = -5 * exp n * β⁻¹ * q ^ 2 / 16 - exp n * β⁻¹ / 6
        - 27 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 16 - 45 * exp (-3 * n) * Pv ^ 2 * β / 4
        - 135 * exp (-3 * n) * Pv * β * k0 * q / 4 - 405 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 16
        + 45 * exp (-3 * n) * β * kp ^ 2 / 4 := by
  have h : dichteAA β n K0 Pv k0 kp nc q m 0 = fun θ =>
      (-3 * exp n * β⁻¹ * q ^ 2 / 4 - exp n * β⁻¹ / 3 - 9 * exp (3 * n) * β⁻¹ * m ^ 2 * nc ^ 2 / 4
        + 9 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 4 - 9 * exp (-3 * n) * K0 ^ 2 * β / 4
        + 9 * exp (-3 * n) * β * k0 ^ 2 / 4)
      + (-27 * exp (3 * n) * β⁻¹ * m ^ 2 * nc * q / 2 - 9 * exp (-3 * n) * K0 * Pv * β
        - 27 * exp (-3 * n) * K0 * β * k0 * q / 2 + 9 * exp (-3 * n) * β * k0 * kp) * sin θ
      + (5 * exp n * β⁻¹ * q ^ 2 / 4 + exp n * β⁻¹ / 3 + 9 * exp (3 * n) * β⁻¹ * m ^ 2 * nc ^ 2 / 2
        - 45 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 4 + 9 * exp (-3 * n) * K0 ^ 2 * β / 2
        - 9 * exp (-3 * n) * Pv ^ 2 * β - 27 * exp (-3 * n) * Pv * β * k0 * q
        - 81 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 4 - 9 * exp (-3 * n) * β * k0 ^ 2 / 2
        + 9 * exp (-3 * n) * β * kp ^ 2) * sin θ ^ 2
      + (9 * exp (3 * n) * β⁻¹ * m ^ 2 * nc * q + 18 * exp (-3 * n) * K0 * Pv * β
        + 27 * exp (-3 * n) * K0 * β * k0 * q - 18 * exp (-3 * n) * β * k0 * kp) * sin θ ^ 3
      + (-exp n * β⁻¹ * q ^ 2 / 2 + 9 * exp (3 * n) * β⁻¹ * m ^ 2 * q ^ 2 / 2
        - 18 * exp (-3 * n) * Pv ^ 2 * β - 54 * exp (-3 * n) * Pv * β * k0 * q
        - 81 * exp (-3 * n) * β * k0 ^ 2 * q ^ 2 / 2 + 18 * exp (-3 * n) * β * kp ^ 2) * sin θ ^ 4 := by
    funext θ
    simp only [dichteAA, al_null, alA_null, X1, X2, X3, X1d, X2d, X3d, X1dd, X2dd, X3dd, PP, pp,
      ph, mul_pow, cos_sq', one_mul]
    ring
  rw [h, mittel_poly4]
  ring

/-- Transversale bei freiem Pi: dD/dA(0) mit dem Zusatzglied 15 beta Pi (Pi + 3 k_0 q) e^(-3n)/4. -/
theorem transversale (hβ : β ≠ 0) :
    HasDerivAt (D β n K0 Pv k0 kp nc q m)
      (((540 * Pv ^ 2 * β ^ 2 + 1620 * Pv * β ^ 2 * k0 * q + 1215 * β ^ 2 * k0 ^ 2 * q ^ 2
        - 540 * β ^ 2 * kp ^ 2) * exp (-3 * n) + 81 * m ^ 2 * q ^ 2 * exp (3 * n)
        + (15 * q ^ 2 + 8) * exp n) / (144 * β)) 0 := by
  have h := D_ableitung β n K0 Pv k0 kp nc q m 0
  rw [mittel_dichteAA_null] at h
  convert h using 1
  field_simp
  ring

/-- Die gedruckte Form bei Pi = 0, mit e^(4n), e^(2n) und e^(-3n) geschrieben. -/
theorem transversale_gedruckt (hβ : β ≠ 0) :
    HasDerivAt (D β n K0 0 k0 kp nc q m)
      ((135 * β ^ 2 * (9 * k0 ^ 2 * q ^ 2 - 4 * kp ^ 2)
        + (81 * m ^ 2 * q ^ 2 * exp (2 * n) + 15 * q ^ 2 + 8) * exp (4 * n)) * exp (-3 * n)
        / (144 * β)) 0 := by
  have h := transversale β n K0 0 k0 kp nc q m hβ
  convert h using 1
  have e1 : exp (4 * n) * exp (-3 * n) = exp n := by
    rw [← exp_add]
    ring_nf
  have e2 : exp (2 * n) * exp (4 * n) * exp (-3 * n) = exp (3 * n) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  rw [div_left_inj' (by positivity)]
  linear_combination (81 * m ^ 2 * q ^ 2) * e2 + (15 * q ^ 2 + 8) * e1

/-- Der Unterschied zur gedruckten Formel bei freiem Pi ist genau 15 beta Pi (Pi + 3 k_0 q)
e^(-3n)/4. -/
theorem transversale_differenz (hβ : β ≠ 0) :
    ((540 * Pv ^ 2 * β ^ 2 + 1620 * Pv * β ^ 2 * k0 * q + 1215 * β ^ 2 * k0 ^ 2 * q ^ 2
        - 540 * β ^ 2 * kp ^ 2) * exp (-3 * n) + 81 * m ^ 2 * q ^ 2 * exp (3 * n)
        + (15 * q ^ 2 + 8) * exp n) / (144 * β)
      - ((1215 * β ^ 2 * k0 ^ 2 * q ^ 2 - 540 * β ^ 2 * kp ^ 2) * exp (-3 * n)
        + 81 * m ^ 2 * q ^ 2 * exp (3 * n) + (15 * q ^ 2 + 8) * exp n) / (144 * β)
      = 15 / 4 * β * Pv * (Pv + 3 * k0 * q) * exp (-3 * n) := by
  field_simp
  ring

/-- Lokale Eindeutigkeit: bei nichtverschwindender Transversale ist A = 0 in einer punktierten
Umgebung die einzige Nullstelle der Kettenbedingung D = 0. -/
theorem lokale_eindeutigkeit (hβ : β ≠ 0)
    (ht : ((540 * Pv ^ 2 * β ^ 2 + 1620 * Pv * β ^ 2 * k0 * q + 1215 * β ^ 2 * k0 ^ 2 * q ^ 2
        - 540 * β ^ 2 * kp ^ 2) * exp (-3 * n) + 81 * m ^ 2 * q ^ 2 * exp (3 * n)
        + (15 * q ^ 2 + 8) * exp n) / (144 * β) ≠ 0) :
    ∀ᶠ A in 𝓝[≠] (0 : ℝ), D β n K0 Pv k0 kp nc q m A ≠ 0 :=
  (transversale β n K0 Pv k0 kp nc q m hβ).eventually_ne ht

/-! Referenzpunkt n = A = n_c = n_q = 0, K_0 = k_0 = 1, k_p = 0, beta = 1, m = 0, Pi = 0 -/

theorem referenz_H : Hq 1 0 1 0 1 0 0 0 0 0 = 0 := by
  unfold Hq
  rw [mittel_dichte_null]
  simp

theorem referenz_H2 : mittel (dichteAA 1 0 1 0 1 0 0 0 0 0) = -(1 / 6) := by
  rw [mittel_dichteAA_null]
  simp
  norm_num

/-- dD/dA = 1/18, W = {C_c, D} = -(1/3) dD/dA = -1/54 und {Pi, D} = 3W = -1/18. -/
theorem referenz_kette :
    HasDerivAt (D 1 0 1 0 1 0 0 0 0) (1 / 18) 0 ∧ -(1 / 3) * (1 / 18 : ℝ) = -(1 / 54)
      ∧ 3 * (-(1 / 54) : ℝ) = -(1 / 18) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := D_ableitung 1 0 1 0 1 0 0 0 0 0
  rw [referenz_H2] at h
  convert h using 1
  norm_num

/-! Homogene Funktion H_hom bei A = 0 und Pi = 0 -/

def Hhom : ℝ :=
  β / 2 * exp (-3 * n) * (-K0 ^ 2 - 9 / 2 * k0 ^ 2 * q ^ 2 + k0 ^ 2 + 2 * kp ^ 2)
    + exp n / (4 * β) * q ^ 2 + m ^ 2 / (2 * β) * exp (3 * n) * (nc ^ 2 + 1 / 2 * q ^ 2)

theorem H_red_homogen : Hq β n K0 0 k0 kp nc q m 0 = Hhom β n K0 k0 kp nc q m := by
  unfold Hq Hhom
  rw [mittel_dichte_null]
  ring

/-- Impulsableitungen von H_hom; am Referenzpunkt -1, +1 und 0. -/
theorem Hhom_impulse :
    HasDerivAt (fun K => Hhom β n K k0 kp nc q m) (-(β * exp (-3 * n) * K0)) K0 ∧
    HasDerivAt (fun k => Hhom β n K0 k kp nc q m)
      (β * exp (-3 * n) * (1 - 9 / 2 * q ^ 2) * k0) k0 ∧
    HasDerivAt (fun k => Hhom β n K0 k0 k nc q m) (2 * β * exp (-3 * n) * kp) kp := by
  unfold Hhom
  refine ⟨?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_id K0).pow 2).neg.add_const (-(9 / 2) * k0 ^ 2 * q ^ 2 + k0 ^ 2
      + 2 * kp ^ 2)).const_mul (β / 2 * exp (-3 * n))).add_const
      (exp n / (4 * β) * q ^ 2 + m ^ 2 / (2 * β) * exp (3 * n) * (nc ^ 2 + 1 / 2 * q ^ 2))
    convert h using 1
    · funext K
      simp
      ring
    · simp
      ring
  · have h := ((((hasDerivAt_id k0).pow 2).const_mul (1 - 9 / 2 * q ^ 2)).add_const
      (-K0 ^ 2 + 2 * kp ^ 2)).const_mul (β / 2 * exp (-3 * n)) |>.add_const
      (exp n / (4 * β) * q ^ 2 + m ^ 2 / (2 * β) * exp (3 * n) * (nc ^ 2 + 1 / 2 * q ^ 2))
    convert h using 1
    · funext k
      simp
      ring
    · simp
      ring
  · have h := ((((hasDerivAt_id kp).pow 2).const_mul 2).add_const
      (-K0 ^ 2 - 9 / 2 * k0 ^ 2 * q ^ 2 + k0 ^ 2)).const_mul (β / 2 * exp (-3 * n)) |>.add_const
      (exp n / (4 * β) * q ^ 2 + m ^ 2 / (2 * β) * exp (3 * n) * (nc ^ 2 + 1 / 2 * q ^ 2))
    convert h using 1
    · funext k
      simp
      ring
    · simp
      ring

/-! Leck der Impulsconstraint auf der Constraintflaeche -/

/-- Residual r = P'/3 - P alpha' - p phi' im Paritaetssektor B = P_c = 0. -/
def rLeck (A P0 P1 p0 pq q θ : ℝ) : ℝ :=
  2 * P1 * cos θ / 3 - (P0 + 2 * P1 * sin θ) * (A * cos θ) - (p0 + 2 * pq * sin θ) * (q * cos θ)

theorem leck_auf_flaeche (A P0 P1 p0 pq q θ : ℝ) (hC : P1 = 3 / 2 * (P0 * A + p0 * q)) :
    rLeck A P0 P1 p0 pq q θ = -(3 / 2 * A ^ 2 * P0 + 3 / 2 * A * p0 * q + pq * q) * sin (2 * θ) := by
  unfold rLeck
  rw [hC, sin_two_mul]
  ring

/-- In den reduzierten Variablen (P_0 = K_0, p_0 = k_0, p_q = k_p + 3A k_0/2) ist die Amplitude
-3K_0 A^2/2 - 3A k_0 n_q - k_p n_q; auf dem Zweig A = 0 bleibt -k_p n_q. -/
theorem leck_reduziert (A K0 k0 kp nq : ℝ) :
    -(3 / 2 * A ^ 2 * K0 + 3 / 2 * A * k0 * nq + (kp + 3 / 2 * A * k0) * nq)
      = -(3 / 2) * K0 * A ^ 2 - 3 * A * k0 * nq - kp * nq := by
  ring

theorem leck_zweig (K0 k0 kp nq θ : ℝ) :
    rLeck 0 K0 (3 / 2 * (K0 * 0 + k0 * nq)) k0 (kp + 3 / 2 * 0 * k0) nq θ
      = -(kp * nq) * sin (2 * θ) := by
  rw [leck_auf_flaeche 0 K0 _ k0 _ nq θ rfl]
  ring

end HomogenerZweig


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
