import Lean
import Mathlib
/-
Beweis: Krümmungsinvarianten und Krümmungsschwanz des Strahlungs-Minisuperspace-Bounce
Kapitel: 23
Baut auf: Bounce/GravityBounce
Aussage: Für a_b > 0, T_0 > 0 und die Bohmsche Bahn a(T) = a_b sqrt(1 + T^2/T_0^2) mit Lapse N = a, H = a_T/a^2, A = a_b^2/T_0^2 und B = a_b^4/T_0^2 gilt H^2 = rho_eff = A/a^4 - B/a^6, die Kontinuität d rho_eff/da = -3(rho_eff + p_eff)/a mit p_eff = A/(3a^4) - B/a^6, die Eigenzeitableitung H-Punkt = H_T/a = -2A/a^4 + 3B/a^6 = -(3/2)(rho_eff + p_eff), damit R = 6(H-Punkt + 2H^2) = 6B/a^6 und K = 12((H-Punkt + H^2)^2 + H^4) = 12[(-A/a^4 + 2B/a^6)^2 + (A/a^4 - B/a^6)^2]; beide sind für a >= a_b am Bounce maximal mit R_b = 6/(T_0^2 a_b^2) und K_b = 12/(T_0^4 a_b^4), es gilt K_b > K genau für T_0^4 a_b^4 K < 12, die Bounce-Wahrscheinlichkeit P(a_b < x) unter der Dichte c exp(-2a^2/T_0) (c > 0) liegt zwischen c x exp(-2x^2/T_0) und c x, und die Funktion K_b mal dieser Dichte ist auf (0, 1) nicht integrierbar.
-/



namespace StrahlungsKruemmung

open Real MeasureTheory

noncomputable section

/-- Bohmsche Bahn a(T) = a_b sqrt(1 + T^2/T_0^2). -/
def scale (ab τ T : ℝ) : ℝ := ab * Real.sqrt (1 + T ^ 2 / τ ^ 2)

/-- Hubble-Rate in Eigenzeit, H = a_T/a^2 = a_b^2 T/(T_0^2 a^3). -/
def hub (ab τ T : ℝ) : ℝ := ab ^ 2 * T / (τ ^ 2 * scale ab τ T ^ 3)

def rhoE (A B a : ℝ) : ℝ := A / a ^ 4 - B / a ^ 6

def pE (A B a : ℝ) : ℝ := A / (3 * a ^ 4) - B / a ^ 6

def hdot (A B a : ℝ) : ℝ := -2 * A / a ^ 4 + 3 * B / a ^ 6

def kretsch (A B a : ℝ) : ℝ :=
  12 * ((-A / a ^ 4 + 2 * B / a ^ 6) ^ 2 + (A / a ^ 4 - B / a ^ 6) ^ 2)

theorem scale_sq (ab τ T : ℝ) (hτ : 0 < τ) :
    scale ab τ T ^ 2 = ab ^ 2 * (1 + T ^ 2 / τ ^ 2) := by
  unfold scale
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem scale_pos (ab τ T : ℝ) (hab : 0 < ab) : 0 < scale ab τ T := by
  unfold scale
  have h : 0 < 1 + T ^ 2 / τ ^ 2 := by positivity
  exact mul_pos hab (Real.sqrt_pos.mpr h)

theorem scale_ge (ab τ T : ℝ) (hab : 0 < ab) (hτ : 0 < τ) : ab ≤ scale ab τ T := by
  have hs := scale_sq ab τ T hτ
  have hp := scale_pos ab τ T hab
  have hq : 0 ≤ T ^ 2 / τ ^ 2 := by positivity
  nlinarith

/-- a_T = a_b^2 T/(T_0^2 a). -/
theorem scale_hasDerivAt (ab τ T : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    HasDerivAt (scale ab τ) (ab ^ 2 * T / (τ ^ 2 * scale ab τ T)) T := by
  have hrad : 0 < 1 + T ^ 2 / τ ^ 2 := by positivity
  have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / τ ^ 2) (2 * T / τ ^ 2) T := by
    have h0 := ((hasDerivAt_pow 2 T).div_const (τ ^ 2)).const_add 1
    convert h0 using 1
    ring
  have h := (hi.sqrt (ne_of_gt hrad)).const_mul ab
  have hsq : 0 < Real.sqrt (1 + T ^ 2 / τ ^ 2) := Real.sqrt_pos.mpr hrad
  have ht := ne_of_gt hτ
  have hab' := ne_of_gt hab
  unfold scale
  convert h using 1
  generalize Real.sqrt (1 + T ^ 2 / τ ^ 2) = s at hsq ⊢
  have hs0 := ne_of_gt hsq
  field_simp

/-- H = a_T/a^2 (Lapse N = a). -/
theorem hub_eq (ab τ T : ℝ) (hab : 0 < ab) :
    hub ab τ T = ab ^ 2 * T / (τ ^ 2 * scale ab τ T) / scale ab τ T ^ 2 := by
  have hp := ne_of_gt (scale_pos ab τ T hab)
  unfold hub
  field_simp

theorem key_rel (ab τ T : ℝ) (hτ : 0 < τ) :
    ab ^ 2 * T ^ 2 = scale ab τ T ^ 2 * τ ^ 2 - ab ^ 2 * τ ^ 2 := by
  have ht := ne_of_gt hτ
  rw [scale_sq ab τ T hτ]
  field_simp
  ring

/-- Modifizierte Friedmann-Relation H^2 = A/a^4 - B/a^6. -/
theorem hub_sq (ab τ T : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    hub ab τ T ^ 2 = rhoE (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) (scale ab τ T) := by
  have hp := ne_of_gt (scale_pos ab τ T hab)
  have ht := ne_of_gt hτ
  have h1 : hub ab τ T ^ 2 = ab ^ 2 * (ab ^ 2 * T ^ 2) / (τ ^ 4 * scale ab τ T ^ 6) := by
    unfold hub
    field_simp
  rw [h1, key_rel ab τ T hτ]
  unfold rhoE
  field_simp

/-- Kontinuität: d rho_eff/da = -3 (rho_eff + p_eff)/a. -/
theorem rho_continuity (A B a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (rhoE A B) (-3 * (rhoE A B a + pE A B a) / a) a := by
  have h4 := ((hasDerivAt_pow 4 a).inv (pow_ne_zero 4 ha)).const_mul A
  have h6 := ((hasDerivAt_pow 6 a).inv (pow_ne_zero 6 ha)).const_mul B
  have hval : -3 * (rhoE A B a + pE A B a) / a
      = A * (-(↑4 * a ^ (4 - 1)) / (a ^ 4) ^ 2) - B * (-(↑6 * a ^ (6 - 1)) / (a ^ 6) ^ 2) := by
    unfold rhoE pE
    field_simp
    ring
  rw [hval]
  convert h4.sub h6 using 1

theorem hub_hasDerivAt_raw (ab τ T : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    HasDerivAt (hub ab τ)
      (ab ^ 2 / (τ ^ 2 * scale ab τ T ^ 3)
        - 3 * ab ^ 2 * (ab ^ 2 * T ^ 2) / (τ ^ 4 * scale ab τ T ^ 5)) T := by
  have hp := ne_of_gt (scale_pos ab τ T hab)
  have ht := ne_of_gt hτ
  have hd := ((scale_hasDerivAt ab τ T hab hτ).pow 3).const_mul (τ ^ 2)
  have hn := (hasDerivAt_id T).const_mul (ab ^ 2)
  have hq := hn.div hd (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 3 hp))
  have hf : hub ab τ = fun x => ab ^ 2 * id x / (τ ^ 2 * scale ab τ x ^ 3) := by
    funext x
    rfl
  rw [hf]
  convert hq using 1
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- Eigenzeitableitung: d H/dT = a (-2A/a^4 + 3B/a^6), also H-Punkt = H_T/a = hdot. -/
theorem hub_hasDerivAt (ab τ T : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    HasDerivAt (hub ab τ)
      (scale ab τ T * hdot (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) (scale ab τ T)) T := by
  have hp := ne_of_gt (scale_pos ab τ T hab)
  have ht := ne_of_gt hτ
  convert hub_hasDerivAt_raw ab τ T hab hτ using 1
  rw [key_rel ab τ T hτ]
  unfold hdot
  field_simp
  ring

theorem hdot_eq (A B a : ℝ) (ha : a ≠ 0) :
    hdot A B a = -(3 / 2) * (rhoE A B a + pE A B a) := by
  unfold hdot rhoE pE
  field_simp
  ring

/-- Ricci-Skalar R = 6 (H-Punkt + 2 H^2) = 6 B/a^6. -/
theorem ricci_eq (A B a : ℝ) (ha : a ≠ 0) :
    6 * (hdot A B a + 2 * rhoE A B a) = 6 * B / a ^ 6 := by
  unfold hdot rhoE
  field_simp
  ring

/-- Kretschmann-Skalar 12((H-Punkt + H^2)^2 + H^4) in der gedruckten Form. -/
theorem kretsch_eq (A B a : ℝ) (ha : a ≠ 0) :
    12 * ((hdot A B a + rhoE A B a) ^ 2 + rhoE A B a ^ 2) = kretsch A B a := by
  unfold hdot rhoE kretsch
  field_simp
  ring

/-- Am Bounce: rho_eff + p_eff = -2/(3 T_0^2 a_b^2). -/
theorem nec_bounce (ab τ : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    rhoE (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) ab + pE (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) ab
      = -2 / (3 * τ ^ 2 * ab ^ 2) := by
  have h1 := ne_of_gt hab
  have h2 := ne_of_gt hτ
  unfold rhoE pE
  field_simp
  ring

theorem ricci_bounce (ab τ : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    6 * (ab ^ 4 / τ ^ 2) / ab ^ 6 = 6 / (τ ^ 2 * ab ^ 2) := by
  have h1 := ne_of_gt hab
  have h2 := ne_of_gt hτ
  field_simp

theorem kretsch_bounce (ab τ : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    kretsch (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) ab = 12 / (τ ^ 4 * ab ^ 4) := by
  have h1 := ne_of_gt hab
  have h2 := ne_of_gt hτ
  unfold kretsch
  field_simp
  ring

/-- Maximum des Ricci-Skalars am Bounce. -/
theorem ricci_max (ab τ a : ℝ) (hab : 0 < ab) (hτ : 0 < τ) (ha : ab ≤ a) :
    6 * (ab ^ 4 / τ ^ 2) / a ^ 6 ≤ 6 * (ab ^ 4 / τ ^ 2) / ab ^ 6 := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ hab.le ha 6

theorem poly_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ^ 4 * (5 * y ^ 2 - 6 * y + 2) ≤ 1 := by
  have hf : 1 - y ^ 4 * (5 * y ^ 2 - 6 * y + 2)
      = (1 - y) * (5 * y ^ 5 + (1 - y ^ 4) + y ^ 3 + y ^ 2 + y) := by ring
  have hy4 : y ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have hpos : 0 ≤ (1 - y) * (5 * y ^ 5 + (1 - y ^ 4) + y ^ 3 + y ^ 2 + y) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ 1 - y ^ 4 := by linarith
    positivity
  linarith

theorem kretsch_in_y (ab τ a : ℝ) (hab : 0 < ab) (hτ : 0 < τ) (ha : a ≠ 0) :
    kretsch (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) a
      = 12 / (τ ^ 4 * ab ^ 4) * ((ab ^ 2 / a ^ 2) ^ 4 *
        (5 * (ab ^ 2 / a ^ 2) ^ 2 - 6 * (ab ^ 2 / a ^ 2) + 2)) := by
  have h1 := ne_of_gt hab
  have h2 := ne_of_gt hτ
  unfold kretsch
  field_simp
  ring

/-- Maximum des Kretschmann-Skalars am Bounce. -/
theorem kretsch_max (ab τ a : ℝ) (hab : 0 < ab) (hτ : 0 < τ) (ha : ab ≤ a) :
    kretsch (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) a ≤ kretsch (ab ^ 2 / τ ^ 2) (ab ^ 4 / τ ^ 2) ab := by
  have hapos : 0 < a := lt_of_lt_of_le hab ha
  rw [kretsch_in_y ab τ a hab hτ hapos.ne', kretsch_bounce ab τ hab hτ]
  have hy0 : 0 ≤ ab ^ 2 / a ^ 2 := by positivity
  have hy1 : ab ^ 2 / a ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hab.le ha 2
  have hc : 0 < 12 / (τ ^ 4 * ab ^ 4) := by positivity
  calc 12 / (τ ^ 4 * ab ^ 4) * ((ab ^ 2 / a ^ 2) ^ 4 *
        (5 * (ab ^ 2 / a ^ 2) ^ 2 - 6 * (ab ^ 2 / a ^ 2) + 2))
      ≤ 12 / (τ ^ 4 * ab ^ 4) * 1 := by
        exact mul_le_mul_of_nonneg_left (poly_le _ hy0 hy1) hc.le
    _ = 12 / (τ ^ 4 * ab ^ 4) := mul_one _

/-- Schwellenbedingung K_b > K. -/
theorem tail_iff (ab τ K : ℝ) (hab : 0 < ab) (hτ : 0 < τ) :
    K < 12 / (τ ^ 4 * ab ^ 4) ↔ τ ^ 4 * ab ^ 4 * K < 12 := by
  rw [lt_div_iff₀ (by positivity), mul_comm]

/-- Lineare Schranken der Bounce-Wahrscheinlichkeit P(a_b < x). -/
theorem prob_bounds (c T0 x : ℝ) (hc : 0 < c) (hT : 0 < T0) (hx : 0 < x) :
    c * x * Real.exp (-2 * x ^ 2 / T0) ≤ ∫ a in (0 : ℝ)..x, c * Real.exp (-2 * a ^ 2 / T0) ∧
      ∫ a in (0 : ℝ)..x, c * Real.exp (-2 * a ^ 2 / T0) ≤ c * x := by
  have hcont : Continuous fun a : ℝ => c * Real.exp (-2 * a ^ 2 / T0) := by fun_prop
  have hint : IntervalIntegrable (fun a : ℝ => c * Real.exp (-2 * a ^ 2 / T0)) volume 0 x :=
    hcont.intervalIntegrable 0 x
  constructor
  · have h := intervalIntegral.integral_mono_on hx.le
      (intervalIntegrable_const (c := c * Real.exp (-2 * x ^ 2 / T0))) hint
      (fun a ha => by
        have h1 : -2 * x ^ 2 / T0 ≤ -2 * a ^ 2 / T0 := by
          apply div_le_div_of_nonneg_right _ hT.le
          have : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha.1 ha.2 2
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hc.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · have h := intervalIntegral.integral_mono_on hx.le hint (intervalIntegrable_const (c := c))
      (fun a _ => by
        have h1 : -2 * a ^ 2 / T0 ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hT.le
          nlinarith [sq_nonneg a]
        have h2 : Real.exp (-2 * a ^ 2 / T0) ≤ 1 := Real.exp_le_one_iff.mpr h1
        nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

/-- Der Erwartungswert von K_b divergiert: K_b mal Dichte ist auf (0, 1) nicht integrierbar. -/
theorem mean_diverges (c T0 τ : ℝ) (hc : 0 < c) (hT : 0 < T0) (hτ : 0 < τ) :
    ¬ IntervalIntegrable
      (fun a : ℝ => 12 / (τ ^ 4 * a ^ 4) * (c * Real.exp (-2 * a ^ 2 / T0))) volume 0 1 := by
  intro hI
  set m : ℝ := 12 / τ ^ 4 * c * Real.exp (-2 / T0) with hm
  have hm0 : 0 < m := by positivity
  have hle : (fun x => ‖m * x⁻¹‖) ≤ᵐ[volume.restrict (Set.uIoc 0 1)]
      fun x => ‖12 / (τ ^ 4 * x ^ 4) * (c * Real.exp (-2 * x ^ 2 / T0))‖ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have he : Real.exp (-2 / T0) ≤ Real.exp (-2 * x ^ 2 / T0) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hT.le
      linarith
    have hx4 : x ^ 4 ≤ x := by
      have : x ^ 4 = x * x ^ 3 := by ring
      rw [this]
      have : x ^ 3 ≤ 1 := pow_le_one₀ hx0.le hx1
      nlinarith
    have hp1 : 0 < m * x⁻¹ := by positivity
    have hp2 : 0 < 12 / (τ ^ 4 * x ^ 4) * (c * Real.exp (-2 * x ^ 2 / T0)) := by positivity
    rw [Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hp2.le, hm]
    have hinv : 12 / τ ^ 4 * x⁻¹ ≤ 12 / (τ ^ 4 * x ^ 4) := by
      have hi : x⁻¹ ≤ (x ^ 4)⁻¹ := inv_anti₀ (by positivity) hx4
      calc 12 / τ ^ 4 * x⁻¹ ≤ 12 / τ ^ 4 * (x ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 12 / (τ ^ 4 * x ^ 4) := by ring
    calc 12 / τ ^ 4 * c * Real.exp (-2 / T0) * x⁻¹
        = (12 / τ ^ 4 * x⁻¹) * (c * Real.exp (-2 / T0)) := by ring
      _ ≤ 12 / (τ ^ 4 * x ^ 4) * (c * Real.exp (-2 * x ^ 2 / T0)) := by
        apply mul_le_mul hinv (mul_le_mul_of_nonneg_left he hc.le) (by positivity)
          (by positivity)
  have hg : IntervalIntegrable (fun x : ℝ => m * x⁻¹) volume 0 1 :=
    hI.mono_fun (by fun_prop) hle
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    have := hg.const_mul m⁻¹
    refine this.congr (fun x _ => ?_)
    show m⁻¹ * (m * x⁻¹) = x⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h | h
  · norm_num at h
  · exact h (by simp)

end

end StrahlungsKruemmung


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
