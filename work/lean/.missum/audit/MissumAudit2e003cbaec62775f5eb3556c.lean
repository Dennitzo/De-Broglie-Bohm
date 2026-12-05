import Lean
import Mathlib
/-
Beweis: Uhrstromschranke, Bounce auf der geführten Bahn, Flussmarke und Gegenbeispiele der Voraussetzungskette
Kapitel: 9
Baut auf: NFelder/Konfiguration/KonfigurationsMetrikN; NFelder/Fuehrung/GuidedFlowPicard; NFelder/Bounce/MultiFieldBounceJets
Aussage: Für β > 0 ist der Uhrstrom 𝒥^{φ^1} = μ_nR^2βe^{-3α}S_{φ^1} = β^{-(n-1)/2}e^{γ_nα}R^2S_{φ^1}, und aus γ_n ≥ 0, α ≥ α_-, R ≥ R_0 > 0, S_{φ^1} ≥ c > 0 folgt die scharfe Schranke 𝒥^{φ^1} ≥ β^{-(n-1)/2}e^{γ_nα_-}R_0^2c > 0 (für n = 1: R_0^2c, für n = 2 am Bounce β^{-1/2}e^{3x/2}r_*^2p_*); erfüllt α(t) die geführte Gleichung α̇ = H(t) mit H(0) = 0 und Ḣ(0) > 0, so hat α bei t = 0 ein striktes lokales Minimum; für n = 1 ist eine Flussmarke F mit ∂_αF = 𝒥^φ, ∂_φF = -𝒥^α entlang jeder Führung α̇ = N𝒥^α/ρ, φ̇ = N𝒥^φ/ρ konstant; ohne Knotenfreiheit ist V^φ = βe^{-3α}∂_φ arctan(φ/α) auf (1/m, 0) unbeschränkt, ohne Uhrengradientenschranke hat der divergenzfreie Strom 𝒥 = (-α, φ) mit Flussmarke αφ keine positive Untergrenze, der Strom 𝒥 = (0, φ) ist nicht divergenzfrei, und für n = 2 ist 𝒥 = (0, bφ^2, bφ^1) mit b = βe^{-3α} divergenzfrei, besitzt aber keine entlang der Führung konstante Funktion F mit ∂_αF = bφ^2 und ∂_{φ^1}F = 0.
-/



open Real Filter Topology

namespace UhrstromKette

noncomputable section

/-- Maßdichte μ_n = (β^{-1}e^{3α})^{(n+1)/2}. -/
def mu (n : ℕ) (β α : ℝ) : ℝ := (β⁻¹ * Real.exp (3 * α)) ^ (((n : ℝ) + 1) / 2)

/-- γ_n = 3(n-1)/2. -/
def gam (n : ℕ) : ℝ := 3 / 2 * ((n : ℝ) - 1)

/-- β^{-(n-1)/2}. -/
def Bn (n : ℕ) (β : ℝ) : ℝ := β ^ (-((n : ℝ) - 1) / 2)

theorem mu_closed (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α = β ^ (-((n : ℝ) + 1) / 2) * Real.exp (3 * ((n : ℝ) + 1) / 2 * α) := by
  unfold mu
  rw [Real.mul_rpow (inv_nonneg.mpr hβ.le) (Real.exp_pos _).le, Real.inv_rpow hβ.le,
    ← Real.exp_mul, ← Real.rpow_neg hβ.le]
  congr 2 <;> ring

theorem mu_Mphi (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α * (β * Real.exp (-3 * α)) = Bn n β * Real.exp (gam n * α) := by
  rw [mu_closed n β α hβ]
  have h1 : β ^ (-((n : ℝ) + 1) / 2) * β = β ^ (-((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add_one hβ.ne']
    congr 1
    ring
  have h2 : Real.exp (3 * ((n : ℝ) + 1) / 2 * α) * Real.exp (-3 * α)
      = Real.exp (gam n * α) := by
    rw [← Real.exp_add]
    congr 1
    unfold gam
    ring
  calc β ^ (-((n : ℝ) + 1) / 2) * Real.exp (3 * ((n : ℝ) + 1) / 2 * α)
        * (β * Real.exp (-3 * α))
      = (β ^ (-((n : ℝ) + 1) / 2) * β)
          * (Real.exp (3 * ((n : ℝ) + 1) / 2 * α) * Real.exp (-3 * α)) := by ring
    _ = Bn n β * Real.exp (gam n * α) := by rw [h1, h2]; rfl

/-! 1. Uhrstrom und Untergrenze. -/

/-- 𝒥^{φ^1} = μ_nR²M^{φ^1φ^1}S_{φ^1} = β^{-(n-1)/2}e^{γ_nα}R²S_{φ^1}. -/
theorem clock_current (n : ℕ) (β α R S : ℝ) (hβ : 0 < β) :
    mu n β α * R ^ 2 * (β * Real.exp (-3 * α)) * S = Bn n β * Real.exp (gam n * α) * R ^ 2 * S := by
  rw [← mu_Mphi n β α hβ]; ring

/-- **Uhrstromschranke** (§9.8, §9.11 Schritt 1). -/
theorem clock_lower_bound (n : ℕ) (β α αm R R0 S c : ℝ) (hβ : 0 < β) (hγ : 0 ≤ gam n)
    (hα : αm ≤ α) (hR0 : 0 < R0) (hR : R0 ≤ R) (hc : 0 < c) (hS : c ≤ S) :
    0 < Bn n β * Real.exp (gam n * αm) * R0 ^ 2 * c ∧
      Bn n β * Real.exp (gam n * αm) * R0 ^ 2 * c
        ≤ mu n β α * R ^ 2 * (β * Real.exp (-3 * α)) * S := by
  rw [clock_current n β α R S hβ]
  have hB : 0 < Bn n β := Real.rpow_pos_of_pos hβ _
  refine ⟨by positivity, ?_⟩
  have he : Real.exp (gam n * αm) ≤ Real.exp (gam n * α) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hα hγ)
  have hR2 : R0 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hR0.le hR 2
  have h1 : Bn n β * Real.exp (gam n * αm) ≤ Bn n β * Real.exp (gam n * α) :=
    mul_le_mul_of_nonneg_left he hB.le
  have h2 : Bn n β * Real.exp (gam n * αm) * R0 ^ 2 ≤ Bn n β * Real.exp (gam n * α) * R ^ 2 :=
    mul_le_mul h1 hR2 (by positivity) (by positivity)
  exact mul_le_mul h2 hS hc.le (by positivity)

/-- Einfeldfall: Maß und Metrik kürzen sich, 𝒥^φ = R²S_φ. -/
theorem clock_current_one (β α R S : ℝ) (hβ : 0 < β) :
    mu 1 β α * R ^ 2 * (β * Real.exp (-3 * α)) * S = R ^ 2 * S := by
  rw [clock_current 1 β α R S hβ]
  norm_num [Bn, gam]

/-- Zweifeldfall am Bounce q_b = (x,0,0): 𝒥^{φ^1} = β^{-1/2}e^{3x/2}r_*²p_*, und
μ_2 = β^{-3/2}e^{9α/2}. -/
theorem clock_current_two (β x r p : ℝ) (hβ : 0 < β) :
    mu 2 β x * r ^ 2 * (β * Real.exp (-3 * x)) * p
        = β ^ (-(1 / 2 : ℝ)) * Real.exp (3 / 2 * x) * r ^ 2 * p ∧
      mu 2 β x = β ^ (-(3 / 2 : ℝ)) * Real.exp (9 / 2 * x) := by
  constructor
  · rw [clock_current 2 β x r p hβ]
    norm_num [Bn, gam]
  · rw [mu_closed 2 β x hβ]
    norm_num

/-! 2. Bounce auf der geführten Bahn. -/

/-- **Bounce-Eigenschaft** (§9.11 Schritt 4): Aus α̇ = H, H(0) = 0 und Ḣ(0) > 0 folgt ein
striktes lokales Minimum von α bei t = 0. -/
theorem bounce_strict_min (α H : ℝ → ℝ) (Hd : ℝ) (hα : ∀ t, HasDerivAt α (H t) t)
    (hH : HasDerivAt H Hd 0) (h0 : H 0 = 0) (hpos : 0 < Hd) :
    ∃ δ > 0, ∀ t, t ≠ 0 → |t| < δ → α 0 < α t := by
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * H t := by
    have hs := hH.tendsto_slope_zero
    have := hs.eventually (lt_mem_nhds hpos)
    simpa [h0] using this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have key : ∀ y, y ≠ 0 → |y| < δ → 0 < y⁻¹ * H y := by
    intro y hy hyδ
    exact hball (by rwa [Real.dist_eq, sub_zero]) hy
  have hcont : Continuous α := continuous_iff_continuousAt.mpr (fun t => (hα t).continuousAt)
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  rcases lt_or_gt_of_ne ht with hneg | hposT
  · have hanti : StrictAntiOn α (Set.Icc t 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t 0) hcont.continuousOn (fun x hx => ?_)
      rw [interior_Icc] at hx
      rw [(hα x).deriv]
      have hx0 : x ≠ 0 := hx.2.ne
      have hxδ : |x| < δ := by
        rw [abs_of_neg hx.2]
        rw [abs_of_neg hneg] at htδ
        linarith [hx.1]
      exact neg_of_mul_pos_right (key x hx0 hxδ) (inv_nonpos.mpr hx.2.le)
    exact hanti ⟨le_refl t, hneg.le⟩ ⟨hneg.le, le_refl 0⟩ hneg
  · have hmono : StrictMonoOn α (Set.Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont.continuousOn (fun x hx => ?_)
      rw [interior_Icc] at hx
      rw [(hα x).deriv]
      have hx0 : x ≠ 0 := hx.1.ne'
      have hxδ : |x| < δ := by
        rw [abs_of_pos hx.1]
        rw [abs_of_pos hposT] at htδ
        linarith [hx.2]
      exact (pos_iff_pos_of_mul_pos (key x hx0 hxδ)).mp (inv_pos.mpr hx.1)
    exact hmono ⟨le_refl 0, hposT.le⟩ ⟨hposT.le, le_refl t⟩ hposT

/-- Untergrenze des Skalenfaktors: aus α ≥ α_- folgt a = e^α ≥ e^{α_-} > 0. -/
theorem scale_lower (α αm : ℝ) (h : αm ≤ α) :
    0 < Real.exp αm ∧ Real.exp αm ≤ Real.exp α :=
  ⟨Real.exp_pos _, Real.exp_le_exp.mpr h⟩

/-! 3. Flussmarke (n = 1). -/

/-- Mit ∂_αF = 𝒥^φ, ∂_φF = -𝒥^α und α̇ = N𝒥^α/ρ, φ̇ = N𝒥^φ/ρ (ρ = μ_1R²) ist F längs der
Bahn konstant. -/
theorem flux_label_const (F : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (a p : ℝ → ℝ)
    (t N ρ Ja Jp : ℝ) (hF : HasFDerivAt F L (a t, p t)) (hL : ∀ v, L v = Jp * v.1 - Ja * v.2)
    (ha : HasDerivAt a (N * Ja / ρ) t) (hp : HasDerivAt p (N * Jp / ρ) t) :
    HasDerivAt (fun s => F (a s, p s)) 0 t := by
  have h := hF.comp_hasDerivAt t (ha.prodMk hp)
  convert h using 1
  rw [hL]
  ring

/-! 4. Gegenprüfungen. -/

/-- (i) Knoten: ∂_φ arctan(φ/α) = α/(α²+φ²) für α ≠ 0. -/
theorem node_phase_deriv (α φ : ℝ) (hα : α ≠ 0) :
    HasDerivAt (fun f => Real.arctan (f / α)) (α / (α ^ 2 + φ ^ 2)) φ := by
  have h := (Real.hasDerivAt_arctan (φ / α)).comp φ ((hasDerivAt_id φ).div_const α)
  convert h using 1
  field_simp

/-- (i) Auf (1/m, 0) ist V^φ = βe^{-3α}S_φ = βe^{-3/m}m unbeschränkt. -/
theorem node_velocity_unbounded (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ m : ℕ, 0 < m ∧
      K < β * Real.exp (-3 * (1 / (m : ℝ))) * ((1 / (m : ℝ)) / ((1 / (m : ℝ)) ^ 2 + 0 ^ 2)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (K / (β * Real.exp (-3))))
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmpos : (0 : ℝ) < m := by linarith
  refine ⟨m, by exact_mod_cast hmpos, ?_⟩
  have hval : (1 / (m : ℝ)) / ((1 / (m : ℝ)) ^ 2 + 0 ^ 2) = m := by
    rw [zero_pow two_ne_zero, add_zero]
    field_simp
  rw [hval]
  have hexp : Real.exp (-3) ≤ Real.exp (-3 * (1 / (m : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hmpos]; linarith
    linarith
  have hc : 0 < β * Real.exp (-3) := by positivity
  have hK : K < β * Real.exp (-3) * m := by
    have := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hc] at this
    linarith
  calc K < β * Real.exp (-3) * m := hK
    _ ≤ β * Real.exp (-3 * (1 / (m : ℝ))) * m := by
      apply mul_le_mul_of_nonneg_right _ hmpos.le
      exact mul_le_mul_of_nonneg_left hexp hβ.le

/-- (ii) Für R = 1, S = (α²+φ²)/2 ist 𝒥 = (-α, φ) divergenzfrei, F = αφ ist Flussmarke,
und 𝒥^φ = φ hat auf (α, 1/m) keine positive Untergrenze. -/
theorem clock_gradient_counterexample (α φ : ℝ) :
    HasDerivAt (fun a => (a ^ 2 + φ ^ 2) / 2) α α ∧
      HasDerivAt (fun f => (α ^ 2 + f ^ 2) / 2) φ φ ∧
      HasDerivAt (fun a : ℝ => -a) (-1) α ∧ HasDerivAt (fun f : ℝ => f) 1 φ ∧
      (-1 : ℝ) + 1 = 0 ∧
      HasDerivAt (fun a => a * φ) φ α ∧ HasDerivAt (fun f => α * f) (-(-α)) φ ∧
      ∀ c > 0, ∃ m : ℕ, 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) < c := by
  refine ⟨?_, ?_, (hasDerivAt_id α).neg, hasDerivAt_id φ, by norm_num, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_pow 2 α).add_const (φ ^ 2)).div_const 2
    convert h using 1; ring
  · have h := ((hasDerivAt_pow 2 φ).const_add (α ^ 2)).div_const 2
    convert h using 1; ring
  · have h := (hasDerivAt_id α).mul_const φ
    convert h using 1; simp
  · have h := (hasDerivAt_id φ).const_mul α
    convert h using 1; simp
  · intro c hc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
    exact ⟨m, by positivity, hm⟩

/-- §9.9: R = 1, S = φ²/2 gibt 𝒥 = (0, φ) mit Divergenz 1 ≠ 0. -/
theorem nonsolution_divergence (α φ : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 α ∧ HasDerivAt (fun f : ℝ => f) 1 φ ∧ (0 : ℝ) + 1 ≠ 0 :=
  ⟨hasDerivAt_const α 0, hasDerivAt_id φ, by norm_num⟩

/-- (iii) Für n = 2 ist 𝒥 = (0, b(α)φ², b(α)φ¹) mit b = βe^{-3α} divergenzfrei. -/
theorem two_field_current_divfree (β α φ1 φ2 : ℝ) :
    HasDerivAt (fun _ : ℝ => β * Real.exp (-3 * α) * φ2) 0 φ1 ∧
      HasDerivAt (fun _ : ℝ => β * Real.exp (-3 * α) * φ1) 0 φ2 :=
  ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- (iii) Keine skalare Flussmarke für n = 2: Es gibt kein F(α, φ¹, φ²) mit ∂_αF = bφ²,
∂_{φ^1}F = 0, differenzierbar in φ², das entlang der Führung α̇ = 0, φ̇¹ = bφ², φ̇² = bφ¹
konstant ist. -/
theorem no_scalar_potential (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ → ℝ → ℝ)
    (hFa : ∀ α φ1 φ2, HasDerivAt (fun a => F a φ1 φ2) (β * Real.exp (-3 * α) * φ2) α)
    (hF1 : ∀ α φ1 φ2, deriv (fun f => F α f φ2) φ1 = 0)
    (hF2 : ∀ α φ1 φ2, DifferentiableAt ℝ (fun g => F α φ1 g) φ2)
    (hconst : ∀ α φ1 φ2,
      (β * Real.exp (-3 * α) * φ2) * 0
        + deriv (fun f => F α f φ2) φ1 * (β * Real.exp (-3 * α) * φ2)
        + deriv (fun g => F α φ1 g) φ2 * (β * Real.exp (-3 * α) * φ1) = 0) :
    False := by
  have hb : ∀ α, 0 < β * Real.exp (-3 * α) := fun α => by positivity
  have hd2 : ∀ α φ2, deriv (fun g => F α 1 g) φ2 = 0 := by
    intro α φ2
    have h := hconst α 1 φ2
    rw [hF1, mul_zero, zero_mul, zero_add, zero_add, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_right (hb α).ne'
  have hcst : ∀ α, F α 1 1 = F α 1 0 := by
    intro α
    exact is_const_of_deriv_eq_zero (fun g => hF2 α 1 g) (hd2 α) 1 0
  have hfun : (fun a => F a 1 1) = fun a => F a 1 0 := funext hcst
  have h1 := hFa 0 1 1
  rw [hfun] at h1
  have h2 := h1.unique (hFa 0 1 0)
  have : β * Real.exp (-3 * 0) = 0 := by linarith
  exact (hb 0).ne' this

end

end UhrstromKette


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
