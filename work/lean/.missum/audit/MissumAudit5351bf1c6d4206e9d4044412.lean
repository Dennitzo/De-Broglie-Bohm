import Lean
import Mathlib
/-
Beweis: Endlicher Kollaps des superlinearen Normmodells
Kapitel: 17
Baut auf: Konsistenz/Vollstaendigkeit/GlobalExistenceBarrier; NFelder/Fuehrung/GuidedFlowExplicit
Aussage: Für alpha' = -exp(-3 alpha) mit alpha(0) = alpha_0 ist alpha(t) = log(exp(3 alpha_0) - 3t)/3 für t < t_* = exp(3 alpha_0)/3 eine Lösung mit a(t) = exp(alpha(t)) = (exp(3 alpha_0) - 3t)^(1/3) und a -> 0 für t -> t_* von links; jede auf [0,T] differenzierbare Lösung erfüllt exp(3 alpha(T)) = exp(3 alpha_0) - 3T, stimmt mit dieser Formel überein und existiert nur für T < t_*; der Wert a = eps > 0 wird genau bei t_eps = t_* - eps^3/3 < t_* erreicht, für eps = 0,05 ist eps^3/3 = 1/24000; das Führungsfeld -beta exp(-3 alpha) S_alpha mit beta > 0 und |S_alpha| >= sigma > 0 verletzt jede lineare Wachstumsschranke für alpha -> -unendlich.
-/



open Filter Topology

namespace SuperlinearerKollaps

/-- Kollapszeit des Normmodells. -/
noncomputable def tStar (a0 : ℝ) : ℝ := Real.exp (3 * a0) / 3

/-- Geschlossene Lösung des Normmodells. -/
noncomputable def alphaSol (a0 t : ℝ) : ℝ := Real.log (Real.exp (3 * a0) - 3 * t) / 3

theorem radicand_pos (a0 t : ℝ) (ht : t < tStar a0) : 0 < Real.exp (3 * a0) - 3 * t := by
  unfold tStar at ht
  linarith

theorem alphaSol_zero (a0 : ℝ) : alphaSol a0 0 = a0 := by
  unfold alphaSol
  rw [mul_zero, sub_zero, Real.log_exp]
  ring

theorem exp_three_alphaSol (a0 t : ℝ) (ht : t < tStar a0) :
    Real.exp (3 * alphaSol a0 t) = Real.exp (3 * a0) - 3 * t := by
  unfold alphaSol
  rw [show 3 * (Real.log (Real.exp (3 * a0) - 3 * t) / 3)
      = Real.log (Real.exp (3 * a0) - 3 * t) by ring]
  exact Real.exp_log (radicand_pos a0 t ht)

theorem exp_neg_three_alphaSol (a0 t : ℝ) (ht : t < tStar a0) :
    Real.exp (-3 * alphaSol a0 t) = 1 / (Real.exp (3 * a0) - 3 * t) := by
  rw [show -3 * alphaSol a0 t = -(3 * alphaSol a0 t) by ring, Real.exp_neg,
    exp_three_alphaSol a0 t ht, one_div]

/-- Die geschlossene Lösung erfüllt die Führungsgleichung alpha' = -exp(-3 alpha). -/
theorem hasDerivAt_alphaSol (a0 t : ℝ) (ht : t < tStar a0) :
    HasDerivAt (alphaSol a0) (-Real.exp (-3 * alphaSol a0 t)) t := by
  have hpos := radicand_pos a0 t ht
  have hinner : HasDerivAt (fun s => Real.exp (3 * a0) - 3 * s) (-3) t := by
    have hl : HasDerivAt (fun s => (3 : ℝ) * s) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    simpa using hl.const_sub (Real.exp (3 * a0))
  have hmain := (hinner.log hpos.ne').div_const (3 : ℝ)
  rw [exp_neg_three_alphaSol a0 t ht]
  convert hmain using 1
  field_simp

/-- Skalenfaktor als Kubikwurzel. -/
theorem scale_eq_rpow (a0 t : ℝ) (ht : t < tStar a0) :
    Real.exp (alphaSol a0 t) = (Real.exp (3 * a0) - 3 * t) ^ ((1 : ℝ) / 3) := by
  rw [Real.rpow_def_of_pos (radicand_pos a0 t ht)]
  unfold alphaSol
  ring_nf

theorem scale_pos (a0 t : ℝ) : 0 < Real.exp (alphaSol a0 t) := Real.exp_pos _

/-- Der Skalenfaktor verschwindet für t gegen t_* von links. -/
theorem scale_tendsto_zero (a0 : ℝ) :
    Tendsto (fun t => Real.exp (alphaSol a0 t)) (𝓝[<] tStar a0) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => (Real.exp (3 * a0) - 3 * t) ^ ((1 : ℝ) / 3)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by norm_num))
  have hval : (Real.exp (3 * a0) - 3 * tStar a0) ^ ((1 : ℝ) / 3) = 0 := by
    unfold tStar
    rw [show Real.exp (3 * a0) - 3 * (Real.exp (3 * a0) / 3) = 0 by ring]
    exact Real.zero_rpow (by norm_num)
  have hlim : Tendsto (fun t : ℝ => (Real.exp (3 * a0) - 3 * t) ^ ((1 : ℝ) / 3))
      (𝓝[<] tStar a0) (𝓝 0) := by
    rw [← hval]
    exact (hc.tendsto (tStar a0)).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (scale_eq_rpow a0 t ht).symm

/-- Jede Lösung auf [0,T] ist durch die Barriere festgelegt und endet vor t_*. -/
theorem solution_forced (α : ℝ → ℝ) (a0 T : ℝ) (hT : 0 ≤ T) (h0 : α 0 = a0)
    (hα : ∀ s ∈ Set.Icc 0 T, HasDerivAt α (-Real.exp (-3 * α s)) s) :
    Real.exp (3 * α T) = Real.exp (3 * a0) - 3 * T ∧ T < tStar a0 ∧
      α T = alphaSol a0 T := by
  set g : ℝ → ℝ := fun s => Real.exp (3 * α s) + 3 * s with hg
  have hgd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := by
    intro s hs
    have h3 : HasDerivAt (fun x => 3 * α x) (3 * -Real.exp (-3 * α s)) s :=
      (hα s hs).const_mul 3
    have he := h3.exp
    have hl : HasDerivAt (fun x : ℝ => 3 * x) 3 s := by
      simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
    have hsum := he.add hl
    convert hsum using 1
    rw [show -3 * α s = -(3 * α s) by ring, Real.exp_neg]
    field_simp
    ring
  have hcont : ContinuousOn g (Set.Icc 0 T) := fun s hs =>
    (hgd s hs).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hgd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  simp only [hg, h0, mul_zero, add_zero] at hconst
  have hE : Real.exp (3 * α T) = Real.exp (3 * a0) - 3 * T := by linarith
  have hlt : T < tStar a0 := by
    have := Real.exp_pos (3 * α T)
    unfold tStar
    linarith
  refine ⟨hE, hlt, ?_⟩
  unfold alphaSol
  rw [← hE, Real.log_exp]
  ring

/-- Zeitpunkt, an dem a = eps erreicht wird. -/
theorem scale_eq_eps_iff (a0 t eps : ℝ) (ht : t < tStar a0) (heps : 0 < eps) :
    Real.exp (alphaSol a0 t) = eps ↔ t = tStar a0 - eps ^ 3 / 3 := by
  have hcube : Real.exp (alphaSol a0 t) ^ 3 = Real.exp (3 * a0) - 3 * t := by
    rw [← Real.exp_nat_mul, ← exp_three_alphaSol a0 t ht]
    norm_num
  unfold tStar
  constructor
  · intro h
    rw [h] at hcube
    linarith
  · intro h
    have hy : Real.exp (alphaSol a0 t) ^ 3 = eps ^ 3 := by
      rw [hcube, h]
      ring
    exact (pow_left_injective₀ (Real.exp_pos _).le heps.le (by norm_num : (3 : ℕ) ≠ 0)) hy

theorem t_eps_lt (a0 eps : ℝ) (heps : 0 < eps) : tStar a0 - eps ^ 3 / 3 < tStar a0 := by
  have : 0 < eps ^ 3 := by positivity
  linarith

theorem eps_value : ((5 : ℝ) / 100) ^ 3 / 3 = 1 / 24000 := by norm_num

theorem eps_value_not_old : ((5 : ℝ) / 100) ^ 3 / 3 ≠ 25 / 1000000 := by norm_num

/-- Überlineares Wachstum von exp(-3 alpha) gegenüber 1 + |alpha|. -/
theorem tendsto_superlinear :
    Tendsto (fun α : ℝ => Real.exp (-3 * α) / (1 + |α|)) atBot atTop := by
  refine tendsto_atTop_mono' atBot ?_ tendsto_neg_atBot_atTop
  filter_upwards [eventually_le_atBot (0 : ℝ)] with α hα
  have habs : |α| = -α := abs_of_nonpos hα
  rw [habs, le_div_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (-3 * α)
  have h2 : (-3 * α) ^ 2 / 2 ≤ Real.exp (-3 * α) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -3 * α by linarith)
    nlinarith
  nlinarith

/-- Das Führungsfeld der Uhrrichtung verletzt jede lineare Wachstumsschranke. -/
theorem guidance_violates_linear_growth (β σ C : ℝ) (hβ : 0 < β) (hσ : 0 < σ)
    (S : ℝ → ℝ) (hS : ∀ α, σ ≤ |S α|) :
    ∀ᶠ α in atBot, C * (1 + |α|) < |(-β) * Real.exp (-3 * α) * S α| := by
  have hk : 0 < β * σ := mul_pos hβ hσ
  have ht := tendsto_superlinear.eventually_gt_atTop (C / (β * σ))
  filter_upwards [ht] with α hα
  have hden : 0 < 1 + |α| := by positivity
  rw [div_lt_div_iff₀ hk hden] at hα
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _)]
  have hE := Real.exp_pos (-3 * α)
  have : β * Real.exp (-3 * α) * σ ≤ β * Real.exp (-3 * α) * |S α| :=
    mul_le_mul_of_nonneg_left (hS α) (by positivity)
  nlinarith

end SuperlinearerKollaps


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
