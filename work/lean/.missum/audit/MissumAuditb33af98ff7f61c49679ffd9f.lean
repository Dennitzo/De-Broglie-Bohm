import Lean
import Mathlib
/-
Beweis: Lokales Bounce-Minimum und Gleichgewichtsbarrieren eines überlinearen Feldes
Kapitel: 17
Baut auf: Bounce/Bahnfortsetzung/Reflexion; Konsistenz/Vollstaendigkeit/SuperlinearerKollaps
Aussage: Gilt längs einer Bahn alpha' = H in einer Umgebung von t_b mit H(t_b) = 0 und H'(t_b) > 0, so hat alpha und damit a = exp(alpha) bei t_b ein lokales Minimum mit a >= a(t_b) > 0 nahe t_b; für das Feld f(z) = z^2 sin^2 z sind alle k pi Gleichgewichte, f verletzt jede lineare Wachstumsschranke, und jede auf [0,T] differenzierbare Lösung von z' = f(z) mit Start in (k pi, (k+1) pi) bleibt in diesem Intervall (allgemein: eine C^1-Gleichung kann eine Nullstelle des Feldes nicht in endlicher Zeit erreichen).
-/



open Set Filter Topology

namespace BounceUmkehrBarriere

/-- Lokales Minimum am Umkehrpunkt: alpha' = H, H(t_b) = 0, H'(t_b) > 0. -/
theorem bounce_local_min (α H : ℝ → ℝ) (tb h' : ℝ)
    (hα : ∀ᶠ t in 𝓝 tb, HasDerivAt α (H t) t)
    (hH0 : H tb = 0) (hH : HasDerivAt H h' tb) (hpos : 0 < h') :
    IsLocalMin α tb := by
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (by rw [hH.deriv]; exact hpos) hH0
  have hderiv : ∀ᶠ t in 𝓝 tb, deriv α t = H t := hα.mono fun t ht => ht.deriv
  refine isLocalMin_of_deriv (hα.self_of_nhds.continuousAt)
    (nhdsWithin_le_nhds (hα.mono fun t ht => ht.differentiableAt)) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hsign.and hderiv), self_mem_nhdsWithin]
      with t ⟨hs, hd⟩ ht
    rw [hd]
    have hneg : SignType.sign (t - tb) = -1 := sign_neg (by simp only [mem_Iio] at ht; linarith)
    rw [hneg] at hs
    exact (sign_eq_neg_one_iff.mp hs).le
  · filter_upwards [nhdsWithin_le_nhds (hsign.and hderiv), self_mem_nhdsWithin]
      with t ⟨hs, hd⟩ ht
    rw [hd]
    have hp : SignType.sign (t - tb) = 1 := sign_pos (by simp only [mem_Ioi] at ht; linarith)
    rw [hp] at hs
    exact (sign_eq_one_iff.mp hs).le

/-- Der Skalenfaktor hat dort ein lokales Minimum mit positivem Wert. -/
theorem bounce_scale_min (α H : ℝ → ℝ) (tb h' : ℝ)
    (hα : ∀ᶠ t in 𝓝 tb, HasDerivAt α (H t) t)
    (hH0 : H tb = 0) (hH : HasDerivAt H h' tb) (hpos : 0 < h') :
    0 < Real.exp (α tb) ∧ ∀ᶠ t in 𝓝 tb, Real.exp (α tb) ≤ Real.exp (α t) := by
  refine ⟨Real.exp_pos _, ?_⟩
  filter_upwards [bounce_local_min α H tb h' hα hH0 hH hpos] with t ht
  exact Real.exp_le_exp.mpr ht

/-- Eine C^1-Gleichung erreicht eine Nullstelle des Feldes nicht von unten. -/
theorem upper_barrier (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (b T : ℝ) (hb : f b = 0)
    (z : ℝ → ℝ) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (f (z t)) t) (h0 : z 0 < b) :
    ∀ t ∈ Icc 0 T, z t < b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hbt⟩ := hcon
  have hcont : ContinuousOn z (Icc 0 T) := fun s hs =>
    (hz s hs).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc 0 T ∩ z ⁻¹' Ici b with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hSn : S.Nonempty := ⟨t, ht, hbt⟩
  have ht1 : sInf S ∈ S := hSc.csInf_mem hSn hSb
  set t1 := sInf S with ht1def
  have h0t1 : 0 ≤ t1 := ht1.1.1
  have hcont1 : ContinuousOn z (Icc 0 t1) := hcont.mono (Icc_subset_Icc_right ht1.1.2)
  obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc h0t1 hcont1
    (show b ∈ Icc (z 0) (z t1) from ⟨h0.le, ht1.2⟩)
  have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans ht1.1.2⟩, by simp [hzc]⟩
  have hct : t1 ≤ c := csInf_le hSb hcS
  have hzt1 : z t1 = b := by rw [← le_antisymm hc.2 hct, hzc]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
  set R : ℝ := M + |b| with hR
  obtain ⟨K, hK⟩ := (hf.contDiffOn (s := Icc (-R) R)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hzs : ∀ s ∈ Icc 0 t1, z s ∈ Icc (-R) R := by
    intro s hs
    have := hM s hs
    rw [Real.norm_eq_abs, abs_le] at this
    have hb0 := abs_nonneg b
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hbR : b ∈ Icc (-R) R := by
    have := abs_le.mp (le_refl |b|)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, h0t1⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => Icc (-R) R)
    (K := K) (f := z) (g := fun _ => b) (a := 0) (b := t1)
    (fun _ _ => hK) hcont1
    (fun s hs => (hz s ⟨hs.1.le, hs.2.trans ht1.1.2⟩).hasDerivWithinAt)
    (fun s hs => hzs s ⟨hs.1.le, hs.2⟩) continuousOn_const
    (fun s _ => by
      show HasDerivWithinAt (fun _ => b) (f b) (Iic s) s
      rw [hb]; exact hasDerivWithinAt_const _ _ _)
    (fun _ _ => hbR) hzt1
  have := heq ⟨le_rfl, h0t1⟩
  simp only at this
  linarith

/-- Eine C^1-Gleichung erreicht eine Nullstelle des Feldes nicht von oben. -/
theorem lower_barrier (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (c T : ℝ) (hc : f c = 0)
    (z : ℝ → ℝ) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (f (z t)) t) (h0 : c < z 0) :
    ∀ t ∈ Icc 0 T, c < z t := by
  have hg : ContDiff ℝ 1 (fun x => -f (-x)) := (hf.comp contDiff_neg).neg
  have hw : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => -z s) (-f (-(-z t))) t := by
    intro t ht
    rw [neg_neg]
    exact (hz t ht).neg
  have key := upper_barrier (fun x => -f (-x)) hg (-c) T (by simp [hc]) (fun s => -z s) hw
    (by linarith)
  intro t ht
  have := key t ht
  linarith

/-- Das Gegenbeispielfeld f(z) = z^2 sin^2 z. -/
noncomputable def fz (z : ℝ) : ℝ := z ^ 2 * Real.sin z ^ 2

theorem fz_contDiff : ContDiff ℝ 1 fz := by
  unfold fz
  fun_prop

theorem fz_nonneg (z : ℝ) : 0 ≤ fz z := by
  unfold fz
  positivity

theorem fz_equilibria (k : ℤ) : fz (k * Real.pi) = 0 := by
  simp [fz, Real.sin_int_mul_pi]

/-- f verletzt jede lineare Wachstumsschranke. -/
theorem fz_superlinear (C : ℝ) : ∃ z : ℝ, C * (1 + |z|) < fz z := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  set z : ℝ := Real.pi / 2 + N * (2 * Real.pi) with hz
  have hsin : Real.sin z = 1 := by
    rw [hz, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hpi := Real.pi_gt_three
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzN : (N : ℝ) < z := by rw [hz]; nlinarith
  have hz1 : C + 1 < z := by
    have : (N : ℝ) + 1 < z := by rw [hz]; nlinarith
    linarith [le_max_left C 0]
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_right C 0) (hN.trans hzN)
  refine ⟨z, ?_⟩
  rw [fz, hsin, abs_of_pos hz0]
  nlinarith [mul_pos (sub_pos.mpr hz1) hz0]

/-- Bahnen mit Start zwischen benachbarten Gleichgewichten bleiben dort. -/
theorem fz_confined (k : ℤ) (T : ℝ) (z : ℝ → ℝ)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (fz (z t)) t)
    (h0 : z 0 ∈ Ioo (k * Real.pi) ((k + 1) * Real.pi)) :
    ∀ t ∈ Icc 0 T, z t ∈ Ioo (k * Real.pi) ((k + 1) * Real.pi) := by
  intro t ht
  have hup : fz ((k + 1) * Real.pi) = 0 := by
    have := fz_equilibria (k + 1)
    simpa using this
  exact ⟨lower_barrier fz fz_contDiff _ T (fz_equilibria k) z hz h0.1 t ht,
    upper_barrier fz fz_contDiff _ T hup z hz h0.2 t ht⟩

end BounceUmkehrBarriere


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
