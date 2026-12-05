import Lean
import Mathlib
/-
Beweis: A-priori-Schranke und Skalenfaktorgrenzen unter linearem Wachstum
Kapitel: 17
Baut auf: Konsistenz/Vollstaendigkeit/GlobalExistenceBarrier; NFelder/Fuehrung/GuidedFlowPicard
Aussage: Ist V ein Vektorfeld auf einem normierten Raum mit linearem Wachstum |V(q)| <= C(1 + |q|), C > 0, und löst gamma auf [-T,T] die Gleichung gamma' = V(gamma), so gilt |gamma(t)| <= (1 + |gamma(0)|) exp(C|t|) - 1 auf [-T,T], die Bahn bleibt in einer abgeschlossenen (im endlichdimensionalen Fall kompakten) Kugel, und für jede Koordinate alpha mit |alpha(q)| <= |q| (etwa die erste euklidische Komponente) gilt exp(-B_T) <= a(t) = exp(alpha(gamma(t))) <= exp(B_T) mit B_T = (1 + |gamma(0)|) exp(CT) - 1; die Gegenkontrolle a(t) = exp(t) ist für jedes endliche t positiv, hat aber endliches Integral über (-unendlich, 0]; das lineare Vergleichsmodell q' = k q hat die Lösung q_0 exp(kt) unterhalb der Grönwall-Schranke, und für q_0 = 2, k = 0,7, T = 100 gilt 5,0 * 10^30 < 2 exp(70) < 5,1 * 10^30.
-/



open Set MeasureTheory

namespace FortsetzungsSchranke

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Grönwall-Schranke als geschlossener Ausdruck. -/
theorem gronwall_closed (δ C x : ℝ) (hC : 0 < C) :
    gronwallBound δ C C x = (1 + δ) * Real.exp (C * x) - 1 := by
  rw [gronwallBound_of_K_ne_0 hC.ne']
  field_simp
  ring

/-- Vorwärtsschranke (b) auf [0,T]. -/
theorem forward_bound (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ (1 + ‖γ 0‖) * Real.exp (C * t) - 1 := by
  intro t ht
  have hcont : ContinuousOn γ (Icc 0 T) := fun s hs =>
    (hγ s hs).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun s => V (γ s))
    (δ := ‖γ 0‖) (K := C) (ε := C) hcont
    (fun s hs => (hγ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
    (fun s _ => by have := hV (γ s); linarith) t ht
  rw [sub_zero, gronwall_closed _ _ _ hC] at h
  exact h

/-- Rückwärtsschranke auf [-T,0] durch Zeitspiegelung. -/
theorem backward_bound (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc (-T) 0, HasDerivAt γ (V (γ t)) t) :
    ∀ t ∈ Icc (-T) 0, ‖γ t‖ ≤ (1 + ‖γ 0‖) * Real.exp (C * (-t)) - 1 := by
  intro t ht
  set η : ℝ → E := fun s => γ (-s) with hη
  have hηd : ∀ s ∈ Icc 0 T, HasDerivAt η ((-1 : ℝ) • V (γ (-s))) s := by
    intro s hs
    have hs' : -s ∈ Icc (-T) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (hγ (-s) hs').scomp s (hasDerivAt_neg s)
  have hcont : ContinuousOn η (Icc 0 T) := fun s hs =>
    (hηd s hs).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f' := fun s => (-1 : ℝ) • V (γ (-s)))
    (δ := ‖η 0‖) (K := C) (ε := C) hcont
    (fun s hs => (hηd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
    (fun s _ => by
      have := hV (γ (-s))
      simp only [hη, neg_smul, one_smul, norm_neg]
      linarith) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [sub_zero, gronwall_closed _ _ _ hC] at h
  simpa [hη] using h

/-- Beidseitige a-priori-Schranke (b) auf [-T,T]. -/
theorem two_sided_bound (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivAt γ (V (γ t)) t) :
    ∀ t ∈ Icc (-T) T, ‖γ t‖ ≤ (1 + ‖γ 0‖) * Real.exp (C * |t|) - 1 := by
  intro t ht
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    exact forward_bound V C T hC hV γ
      (fun s hs => hγ s ⟨by linarith [hs.1, ht.2, h0], hs.2⟩) t ⟨h0, ht.2⟩
  · rw [abs_of_nonpos h0]
    exact backward_bound V C T hC hV γ
      (fun s hs => hγ s ⟨hs.1, by linarith [hs.2, ht.1, h0]⟩) t ⟨ht.1, h0⟩

/-- Die Schranke wächst monoton in |t|; Radius der Kugel auf [-T,T]. -/
theorem bound_mono (δ C t T : ℝ) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (ht : |t| ≤ T) :
    (1 + δ) * Real.exp (C * |t|) - 1 ≤ (1 + δ) * Real.exp (C * T) - 1 := by
  have : Real.exp (C * |t|) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hC)
  nlinarith

/-- Die Bahn bleibt auf [-T,T] in der abgeschlossenen Kugel vom Radius B_T. -/
theorem stays_in_ball (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivAt γ (V (γ t)) t) :
    ∀ t ∈ Icc (-T) T,
      γ t ∈ Metric.closedBall (0 : E) ((1 + ‖γ 0‖) * Real.exp (C * T) - 1) := by
  intro t ht
  rw [mem_closedBall_zero_iff]
  exact (two_sided_bound V C T hC hV γ hγ t ht).trans
    (bound_mono _ _ _ _ (norm_nonneg _) hC.le (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))

/-- Im endlichdimensionalen Fall liegt die Bahn in einem Kompaktum. -/
theorem image_in_compact [ProperSpace E] (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivAt γ (V (γ t)) t) :
    ∃ K : Set E, IsCompact K ∧ ∀ t ∈ Icc (-T) T, γ t ∈ K :=
  ⟨_, isCompact_closedBall _ _, stays_in_ball V C T hC hV γ hγ⟩

/-- Skalenfaktorgrenzen (c): exp(-B_T) <= a(t) <= exp(B_T) und 0 < a(t). -/
theorem scale_bounds (V : E → E) (C T : ℝ) (hC : 0 < C)
    (hV : ∀ q, ‖V q‖ ≤ C * (1 + ‖q‖)) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivAt γ (V (γ t)) t)
    (α : E → ℝ) (hα : ∀ q, |α q| ≤ ‖q‖) :
    ∀ t ∈ Icc (-T) T,
      0 < Real.exp (α (γ t)) ∧
      Real.exp (-((1 + ‖γ 0‖) * Real.exp (C * T) - 1)) ≤ Real.exp (α (γ t)) ∧
      Real.exp (α (γ t)) ≤ Real.exp ((1 + ‖γ 0‖) * Real.exp (C * T) - 1) := by
  intro t ht
  have hb := stays_in_ball V C T hC hV γ hγ t ht
  rw [mem_closedBall_zero_iff] at hb
  have h1 := (hα (γ t)).trans hb
  rw [abs_le] at h1
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr h1.1, Real.exp_le_exp.mpr h1.2⟩

/-- Die erste euklidische Komponente erfüllt |q_0| <= |q|. -/
theorem euclid_coord_le (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    |q 0| ≤ ‖q‖ := by
  have := PiLp.norm_apply_le q 0
  rwa [Real.norm_eq_abs] at this

/-- Gegenkontrolle: a(t) = exp(t) ist positiv, aber die vergangene Länge ist endlich. -/
theorem counter_control :
    (∀ t : ℝ, 0 < Real.exp t) ∧ ∫ t in Iic (0 : ℝ), Real.exp t = 1 := by
  refine ⟨Real.exp_pos, ?_⟩
  rw [integral_exp_Iic, Real.exp_zero]

/-- Lineares Vergleichsmodell q' = k q: Lösung q0 exp(kt) und Grönwall-Schranke. -/
theorem linear_model (q0 k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    HasDerivAt (fun s => q0 * Real.exp (k * s)) (k * (q0 * Real.exp (k * t))) t ∧
      q0 * Real.exp (k * t) ≤ (1 + q0) * Real.exp (k * t) - 1 := by
  constructor
  · have h := ((hasDerivAt_id t).const_mul k).exp.const_mul q0
    convert h using 1
    simp only [id, mul_one]
    ring
  · have : 1 ≤ Real.exp (k * t) := Real.one_le_exp (mul_nonneg hk ht)
    nlinarith

/-- Wert des linearen Vergleichsmodells mit q(0) = 2, k = 0,7 bei T = 100. -/
theorem linear_model_value :
    (5 : ℝ) * 10 ^ 30 < 2 * Real.exp ((7 / 10) * 100) ∧
      2 * Real.exp ((7 / 10) * 100) < (51 / 10 : ℝ) * 10 ^ 30 := by
  have he : Real.exp ((7 / 10) * 100) = Real.exp 1 ^ 70 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h1 : (2.7182818283 : ℝ) ^ 70 < Real.exp 1 ^ 70 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have h2 : Real.exp 1 ^ 70 < (2.7182818286 : ℝ) ^ 70 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  constructor
  · have : (5 : ℝ) * 10 ^ 30 < 2 * (2.7182818283 : ℝ) ^ 70 := by norm_num
    linarith
  · have : 2 * (2.7182818286 : ℝ) ^ 70 < (51 / 10 : ℝ) * 10 ^ 30 := by norm_num
    linarith

end FortsetzungsSchranke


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
