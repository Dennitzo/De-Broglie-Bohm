import Lean
import Mathlib
/-
Beweis: Gauß-Endschranken der geglätteten Modensumme
Kapitel: 23
Baut auf: Quantenfeld/Moden/Halbmenge
Aussage: Für l > 0 und f(x) = exp(-l^2 x^2) gilt: jede Teilsumme der Gaußgewichte oberhalb von K (K natürliche Zahl) ist durch das Integral von f über (K, unendlich) beschränkt, also 2 sum_{n > K} f(n) <= 2 Integral_K^unendlich f = (sqrt pi/l) erfc(lK); für K = 0 ist 2 Integral_0^unendlich f = sqrt pi/l und daher sum_{n in Z} f(n) = 1 + 2 sum_{n >= 1} f(n) <= 1 + sqrt pi/l; ferner ist 1/omega_n <= 1/m für omega_n = sqrt(|n|^2 + m^2) mit m > 0.
-/



namespace GaussEndschranken

open Real MeasureTheory Finset

noncomputable section

def f (l x : ℝ) : ℝ := Real.exp (-(l ^ 2) * x ^ 2)

theorem f_nonneg (l x : ℝ) : 0 ≤ f l x := (Real.exp_pos _).le

theorem f_antitone (l : ℝ) (K : ℝ) (hK : 0 ≤ K) (b : ℝ) : AntitoneOn (f l) (Set.Icc K b) := by
  intro x hx y hy hxy
  unfold f
  apply Real.exp_le_exp.mpr
  have h1 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_trans hK hx.1) hxy 2
  have h2 : 0 ≤ l ^ 2 := sq_nonneg l
  nlinarith

theorem f_integrable (l : ℝ) (hl : 0 < l) : Integrable (f l) := by
  have h := integrable_exp_neg_mul_sq (b := l ^ 2) (by positivity)
  have e : f l = fun x : ℝ => Real.exp (-(l ^ 2) * x ^ 2) := rfl
  rw [e]
  exact h

/-- Endliche Endsummen liegen unter dem Endintegral. -/
theorem partial_tail_le (l : ℝ) (hl : 0 < l) (K N : ℕ) :
    ∑ i ∈ range N, f l ((K : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤ ∫ x in Set.Ioi (K : ℝ), f l x := by
  have h1 := (f_antitone l K (Nat.cast_nonneg K) ((K : ℝ) + N)).sum_le_integral
  have h2 : ∫ x in (K : ℝ)..(K : ℝ) + N, f l x ≤ ∫ x in Set.Ioi (K : ℝ), f l x := by
    rw [intervalIntegral.integral_of_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]
    apply setIntegral_mono_set (f_integrable l hl).integrableOn
    · exact Filter.Eventually.of_forall (fun x => f_nonneg l x)
    · exact Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self
  exact h1.trans h2

/-- Unendliche Endsumme: 2 sum_{n > K} f(n) <= 2 Integral_K^unendlich f. -/
theorem tail_le (l : ℝ) (hl : 0 < l) (K : ℕ) :
    2 * ∑' i : ℕ, f l ((K : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤ 2 * ∫ x in Set.Ioi (K : ℝ), f l x := by
  have h := Real.tsum_le_of_sum_range_le (fun i => f_nonneg l _) (partial_tail_le l hl K)
  linarith

theorem half_line_integral (l : ℝ) (hl : 0 < l) :
    2 * ∫ x in Set.Ioi (0 : ℝ), f l x = Real.sqrt Real.pi / l := by
  have h := integral_gaussian_Ioi (l ^ 2)
  unfold f
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hl.le]
  ring

/-- Volle Gittersumme: 1 + 2 sum_{n >= 1} f(n) <= 1 + sqrt pi/l. -/
theorem full_sum_le (l : ℝ) (hl : 0 < l) :
    1 + 2 * ∑' i : ℕ, f l ((i + 1 : ℕ) : ℝ) ≤ 1 + Real.sqrt Real.pi / l := by
  have h := tail_le l hl 0
  rw [← half_line_integral l hl]
  simp only [Nat.cast_zero, zero_add] at h
  linarith

/-- Der Nullterm ist f(0) = 1. -/
theorem f_zero (l : ℝ) : f l 0 = 1 := by simp [f]

/-- 1/omega_n <= 1/m für omega_n = sqrt(k + m^2) mit k >= 0, m > 0. -/
theorem inv_omega_le (k m : ℝ) (hk : 0 ≤ k) (hm : 0 < m) :
    1 / Real.sqrt (k + m ^ 2) ≤ 1 / m := by
  apply one_div_le_one_div_of_le hm
  rw [Real.le_sqrt hm.le (by positivity)]
  linarith

end

end GaussEndschranken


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
