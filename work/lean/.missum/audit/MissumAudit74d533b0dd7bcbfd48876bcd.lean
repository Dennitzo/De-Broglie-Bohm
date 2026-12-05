import Lean
import Mathlib
/-
Beweis: Neumann-Reihe im Banachraum, Restschranken und Knotenfreiheit der Fortsetzung
Kapitel: 12
Baut auf: Bounce/DuhamelRauteNeumann
Aussage: Ist E ein vollständiger normierter Raum, T ein stetiger linearer Operator mit der Schranke |T y| <= B |y| (B >= 0) und |lam| B < 1, so besitzt die Integralgleichung x = x_0 + lam T x genau eine Lösung x, und mit c = |lam| B gilt |x - x_0| <= c/(1-c) |x_0| sowie |x - x_0 - lam T x_0| <= c^2/(1-c) |x_0|; ist ferner 0 < rho <= M und c < rho/(2M+rho), so ist rho/(2M+rho) < 1, c < 1, c/(1-c) M < rho/2 und 2M + rho >= 3 rho, und aus |psi_0| >= rho und |psi - psi_0| < rho/2 folgt |psi| > rho/2.
-/



namespace NeumannBanach

section Neumann
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Potenzabschätzung der Iterierten. -/
theorem iter_bound (A : E →L[ℝ] E) {c : ℝ} (hA : ∀ y, ‖A y‖ ≤ c * ‖y‖) (hc : 0 ≤ c)
    (x₀ : E) (k : ℕ) : ‖(A^[k]) x₀‖ ≤ c ^ k * ‖x₀‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖A (A^[n] x₀)‖ ≤ c * ‖A^[n] x₀‖ := hA _
      _ ≤ c * (c ^ n * ‖x₀‖) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (n + 1) * ‖x₀‖ := by ring

/-- Neumann-Reihe: Existenz, Eindeutigkeit, voller Rest und Rest nach zwei Gliedern. -/
theorem neumann [CompleteSpace E] (T : E →L[ℝ] E) {B lam : ℝ} (hT : ∀ y, ‖T y‖ ≤ B * ‖y‖)
    (hB : 0 ≤ B) (hc : |lam| * B < 1) (x₀ : E) :
    ∃ x : E, x = x₀ + lam • T x ∧
      ‖x - x₀‖ ≤ |lam| * B / (1 - |lam| * B) * ‖x₀‖ ∧
      ‖x - x₀ - lam • T x₀‖ ≤ (|lam| * B) ^ 2 / (1 - |lam| * B) * ‖x₀‖ ∧
      ∀ y : E, y = x₀ + lam • T y → y = x := by
  set c := |lam| * B with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) hB
  set A : E →L[ℝ] E := lam • T with hAdef
  have hA : ∀ y, ‖A y‖ ≤ c * ‖y‖ := by
    intro y
    simp only [hAdef, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
    calc |lam| * ‖T y‖ ≤ |lam| * (B * ‖y‖) := mul_le_mul_of_nonneg_left (hT y) (abs_nonneg _)
      _ = c * ‖y‖ := by rw [hcdef]; ring
  set u : ℕ → E := fun k => A^[k] x₀ with hudef
  have hub := iter_bound A hA hc0 x₀
  have hgeo : HasSum (fun k : ℕ => c ^ k * ‖x₀‖) ((1 - c)⁻¹ * ‖x₀‖) :=
    (hasSum_geometric_of_lt_one hc0 hc).mul_right _
  have hsum : Summable u := Summable.of_norm_bounded hgeo.summable hub
  set x := ∑' k, u k with hxdef
  have hx : HasSum u x := hsum.hasSum
  have hsucc : ∀ k, u (k + 1) = A (u k) := fun k => by
    simp only [hudef]; rw [Function.iterate_succ_apply']
  have h1 : HasSum (fun k => u (k + 1)) (x - u 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hx
    simpa using this
  have h2 : HasSum (fun k => u (k + 1)) (A x) := by
    have := A.hasSum hx
    simpa [hsucc] using this
  have hfix : x - x₀ = A x := by
    have := h1.unique h2
    simpa [hudef] using this
  have hfix' : x = x₀ + lam • T x := by
    rw [← sub_eq_iff_eq_add', hfix]; rfl
  have hcontr : ∀ z : E, z = A z → z = 0 := by
    intro z hz
    have h := hA z
    rw [← hz] at h
    have : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
    exact norm_le_zero_iff.mp this
  refine ⟨x, hfix', ?_, ?_, ?_⟩
  · have hs : HasSum (fun k => c ^ (k + 1) * ‖x₀‖) (c / (1 - c) * ‖x₀‖) := by
      have := ((hasSum_geometric_of_lt_one hc0 hc).mul_left c).mul_right ‖x₀‖
      convert this using 1
      funext k; ring
    rw [show x - x₀ = x - u 0 by simp [hudef]]
    rw [← h1.tsum_eq]
    exact tsum_of_norm_bounded hs (fun k => hub (k + 1))
  · have h3 : HasSum (fun k => u (k + 2)) (x - (u 0 + u 1)) := by
      have := (hasSum_nat_add_iff' 2).mpr hx
      simpa [Finset.sum_range_succ] using this
    have hs : HasSum (fun k => c ^ (k + 2) * ‖x₀‖) (c ^ 2 / (1 - c) * ‖x₀‖) := by
      have := ((hasSum_geometric_of_lt_one hc0 hc).mul_left (c ^ 2)).mul_right ‖x₀‖
      convert this using 1
      funext k; ring
    have e : x - x₀ - lam • T x₀ = x - (u 0 + u 1) := by
      simp [hudef, hAdef]; abel
    rw [e, ← h3.tsum_eq]
    exact tsum_of_norm_bounded hs (fun k => hub (k + 2))
  · intro y hy
    have hy' : y - x₀ = A y := by
      simp only [hAdef, ContinuousLinearMap.smul_apply]; exact sub_eq_iff_eq_add'.mpr hy
    have : y - x = A (y - x) := by
      rw [map_sub, ← hy', ← hfix]; abel
    exact sub_eq_zero.mp (hcontr _ this)

end Neumann

/-- Schwelle der Knotenfreiheit und Wohldefiniertheit von lambda_1. -/
theorem knotenfrei_schwelle {ρ M c : ℝ} (hρ : 0 < ρ) (hM : ρ ≤ M)
    (hc : c < ρ / (2 * M + ρ)) :
    ρ / (2 * M + ρ) < 1 ∧ c < 1 ∧ c / (1 - c) * M < ρ / 2 ∧ 3 * ρ ≤ 2 * M + ρ := by
  have hpos : 0 < 2 * M + ρ := by linarith
  have hlt : ρ / (2 * M + ρ) < 1 := by rw [div_lt_one hpos]; linarith
  have hc1 : c < 1 := lt_trans hc hlt
  refine ⟨hlt, hc1, ?_, by linarith⟩
  rw [lt_div_iff₀ hpos] at hc
  have h1c : 0 < 1 - c := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1c]
  nlinarith

/-- Untere Schranke der Amplitude: |psi| > rho/2. -/
theorem untere_schranke {ψ ψ₀ : ℂ} {ρ : ℝ} (h0 : ρ ≤ ‖ψ₀‖) (hd : ‖ψ - ψ₀‖ < ρ / 2) :
    ρ / 2 < ‖ψ‖ := by
  have := norm_sub_norm_le ψ₀ ψ
  rw [norm_sub_rev] at this
  linarith

end NeumannBanach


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
