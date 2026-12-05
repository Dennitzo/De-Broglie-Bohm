import Lean
import Mathlib
/-
Beweis: Kausalitätslemma der Führung v = J/ρ unter positiver Skalierung
Kapitel: 16
Baut auf: Relativistisch/Dirac/DiracKausalitaet
Aussage: Ist J ein zukunftskausaler Viererstrom in der Signatur (-,+,+,+), also -J_0^2 + J_1^2 + J_2^2 + J_3^2 ≤ 0 und J_0 > 0, so ist für jedes c > 0 auch cJ zukunftskausal mit Norm c^2 mal der Norm von J, insbesondere die Führung v = J/ρ für jede strikt positive Dichte ρ, und ihr räumlicher Betrag ist dann durch v_0 beschränkt (|v_i| ≤ v_0); für ρ < 0 kehrt sich die Zeitorientierung um, die Positivität ist also nötig; Zahlenkontrolle: J = (2; 0,5; 0,5; 1) hat die Norm -2,5, die Skalierung 0,3 ergibt v = (0,6; 0,15; 0,15; 0,3) mit Norm -0,225.
-/



namespace KausalitaetsLemma

/-- Minkowski-Quadrat in der Signatur (-,+,+,+). -/
def mnorm (J : Fin 4 → ℝ) : ℝ := -(J 0) ^ 2 + (J 1) ^ 2 + (J 2) ^ 2 + (J 3) ^ 2

/-- Zukunftskausal: nichtpositives Minkowski-Quadrat und positive Zeitkomponente. -/
def futureCausal (J : Fin 4 → ℝ) : Prop := mnorm J ≤ 0 ∧ 0 < J 0

theorem mnorm_smul (c : ℝ) (J : Fin 4 → ℝ) : mnorm (c • J) = c ^ 2 * mnorm J := by
  simp only [mnorm, Pi.smul_apply, smul_eq_mul]
  ring

/-- Positive Skalierung erhält die Zukunftskausalität. -/
theorem smul_futureCausal (c : ℝ) (hc : 0 < c) (J : Fin 4 → ℝ) (hJ : futureCausal J) :
    futureCausal (c • J) := by
  refine ⟨?_, ?_⟩
  · rw [mnorm_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hJ.1
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc hJ.2

/-- Lemma: Bei strikt positiver Dichte ist die Führung v = J/ρ zukunftskausal. -/
theorem guidance_causal (ρ : ℝ) (hρ : 0 < ρ) (J : Fin 4 → ℝ) (hJ : futureCausal J) :
    futureCausal (ρ⁻¹ • J) ∧ mnorm (ρ⁻¹ • J) = mnorm J / ρ ^ 2 := by
  refine ⟨smul_futureCausal ρ⁻¹ (inv_pos.mpr hρ) J hJ, ?_⟩
  rw [mnorm_smul, inv_pow, inv_mul_eq_div]

/-- Kausalität begrenzt die räumlichen Komponenten durch die Zeitkomponente. -/
theorem spatial_bound (v : Fin 4 → ℝ) (hv : futureCausal v) (i : Fin 4) (hi : i ≠ 0) :
    |v i| ≤ v 0 := by
  obtain ⟨h1, h2⟩ := hv
  unfold mnorm at h1
  have h1' : (v 1) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2' : (v 2) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
  have h3' : (v 3) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have key : (v i) ^ 2 ≤ (v 0) ^ 2 := by
    fin_cases i
    · exact absurd rfl hi
    · exact h1'
    · exact h2'
    · exact h3'
  exact abs_le_of_sq_le_sq' key h2.le |>.elim (fun a b => abs_le.mpr ⟨a, b⟩)

/-- Ohne positive Dichte geht die Zeitorientierung verloren. -/
theorem negative_density_flips (ρ : ℝ) (hρ : ρ < 0) (J : Fin 4 → ℝ) (hJ : futureCausal J) :
    ¬ futureCausal (ρ⁻¹ • J) := by
  intro h
  have h2 := h.2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have : ρ⁻¹ * J 0 < 0 := mul_neg_of_neg_of_pos (inv_lt_zero.mpr hρ) hJ.2
  linarith

/-- Zahlenkontrolle U2. -/
theorem control_values :
    mnorm ![2, 0.5, 0.5, 1] = -2.5 ∧ (0.3 : ℝ) • (![2, 0.5, 0.5, 1] : Fin 4 → ℝ)
      = ![0.6, 0.15, 0.15, 0.3] ∧ mnorm ![0.6, 0.15, 0.15, 0.3] = -0.225 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mnorm]
    norm_num
  · funext i
    fin_cases i <;> simp <;> norm_num
  · simp only [mnorm]
    norm_num

end KausalitaetsLemma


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
