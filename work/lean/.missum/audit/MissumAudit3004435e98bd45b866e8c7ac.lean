import Lean
import Mathlib
/-
Beweis: Stabile Positivität von Amplitude und Skalaruhrstrom, Flussverteilung und relationale Führung
Kapitel: 13
Baut auf: Bounce/Fortsetzung/ErsteKorrekturen; NFelder/Fluss/FlussformN
Aussage: Im Einfeldmodell ist mu_1 M^(phi phi) = 1 und mu_1 M^(alpha alpha) = -1, also J^phi = R^2 S_phi und J^alpha = -R^2 S_alpha; gilt auf einem Bereich K gleichmäßig R_0 >= r_min > 0, |r| <= M_1, |R_lam - R_0(1 + lam r)| <= C lam^2, J_0 >= j_min > 0, |J_lam - J_0 - lam J_1| <= C lam^2 mit J_1 = R_0^2(2 r S_(0,phi) + S_(1,phi)), R_0^2 <= rho_K, |S_(0,phi)| <= Sigma und |S_(1,phi)| <= hbar M_2, so ist |J_1| <= rho_K(2 M_1 Sigma + hbar M_2), R_lam >= r_min(1 - |lam| M_1) - C lam^2 (für |lam| M_1 <= 1), J_lam >= j_min - |lam| rho_K(2 M_1 Sigma + hbar M_2) - C lam^2, und es gibt lam_* > 0 mit R_lam > 0 und J_lam > 0 auf K für alle |lam| < lam_*; für eine auf [alpha_-, alpha_+] stetige positive Flussdichte ist nu = Integral J > 0 und p = J/nu positiv mit Integral 1; der relationale Anstieg ist d alpha/d phi = M^(alpha alpha) S_alpha/(M^(phi phi) S_phi) = J^alpha/J^phi = -S_alpha/S_phi, sobald S_phi ungleich 0.
-/



namespace PositivitaetStabil

/-! Maßfaktoren des Einfeldmodells -/

theorem mass_factors (β α : ℝ) (hβ : β ≠ 0) :
    (β⁻¹ * Real.exp (3 * α)) * (β * Real.exp (-3 * α)) = 1 ∧
      (β⁻¹ * Real.exp (3 * α)) * (-β * Real.exp (-3 * α)) = -1 := by
  have he : Real.exp (3 * α) * Real.exp (-3 * α) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · calc (β⁻¹ * Real.exp (3 * α)) * (β * Real.exp (-3 * α))
        = (β⁻¹ * β) * (Real.exp (3 * α) * Real.exp (-3 * α)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hβ, he, one_mul]
  · calc (β⁻¹ * Real.exp (3 * α)) * (-β * Real.exp (-3 * α))
        = -((β⁻¹ * β) * (Real.exp (3 * α) * Real.exp (-3 * α))) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hβ, he, one_mul]

/-- J^phi = mu_1 R^2 M^(phi phi) S_phi = R^2 S_phi und J^alpha = -R^2 S_alpha: kein zusätzlicher
Maßfaktor. -/
theorem clock_current (β α R Sa Sp : ℝ) (hβ : β ≠ 0) :
    (β⁻¹ * Real.exp (3 * α)) * R ^ 2 * (β * Real.exp (-3 * α)) * Sp = R ^ 2 * Sp ∧
      (β⁻¹ * Real.exp (3 * α)) * R ^ 2 * (-β * Real.exp (-3 * α)) * Sa = -(R ^ 2 * Sa) := by
  obtain ⟨h1, h2⟩ := mass_factors β α hβ
  constructor
  · calc (β⁻¹ * Real.exp (3 * α)) * R ^ 2 * (β * Real.exp (-3 * α)) * Sp
        = ((β⁻¹ * Real.exp (3 * α)) * (β * Real.exp (-3 * α))) * (R ^ 2 * Sp) := by ring
      _ = R ^ 2 * Sp := by rw [h1, one_mul]
  · calc (β⁻¹ * Real.exp (3 * α)) * R ^ 2 * (-β * Real.exp (-3 * α)) * Sa
        = ((β⁻¹ * Real.exp (3 * α)) * (-β * Real.exp (-3 * α))) * (R ^ 2 * Sa) := by ring
      _ = -(R ^ 2 * Sa) := by rw [h2]; ring

/-! Untere Schranken unter der Störung -/

/-- R_lam >= r_min(1 - |lam| M_1) - C lam^2. -/
theorem amplitude_lower (R0 Rl r rmin M1 C l : ℝ) (hr : 0 < rmin) (hR0 : rmin ≤ R0)
    (hrb : |r| ≤ M1) (hsmall : |l| * M1 ≤ 1) (hrest : |Rl - R0 * (1 + l * r)| ≤ C * l ^ 2) :
    rmin * (1 - |l| * M1) - C * l ^ 2 ≤ Rl := by
  have hlr : |l * r| ≤ |l| * M1 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hrb (abs_nonneg l)
  have h1 : 1 - |l| * M1 ≤ 1 + l * r := by
    have := neg_abs_le (l * r)
    linarith
  have h0 : 0 ≤ 1 - |l| * M1 := by linarith
  have h2 : rmin * (1 - |l| * M1) ≤ R0 * (1 + l * r) := by
    calc rmin * (1 - |l| * M1) ≤ R0 * (1 - |l| * M1) := mul_le_mul_of_nonneg_right hR0 h0
      _ ≤ R0 * (1 + l * r) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := (abs_le.mp hrest).1
  linarith

/-- |J_1| <= rho_K (2 M_1 Sigma + hbar M_2) für J_1 = R_0^2 (2 r S_(0,phi) + S_(1,phi)). -/
theorem first_current_bound (R0 r S0 S1 ρ M1 M2 Sg ħ : ℝ) (hρ : R0 ^ 2 ≤ ρ) (hrb : |r| ≤ M1)
    (hS0 : |S0| ≤ Sg) (hS1 : |S1| ≤ ħ * M2) :
    |R0 ^ 2 * (2 * r * S0 + S1)| ≤ ρ * (2 * M1 * Sg + ħ * M2) := by
  have hin : |2 * r * S0 + S1| ≤ 2 * M1 * Sg + ħ * M2 := by
    have h1 : |2 * r * S0| ≤ 2 * M1 * Sg := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul hrb hS0 (abs_nonneg _) (le_trans (abs_nonneg _) hrb)
      nlinarith
    calc |2 * r * S0 + S1| ≤ |2 * r * S0| + |S1| := abs_add_le _ _
      _ ≤ 2 * M1 * Sg + ħ * M2 := by linarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg R0)]
  exact mul_le_mul hρ hin (abs_nonneg _) (le_trans (sq_nonneg R0) hρ)

/-- Die Phasenkorrektur S_1 = hbar Im w hat d_phi S_1 = hbar d_phi Im w, also |S_(1,phi)| <= hbar M_2. -/
theorem phase_correction_bound (w : ℝ → ℂ) (d p ħ M2 : ℝ) (hħ : 0 ≤ ħ)
    (hw : HasDerivAt (fun q => (w q).im) d p) (hd : |d| ≤ M2) :
    HasDerivAt (fun q => ħ * (w q).im) (ħ * d) p ∧ |ħ * d| ≤ ħ * M2 := by
  refine ⟨hw.const_mul ħ, ?_⟩
  rw [abs_mul, abs_of_nonneg hħ]
  exact mul_le_mul_of_nonneg_left hd hħ

/-- J_lam >= j_min - |lam| K - C lam^2. -/
theorem current_lower (J0 J1 Jl jmin Kc C l : ℝ) (hJ0 : jmin ≤ J0) (hJ1 : |J1| ≤ Kc)
    (hrest : |Jl - (J0 + l * J1)| ≤ C * l ^ 2) :
    jmin - |l| * Kc - C * l ^ 2 ≤ Jl := by
  have h1 : |l * J1| ≤ |l| * Kc := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hJ1 (abs_nonneg l)
  have h2 := neg_abs_le (l * J1)
  have h3 := (abs_le.mp hrest).1
  linarith

/-- Zu a > 0, K >= 0, C >= 0 gibt es lam_* > 0 mit a - |lam| K - C lam^2 > 0 für |lam| < lam_*. -/
theorem exists_threshold (a K C : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ ls : ℝ, 0 < ls ∧ ∀ l : ℝ, |l| < ls → 0 < a - |l| * K - C * l ^ 2 := by
  refine ⟨min 1 (a / (K + C + 1)), lt_min one_pos (by positivity), ?_⟩
  intro l hl
  have hl1 : |l| < 1 := lt_of_lt_of_le hl (min_le_left _ _)
  have hl2 : |l| < a / (K + C + 1) := lt_of_lt_of_le hl (min_le_right _ _)
  have hpos : 0 < K + C + 1 := by linarith
  have hl3 : |l| * (K + C + 1) < a := by
    rwa [lt_div_iff₀ hpos] at hl2
  have hsq : l ^ 2 ≤ |l| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg l]
  have hCl : C * l ^ 2 ≤ C * |l| := mul_le_mul_of_nonneg_left hsq hC
  nlinarith [abs_nonneg l]

/-- Stabile Positivität auf K: R_lam > 0 und J^phi_lam > 0 für alle |lam| < lam_*. -/
theorem positivity_stable {ι : Type*} (K : Set ι) (R0 r J0 J1 : ι → ℝ) (Rl Jl : ℝ → ι → ℝ)
    (rmin jmin M1 Kc C : ℝ) (hr : 0 < rmin) (hj : 0 < jmin) (hM1 : 0 ≤ M1) (hKc : 0 ≤ Kc)
    (hC : 0 ≤ C)
    (hR0 : ∀ q ∈ K, rmin ≤ R0 q) (hrb : ∀ q ∈ K, |r q| ≤ M1)
    (hRrest : ∀ l, ∀ q ∈ K, |Rl l q - R0 q * (1 + l * r q)| ≤ C * l ^ 2)
    (hJ0 : ∀ q ∈ K, jmin ≤ J0 q) (hJ1 : ∀ q ∈ K, |J1 q| ≤ Kc)
    (hJrest : ∀ l, ∀ q ∈ K, |Jl l q - (J0 q + l * J1 q)| ≤ C * l ^ 2) :
    ∃ ls : ℝ, 0 < ls ∧ ∀ l : ℝ, |l| < ls → ∀ q ∈ K, 0 < Rl l q ∧ 0 < Jl l q := by
  obtain ⟨l1, hl1, h1⟩ := exists_threshold rmin (rmin * M1) C hr (by positivity) hC
  obtain ⟨l2, hl2, h2⟩ := exists_threshold jmin Kc C hj hKc hC
  have hl3 : 0 < 1 / (M1 + 1) := by positivity
  refine ⟨min (min l1 l2) (1 / (M1 + 1)), lt_min (lt_min hl1 hl2) hl3, ?_⟩
  intro l hl q hq
  have ha : |l| < l1 := lt_of_lt_of_le hl (le_trans (min_le_left _ _) (min_le_left _ _))
  have hb : |l| < l2 := lt_of_lt_of_le hl (le_trans (min_le_left _ _) (min_le_right _ _))
  have hc : |l| < 1 / (M1 + 1) := lt_of_lt_of_le hl (min_le_right _ _)
  have hsmall : |l| * M1 ≤ 1 := by
    have hpos : 0 < M1 + 1 := by linarith
    rw [lt_div_iff₀ hpos] at hc
    nlinarith [abs_nonneg l]
  constructor
  · have hA := amplitude_lower (R0 q) (Rl l q) (r q) rmin M1 C l hr (hR0 q hq) (hrb q hq) hsmall
      (hRrest l q hq)
    have := h1 l ha
    nlinarith
  · have hB := current_lower (J0 q) (J1 q) (Jl l q) jmin Kc C l (hJ0 q hq) (hJ1 q hq)
      (hJrest l q hq)
    have := h2 l hb
    linarith

/-! Flussverteilung auf der Stromröhre -/

/-- Für eine auf [alpha_-, alpha_+] stetige positive Flussdichte ist nu > 0 und p = J/nu eine
positive, normierte Verteilung. -/
theorem flux_distribution (J : ℝ → ℝ) (am ap : ℝ) (hlt : am < ap)
    (hc : ContinuousOn J (Set.Icc am ap)) (hpos : ∀ x ∈ Set.Icc am ap, 0 < J x) :
    0 < (∫ x in am..ap, J x) ∧ (∫ x in am..ap, J x / ∫ y in am..ap, J y) = 1 ∧
      ∀ x ∈ Set.Icc am ap, 0 < J x / ∫ y in am..ap, J y := by
  have hint : IntervalIntegrable J MeasureTheory.volume am ap :=
    (hc.mono (by rw [Set.uIcc_of_le hlt.le])).intervalIntegrable
  have hν : 0 < ∫ x in am..ap, J x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx => hpos x (Set.Ioo_subset_Icc_self hx)) hlt
  refine ⟨hν, ?_, fun x hx => div_pos (hpos x hx) hν⟩
  rw [intervalIntegral.integral_div]
  exact div_self hν.ne'

/-! Relationale Führung mit der Skalaruhr -/

/-- d alpha/d phi = M^(alpha alpha) S_alpha/(M^(phi phi) S_phi) = J^alpha/J^phi = -S_alpha/S_phi. -/
theorem relational_slope (μR2 Mpp Sa Sp : ℝ) (hμ : μR2 ≠ 0) (hM : Mpp ≠ 0) (hS : Sp ≠ 0) :
    (-Mpp * Sa) / (Mpp * Sp) = (μR2 * (-Mpp) * Sa) / (μR2 * Mpp * Sp) ∧
      (-Mpp * Sa) / (Mpp * Sp) = -Sa / Sp := by
  constructor
  · field_simp
  · field_simp

/-- Aus alpha = A o phi längs der Bahn folgt dA/d phi = alpha'/phi' (phi' ungleich 0); mit der
Führung alpha' = N M^(alpha alpha) S_alpha, phi' = N M^(phi phi) S_phi und M^(alpha alpha) =
-M^(phi phi) ergibt das -S_alpha/S_phi. -/
theorem relational_chain (al ph A : ℝ → ℝ) (t A' N Mpp Sa Sp : ℝ) (hN : N ≠ 0) (hM : Mpp ≠ 0)
    (hS : Sp ≠ 0) (hcomp : ∀ u, al u = A (ph u))
    (hA : HasDerivAt A A' (ph t)) (hph : HasDerivAt ph (N * Mpp * Sp) t)
    (hal : HasDerivAt al (N * (-Mpp) * Sa) t) :
    A' = -Sa / Sp := by
  have h1 : HasDerivAt al (A' * (N * Mpp * Sp)) t := by
    have := hA.comp t hph
    have hfun : al = A ∘ ph := funext hcomp
    rw [hfun]
    exact this
  have h2 := h1.unique hal
  field_simp
  have hNM : N * Mpp ≠ 0 := mul_ne_zero hN hM
  apply mul_left_cancel₀ hNM
  linear_combination h2

end PositivitaetStabil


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
