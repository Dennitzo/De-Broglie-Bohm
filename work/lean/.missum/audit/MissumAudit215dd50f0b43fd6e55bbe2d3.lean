import Lean
import Mathlib
/-
Beweis: Erste Korrekturen von Amplitude, Phase, Strom, Führung, Quantenpotential und Austauschterm
Kapitel: 12
Baut auf: keine
Aussage: Für Psi_lam = Psi_0 (1 + lam w) mit Psi_0 = R_0 e^(i S_0/hbar) haben R_lam = R_0 |1 + lam w| und S_lam - S_0 = hbar arg(1 + lam w) bei lam = 0 die Ableitungen R_0 Re w und hbar Im w; der Maßstrom mu R^2 M^(AB) S_B mit R = R_0(1+lam r), S_B = S_(0,B) + lam S_(1,B) hat die erste Korrektur mu R_0^2 M^(AB)(2 r S_(0,B) + S_(1,B)); die Führung N M^(AB)(S_(0,B) + lam S_(1,B)) ist exakt linear; für symmetrisches konstantes M ist die erste Korrektur von Q = -(hbar^2/2) Delta_M R/R gleich -(hbar^2/2)[Delta_M r + 2 M^(AB)(d_A R_0/R_0) d_B r] (die Terme Delta_M R_0 r heben sich); die erste Korrektur des Austauschterms -e^(-3 alpha) v Q_phi ist -e^(-3 alpha)(v_1 Q_(0,phi) + v_0 Q_(1,phi)), der Einzelterm genügt genau dann, wenn v_1 Q_(0,phi) = 0; entlang q_0 + lam q_1 kommt die Verschiebung alpha_1 Q_(0,alpha phi) + phi_1 Q_(0,phi phi) hinzu.
-/



namespace ErsteKorrekturen
noncomputable section

theorem log_deriv (w : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * w)) w 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * w) w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const w
    simpa using this.const_add 1
  have h2 := h1.clog_real (by simp)
  simpa using h2

theorem phase_deriv (w : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.arg (1 + (t : ℂ) * w)) w.im 0 := by
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (log_deriv w))
  simpa [Function.comp_def, Complex.log_im] using h

theorem amp_deriv (w : ℂ) :
    HasDerivAt (fun t : ℝ => ‖(1 : ℂ) + (t : ℂ) * w‖) w.re 0 := by
  have e : (fun t : ℝ => ‖(1 : ℂ) + (t : ℂ) * w‖) =
      fun t => Real.sqrt ((1 + t * w.re) ^ 2 + (t * w.im) ^ 2) := by
    funext t
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [e]
  have hf : HasDerivAt (fun t : ℝ => (1 + t * w.re) ^ 2 + (t * w.im) ^ 2)
      (2 * w.re) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add 1).pow 2
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const w.im).pow 2
    convert h1.add h2 using 1
    simp
  convert hf.sqrt (by simp) using 1
  simp

/-- Amplitude und Phase des fortgesetzten Zustands Psi_0 (1 + lam w): Ableitung bei lam = 0. -/
theorem amplitude_phase (R₀ ħ : ℝ) (w : ℂ) :
    HasDerivAt (fun t : ℝ => R₀ * ‖(1 : ℂ) + (t : ℂ) * w‖) (R₀ * w.re) 0 ∧
    HasDerivAt (fun t : ℝ => ħ * Complex.arg (1 + (t : ℂ) * w)) (ħ * w.im) 0 :=
  ⟨(amp_deriv w).const_mul R₀, (phase_deriv w).const_mul ħ⟩

/-- Maßstrom J^A = mu R^2 Summe_B M^{AB} S_B: erste Korrektur. -/
theorem strom_korrektur {n : ℕ} (μ R₀ r : ℝ) (M : Fin n → ℝ) (S₀ S₁ : Fin n → ℝ) :
    HasDerivAt
      (fun t : ℝ => μ * (R₀ * (1 + t * r)) ^ 2 * ∑ B, M B * (S₀ B + t * S₁ B))
      (μ * R₀ ^ 2 * ∑ B, M B * (2 * r * S₀ B + S₁ B)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => μ * (R₀ * (1 + t * r)) ^ 2) (μ * (2 * R₀ ^ 2 * r)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const r).const_add 1).const_mul R₀).pow 2
    convert this.const_mul μ using 1
    simp only [id, zero_mul, add_zero, mul_one, one_mul, Nat.cast_ofNat]
    ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ B, M B * (S₀ B + t * S₁ B)) (∑ B, M B * S₁ B) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      (fun B _ => (((hasDerivAt_id (0 : ℝ)).mul_const (S₁ B)).const_add (S₀ B)).const_mul (M B))
    convert this using 1
    simp
  convert h1.mul h2 using 1
  simp only [zero_mul, add_zero, mul_one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  ring

/-- Führung: exakt linear in lam, mit der inversen Metrik vor der Phasenkorrektur. -/
theorem fuehrung_korrektur {n : ℕ} (N : ℝ) (M : Fin n → ℝ) (S₀ S₁ : Fin n → ℝ) (t : ℝ) :
    N * ∑ B, M B * (S₀ B + t * S₁ B) = N * ∑ B, M B * S₀ B + t * (N * ∑ B, M B * S₁ B) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  ring

/-- Laplace der Amplitude R_0 (1 + lam r) nach Produktregel, mit Werten der Ableitungen. -/
def lapR {n : ℕ} (M : Fin n → Fin n → ℝ) (R₀ r : ℝ) (dR dr : Fin n → ℝ)
    (ddR ddr : Fin n → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ A, ∑ B, M A B * (ddR A B * (1 + t * r) + t * (dR A * dr B + dR B * dr A) + t * R₀ * ddr A B)

theorem lapR_linear {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : ∀ A B, M A B = M B A)
    (R₀ r : ℝ) (dR dr : Fin n → ℝ) (ddR ddr : Fin n → Fin n → ℝ) (t : ℝ) :
    lapR M R₀ r dR dr ddR ddr t = (∑ A, ∑ B, M A B * ddR A B)
      + t * ((∑ A, ∑ B, M A B * ddR A B) * r + 2 * (∑ A, ∑ B, M A B * dR A * dr B)
        + R₀ * ∑ A, ∑ B, M A B * ddr A B) := by
  have hsym : (∑ A, ∑ B, M A B * (dR B * dr A)) = ∑ A, ∑ B, M A B * dR A * dr B := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    apply Finset.sum_congr rfl; intro B _
    rw [hM]; ring
  have e1 : lapR M R₀ r dR dr ddR ddr t = (∑ A, ∑ B, M A B * ddR A B)
      + t * ((∑ A, ∑ B, M A B * ddR A B) * r + ((∑ A, ∑ B, M A B * dR A * dr B)
        + (∑ A, ∑ B, M A B * (dR B * dr A))) + R₀ * ∑ A, ∑ B, M A B * ddr A B) := by
    unfold lapR
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    apply Finset.sum_congr rfl; intro B _
    ring
  rw [e1, hsym]
  ring

/-- Quantenpotential erster Ordnung: Q_1 = -(hbar^2/2)[Delta r + 2 M (d ln R_0)(d r)]. -/
theorem quantenpotential_korrektur {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : ∀ A B, M A B = M B A)
    (ħ R₀ r : ℝ) (hR : R₀ ≠ 0) (dR dr : Fin n → ℝ) (ddR ddr : Fin n → Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => -(ħ ^ 2 / 2) * (lapR M R₀ r dR dr ddR ddr t / (R₀ * (1 + t * r))))
      (-(ħ ^ 2 / 2) * ((∑ A, ∑ B, M A B * ddr A B)
        + 2 * ∑ A, ∑ B, M A B * (dR A / R₀) * dr B)) 0 := by
  set L0 := ∑ A, ∑ B, M A B * ddR A B
  set C := ∑ A, ∑ B, M A B * dR A * dr B
  set L1 := ∑ A, ∑ B, M A B * ddr A B
  have e : (fun t : ℝ => lapR M R₀ r dR dr ddR ddr t) = fun t => L0 + t * (L0 * r + 2 * C + R₀ * L1) :=
    funext fun t => lapR_linear M hM R₀ r dR dr ddR ddr t
  have hN : HasDerivAt (fun t : ℝ => L0 + t * (L0 * r + 2 * C + R₀ * L1)) (L0 * r + 2 * C + R₀ * L1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L0 * r + 2 * C + R₀ * L1)).const_add L0
  have hD : HasDerivAt (fun t : ℝ => R₀ * (1 + t * r)) (R₀ * r) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).const_add 1).const_mul R₀
  have hq := (hN.div hD (by simpa using hR)).const_mul (-(ħ ^ 2 / 2))
  simp only [e]
  convert hq using 1
  have hC : (∑ A, ∑ B, M A B * (dR A / R₀) * dr B) = C / R₀ := by
    simp only [C, Finset.sum_div]
    apply Finset.sum_congr rfl; intro A _
    apply Finset.sum_congr rfl; intro B _
    ring
  rw [hC]
  field_simp
  ring

/-- Austauschterm E = -e^(-3 alpha) v Q_phi: erste Korrektur mit beiden Summanden. -/
theorem austausch_korrektur (α v₀ v₁ Q₀ Q₁ : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-3 * α) * (v₀ + t * v₁) * (Q₀ + t * Q₁))
      (-Real.exp (-3 * α) * (v₁ * Q₀ + v₀ * Q₁)) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add v₀).const_mul (-Real.exp (-3 * α))
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const Q₁).const_add Q₀
  convert h1.mul h2 using 1
  simp only [id, zero_mul, add_zero, one_mul]
  ring

/-- Der Einzelterm -e^(-3 alpha) v_0 Q_1 ist genau dann die volle Korrektur, wenn v_1 Q_0 = 0. -/
theorem einzelterm_unvollstaendig (α v₀ v₁ Q₀ Q₁ : ℝ) :
    -Real.exp (-3 * α) * (v₁ * Q₀ + v₀ * Q₁) = -Real.exp (-3 * α) * (v₀ * Q₁) ↔ v₁ * Q₀ = 0 := by
  have h := Real.exp_pos (-3 * α)
  constructor
  · intro hq
    have : Real.exp (-3 * α) * (v₁ * Q₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact h0
  · intro h0; rw [h0]; ring

/-- Verschiebung des Auswertungspunkts entlang veränderter Bahnen. -/
theorem bahnverschiebung (Q₀ Q₁ : ℝ × ℝ → ℝ) (q₀ q₁ : ℝ × ℝ) (L₀ : ℝ × ℝ →L[ℝ] ℝ)
    (h₀ : HasFDerivAt Q₀ L₀ q₀) (h₁ : DifferentiableAt ℝ Q₁ q₀) :
    HasDerivAt (fun t : ℝ => Q₀ (q₀ + t • q₁) + t * Q₁ (q₀ + t • q₁))
      (Q₁ q₀ + q₁.1 * L₀ (1, 0) + q₁.2 * L₀ (0, 1)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => q₀ + t • q₁) q₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q₁).const_add q₀
  have hA : HasDerivAt (fun t : ℝ => Q₀ (q₀ + t • q₁)) (L₀ q₁) 0 := by
    have h₀' : HasFDerivAt Q₀ L₀ (q₀ + (0 : ℝ) • q₁) := by rwa [zero_smul, add_zero]
    have := h₀'.comp_hasDerivAt (0 : ℝ) hγ
    simpa [Function.comp_def] using this
  have hB : HasDerivAt (fun t : ℝ => Q₁ (q₀ + t • q₁)) (fderiv ℝ Q₁ q₀ q₁) 0 := by
    have h₁' : HasFDerivAt Q₁ (fderiv ℝ Q₁ q₀) (q₀ + (0 : ℝ) • q₁) := by
      rw [zero_smul, add_zero]; exact h₁.hasFDerivAt
    have := h₁'.comp_hasDerivAt (0 : ℝ) hγ
    simpa [Function.comp_def] using this
  have hC := (hasDerivAt_id (0 : ℝ)).mul hB
  convert hA.add hC using 1
  have hq : q₁ = q₁.1 • ((1 : ℝ), (0 : ℝ)) + q₁.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_rhs => rw [hq]
  rw [map_add, map_smul, map_smul]
  simp
  ring

end
end ErsteKorrekturen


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
