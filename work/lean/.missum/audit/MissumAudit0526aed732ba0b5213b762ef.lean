import Lean
import Mathlib
/-
Beweis: Quantenpotential, Hamilton-Jacobi-Kompensation und Gegenproben der konstruierten Endlichfeld-Instanz
Kapitel: 9
Baut auf: NFelder/Konfiguration/KonfigurationsMetrikN; NFelder/Bounce/MultiFieldBounceJets; NFelder/Bounce/FiniteFieldCompensation; GeometrieFeld/FLRW/PotentialPolar
Aussage: Für die Gauß-Amplitude R = r_*exp(-Σ_{I≥2}(φ^I)^2/(2σ^2)) gilt R_{φ^Iφ^I} = -R/σ^2 bei φ^I = 0; erfüllt R bei q_b = (x,0,…,0) mit R ≠ 0, ħ ≠ 0, β > 0 den Realteil (ħ^2/2)[(R_αα - RS_α^2/ħ^2) + γR_α - Σ_I(R_{II} - RS_I^2/ħ^2)] + (e^{6x}/β)𝒰(0)R = 0 der Normalform mit R_α = 0, S_α = 0, S_1 = p_*, S_I = 0 (I ≥ 2), R_{11} = 0 und R_{II} = -R/σ^2 (I ≥ 2), so ist R_αα/R = -p_*^2/ħ^2 - (n-1)/σ^2 - 2e^{6x}𝒰(0)/(βħ^2), das Quantenpotential -(ħ^2/2)[M^{αα}(R_αα + γR_α)/R + ΣM^{φφ}R_{II}/R] ist -(1/2)βe^{-3x}p_*^2 - e^{3x}𝒰(0), und der Hamilton-Jacobi-Constraint verschwindet bei q_b für jedes 𝒰(0); die Gauß-Amplitude hat das Infimum 0, |φ| ist bei 0 nicht differenzierbar, (φ)^2 schon; bei umgekehrter Modulation ∂_αS = +ηφ^1 ist Ḣ(q_b) = -β^2e^{-6x}ηp_* < 0, und im Kontrollmodell ist -N(0 + κ) = -0,12441 ≠ 0 für N = 0,4147, κ = 0,3.
-/



open Real Filter Topology

namespace EndlichfeldQuantenpotential

noncomputable section

/-! 1. Gauß-Amplitude. -/

/-- Ableitung der Gauß-Amplitude r·exp(-f²/(2σ²)). -/
theorem gauss_deriv (r σ f : ℝ) :
    HasDerivAt (fun y => r * Real.exp (-(y ^ 2) / (2 * σ ^ 2)))
      (r * Real.exp (-(f ^ 2) / (2 * σ ^ 2)) * (-(2 * f) / (2 * σ ^ 2))) f := by
  have h2 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * f)) f := by
    simpa using (hasDerivAt_pow 2 f).neg
  have h := ((h2.div_const (2 * σ ^ 2)).exp).const_mul r
  convert h using 1
  ring

/-- Zweite Ableitung bei 0: R_φφ(0) = -r/σ² = -R(0)/σ². -/
theorem gauss_second_at_zero (r σ : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun y => r * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) * (-(2 * y) / (2 * σ ^ 2)))
      (-(r / σ ^ 2)) 0 := by
  have h1 := gauss_deriv r σ 0
  have h2 : HasDerivAt (fun y : ℝ => -(2 * y) / (2 * σ ^ 2)) (-(2 * 1) / (2 * σ ^ 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).neg).div_const (2 * σ ^ 2)
  have h := h1.mul h2
  convert h using 1
  field_simp
  simp

/-- Das Infimum der Gauß-Amplitude über den Feldraum ist 0: r e^{-(mσ)²/(2σ²)} → 0. -/
theorem gauss_inf_zero (r σ : ℝ) (hσ : σ ≠ 0) :
    Tendsto (fun m : ℕ => r * Real.exp (-(((m : ℝ) * σ) ^ 2) / (2 * σ ^ 2))) atTop (𝓝 0) := by
  have hval : ∀ m : ℕ, r * Real.exp (-(((m : ℝ) * σ) ^ 2) / (2 * σ ^ 2))
      = r * Real.exp (-((m : ℝ) ^ 2 / 2)) := by
    intro m
    congr 2
    field_simp
  simp_rw [hval]
  have hm : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / 2) atTop atTop := by
    apply Tendsto.atTop_div_const (by norm_num)
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have := h.const_mul r
  simpa using this

/-! 2. Realteil der Normalform und Quantenpotential am Bouncepunkt. -/

/-- Aus dem Realteil der Normalform bei q_b folgt R_αα/R. Die Feldindizes sind Fin (m+1),
Index 0 ist die Uhr φ¹, die m = n-1 weiteren tragen die Gauß-Amplitude. -/
theorem raa_over_r (m : ℕ) (β x ħ σ γ p U0 R Raa : ℝ) (RII SI : Fin (m + 1) → ℝ)
    (hβ : 0 < β) (hħ : ħ ≠ 0) (hR : R ≠ 0) (hσ : σ ≠ 0)
    (h1 : RII 0 = 0) (hS1 : SI 0 = p) (hI : ∀ J : Fin m, RII J.succ = -(R / σ ^ 2))
    (hSI : ∀ J : Fin m, SI J.succ = 0)
    (hreal : ħ ^ 2 / 2 * ((Raa - R * 0 ^ 2 / ħ ^ 2) + γ * 0
        - ∑ I, (RII I - R * SI I ^ 2 / ħ ^ 2)) + Real.exp (6 * x) / β * U0 * R = 0) :
    Raa / R = -(p ^ 2 / ħ ^ 2) - (m : ℝ) / σ ^ 2 - 2 * Real.exp (6 * x) * U0 / (β * ħ ^ 2) := by
  rw [Fin.sum_univ_succ, h1, hS1] at hreal
  simp only [hI, hSI] at hreal
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hreal
  field_simp
  field_simp at hreal
  linear_combination hreal

/-- **Quantenpotential am Bouncepunkt**: -(ħ²/2)[M^{αα}(R_αα + γR_α)/R + Σ M^{φφ}R_II/R]
mit R_α = 0 ist -(1/2)βe^{-3x}p² - e^{3x}𝒰(0); die Glieder ∓(n-1)/σ² heben sich. -/
theorem quantum_potential_at_bounce (m : ℕ) (β x ħ σ γ p U0 R Raa : ℝ) (RII : Fin (m + 1) → ℝ)
    (hβ : 0 < β) (hħ : ħ ≠ 0) (hR : R ≠ 0) (hσ : σ ≠ 0)
    (h1 : RII 0 = 0) (hI : ∀ J : Fin m, RII J.succ = -(R / σ ^ 2))
    (hRaa : Raa / R = -(p ^ 2 / ħ ^ 2) - (m : ℝ) / σ ^ 2 - 2 * Real.exp (6 * x) * U0 / (β * ħ ^ 2)) :
    -(ħ ^ 2 / 2) * ((-(β * Real.exp (-3 * x))) * (Raa + γ * 0) / R
        + ∑ I, (β * Real.exp (-3 * x)) * RII I / R)
      = -(1 / 2) * β * Real.exp (-3 * x) * p ^ 2 - Real.exp (3 * x) * U0 := by
  rw [Fin.sum_univ_succ, h1]
  simp only [hI]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA : (-(β * Real.exp (-3 * x))) * (Raa + γ * 0) / R = -(β * Real.exp (-3 * x)) * (Raa / R) := by
    ring
  rw [hA, hRaa]
  have h6 : Real.exp (6 * x) = Real.exp (3 * x) * Real.exp (3 * x) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-3 * x) = (Real.exp (3 * x))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h6, hinv]
  field_simp
  ring

/-- **Hamilton-Jacobi-Constraint bei q_b**: ½M^{AB}S_AS_B + e^{3x}𝒰(0) + Q_M = 0 für jedes 𝒰(0). -/
theorem hj_at_bounce (m : ℕ) (β x ħ σ γ p U0 R Raa : ℝ) (RII : Fin (m + 1) → ℝ)
    (hβ : 0 < β) (hħ : ħ ≠ 0) (hR : R ≠ 0) (hσ : σ ≠ 0)
    (h1 : RII 0 = 0) (hI : ∀ J : Fin m, RII J.succ = -(R / σ ^ 2))
    (hRaa : Raa / R = -(p ^ 2 / ħ ^ 2) - (m : ℝ) / σ ^ 2 - 2 * Real.exp (6 * x) * U0 / (β * ħ ^ 2)) :
    (1 / 2) * (β * Real.exp (-3 * x)) * (-(0 : ℝ) ^ 2 + p ^ 2) + Real.exp (3 * x) * U0
      + (-(ħ ^ 2 / 2) * ((-(β * Real.exp (-3 * x))) * (Raa + γ * 0) / R
        + ∑ I, (β * Real.exp (-3 * x)) * RII I / R)) = 0 := by
  rw [quantum_potential_at_bounce m β x ħ σ γ p U0 R Raa RII hβ hħ hR hσ h1 hI hRaa]
  ring

/-- Zweifeldfall mit 𝒰(0) = 0: R_αα/R = -p²/ħ² - 1/σ² und Q_M(q_b) = -(1/2)βe^{-3x}p². -/
theorem two_field_case (β x ħ σ γ p R Raa : ℝ) (RII SI : Fin 2 → ℝ)
    (hβ : 0 < β) (hħ : ħ ≠ 0) (hR : R ≠ 0) (hσ : σ ≠ 0)
    (h1 : RII 0 = 0) (hS1 : SI 0 = p) (h2 : RII 1 = -(R / σ ^ 2)) (hS2 : SI 1 = 0)
    (hreal : ħ ^ 2 / 2 * ((Raa - R * 0 ^ 2 / ħ ^ 2) + γ * 0
        - ∑ I, (RII I - R * SI I ^ 2 / ħ ^ 2)) + Real.exp (6 * x) / β * 0 * R = 0) :
    Raa / R = -(p ^ 2 / ħ ^ 2) - 1 / σ ^ 2 ∧
      -(ħ ^ 2 / 2) * ((-(β * Real.exp (-3 * x))) * (Raa + γ * 0) / R
        + ∑ I, (β * Real.exp (-3 * x)) * RII I / R)
        = -(1 / 2) * β * Real.exp (-3 * x) * p ^ 2 := by
  have hI : ∀ J : Fin 1, RII J.succ = -(R / σ ^ 2) := by
    intro J; rw [Fin.fin_one_eq_zero J]; exact h2
  have hSI : ∀ J : Fin 1, SI J.succ = 0 := by
    intro J; rw [Fin.fin_one_eq_zero J]; exact hS2
  have hRaa := raa_over_r 1 β x ħ σ γ p 0 R Raa RII SI hβ hħ hR hσ h1 hS1 hI hSI hreal
  refine ⟨by rw [hRaa]; simp, ?_⟩
  rw [quantum_potential_at_bounce 1 β x ħ σ γ p 0 R Raa RII hβ hħ hR hσ h1 hI hRaa]
  ring

/-! 3. Gegenproben. -/

/-- Gegenprüfung (v): |φ| hat bei 0 eine Ecke, (φ)² ist dort differenzierbar mit Ableitung 0. -/
theorem corner_vs_square :
    ¬ DifferentiableAt ℝ (fun y : ℝ => |y|) 0 ∧ HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
  refine ⟨not_differentiableAt_abs_zero, ?_⟩
  have h := hasDerivAt_pow 2 (0 : ℝ)
  simpa using h

/-- Gegenrechnung (ii): bei umgekehrter Modulation ∂_αS = +ηφ¹ ist V^α = -βe^{-3α}ηφ¹,
seine φ¹-Ableitung -βe^{-3x}η, und Ḣ(q_b) = -β²e^{-6x}ηp < 0 (Maximum statt Bounce). -/
theorem reversed_modulation (β x η p : ℝ) (hβ : 0 < β) (hηp : 0 < η * p) :
    HasDerivAt (fun f => -(β * Real.exp (-3 * x)) * (η * f)) (-(β * Real.exp (-3 * x)) * η) 0 ∧
      (-(β * Real.exp (-3 * x)) * η) * (β * Real.exp (-3 * x) * p)
        = -(β ^ 2 * Real.exp (-6 * x) * η * p) ∧
      -(β ^ 2 * Real.exp (-6 * x) * η * p) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id (0 : ℝ)).const_mul η).const_mul (-(β * Real.exp (-3 * x)))
    convert h using 1
    simp
  · have e2 : Real.exp (-3 * x) * Real.exp (-3 * x) = Real.exp (-6 * x) := by
      rw [← Real.exp_add]; ring_nf
    calc (-(β * Real.exp (-3 * x)) * η) * (β * Real.exp (-3 * x) * p)
        = -(β ^ 2 * (Real.exp (-3 * x) * Real.exp (-3 * x)) * η * p) := by ring
      _ = -(β ^ 2 * Real.exp (-6 * x) * η * p) := by rw [e2]
  · have : 0 < β ^ 2 * Real.exp (-6 * x) * (η * p) := by positivity
    linarith [show β ^ 2 * Real.exp (-6 * x) * η * p = β ^ 2 * Real.exp (-6 * x) * (η * p) by ring]

/-- Gegenrechnung (iv): volle gegen verkürzte Impulsentwicklung im Kontrollmodell. -/
theorem momentum_control :
    -(0.4147 : ℝ) * (0 + 0.3) = -0.12441 ∧ -(0.4147 : ℝ) * 0 = 0 ∧ (-0.12441 : ℝ) - 0 ≠ 0 := by
  norm_num

end

end EndlichfeldQuantenpotential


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
