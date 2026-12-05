import Lean
import Mathlib
/-
Beweis: Polarzerlegung des Potentialconstraints, zwei Quantenpotentiale und Maßstrom
Kapitel: 8
Baut auf: GeometrieFeld/FLRW/PotentialConstraint; GeometrieFeld/Quantenstruktur/KonfigurationsPolarzerlegung
Aussage: Für Ψ = R e^{iS/ħ} mit ħ ≠ 0, R ≠ 0 und β > 0 sind die zweiten Ableitungen entlang der Koordinatenlinien Ψ_AA = (R_AA + 2(i/ħ)R_AS_A + (i/ħ)RS_AA - RS_A^2/ħ^2)e^{iS/ħ}; mit μ = e^{3α}/β und M^{αα} = -βe^{-3α}, M^{φφ} = βe^{-3α} ist ∂_A(μM^{AB}∂_BR) = -(R_αα - R_φφ), das Quantenpotential des vollen Constraints Q_M = -(ħ^2/(2μR))∂_A(μM^{AB}∂_BR) ist gleich βe^{-3α}Q_C mit Q_C = (ħ^2/(2R))(R_αα - R_φφ), die Maßstromkomponenten sind 𝒥^α = μR^2M^{αα}S_α = -R^2S_α und 𝒥^φ = +R^2S_φ, und die Normalform (ħ^2/2)(Ψ_αα - Ψ_φφ) + (e^{6α}/β)𝒰Ψ = 0 ist genau dann erfüllt, wenn die Hamilton-Jacobi-Gleichung (βe^{-3α}/2)(-S_α^2 + S_φ^2) + e^{3α}𝒰 + Q_M = 0 und die Kontinuitätsgleichung -∂_α(R^2S_α) + ∂_φ(R^2S_φ) = 0 gelten.
-/



/-!
Polarzerlegung im Potentialmodell (Abschnitt 8.1)

Partielle Ableitungen werden entlang der Koordinatenlinien als Ableitungen von
Funktionen einer Variablen behandelt (die jeweils andere Koordinate festgehalten).
-/

namespace PotentialPolar

open Complex

noncomputable section

/-- Maßdichte `μ = e^{3α}/β`. -/
def mu (β α : ℝ) : ℝ := Real.exp (3 * α) / β

/-- `M^{αα} = -βe^{-3α}`. -/
def Maa (β α : ℝ) : ℝ := -(β * Real.exp (-3 * α))

/-- `M^{φφ} = βe^{-3α}`. -/
def Mpp (β α : ℝ) : ℝ := β * Real.exp (-3 * α)

lemma exp_pair (α : ℝ) : Real.exp (3 * α) * Real.exp (-3 * α) = 1 := by
  rw [← Real.exp_add]
  simp

/-- `μM^{αα} = -1`. -/
theorem mu_Maa (β α : ℝ) (hβ : β ≠ 0) : mu β α * Maa β α = -1 := by
  unfold mu Maa
  have h := exp_pair α
  field_simp
  linear_combination β * h

/-- `μM^{φφ} = +1`. -/
theorem mu_Mpp (β α : ℝ) (hβ : β ≠ 0) : mu β α * Mpp β α = 1 := by
  unfold mu Mpp
  have h := exp_pair α
  field_simp
  linear_combination β * h

/-- Die Phase `e^{iS/ħ}` als Funktion einer Koordinate. -/
def phase (ħ : ℝ) (S : ℝ → ℝ) (y : ℝ) : ℂ := cexp (I * (S y : ℂ) / (ħ : ℂ))

theorem phase_hasDerivAt (ħ : ℝ) (S : ℝ → ℝ) (t dS : ℝ) (hS : HasDerivAt S dS t) :
    HasDerivAt (phase ħ S) (I / (ħ : ℂ) * (dS : ℂ) * phase ħ S t) t := by
  have h := ((hS.ofReal_comp).const_mul (I / (ħ : ℂ))).cexp
  unfold phase
  convert h using 1
  · funext y
    simp only [Function.comp]
    ring_nf
  · simp only [Function.comp]
    ring_nf

/-- Erste Ableitung von `Ψ = R e^{iS/ħ}` entlang einer Koordinatenlinie. -/
theorem psi_first (ħ : ℝ) (R S : ℝ → ℝ) (t dR dS : ℝ)
    (hR : HasDerivAt R dR t) (hS : HasDerivAt S dS t) :
    HasDerivAt (fun y => (R y : ℂ) * phase ħ S y)
      (((dR : ℂ) + I / (ħ : ℂ) * (R t : ℂ) * (dS : ℂ)) * phase ħ S t) t := by
  have h := hR.ofReal_comp.mul (phase_hasDerivAt ħ S t dS hS)
  convert h using 1
  ring

/-- **Zweite Ableitung in Polarform.** Ist `dRf` die Ableitungsfunktion von `R` und `dSf`
die von `S` entlang der Linie, so hat `(R' + (i/ħ)RS')e^{iS/ħ}` die Ableitung
`(R'' + 2(i/ħ)R'S' + (i/ħ)RS'' - RS'^2/ħ^2)e^{iS/ħ}`. -/
theorem psi_second (ħ : ℝ) (hħ : ħ ≠ 0) (R S dRf dSf : ℝ → ℝ) (t ddR ddS : ℝ)
    (hR : HasDerivAt R (dRf t) t) (hS : HasDerivAt S (dSf t) t)
    (hR1 : HasDerivAt dRf ddR t) (hS1 : HasDerivAt dSf ddS t) :
    HasDerivAt (fun y => ((dRf y : ℂ) + I / (ħ : ℂ) * (R y : ℂ) * (dSf y : ℂ)) * phase ħ S y)
      (((ddR : ℂ) + 2 * (I / (ħ : ℂ)) * (dRf t : ℂ) * (dSf t : ℂ)
          + I / (ħ : ℂ) * (R t : ℂ) * (ddS : ℂ)
          - (R t : ℂ) * (dSf t : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * phase ħ S t) t := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have h := ((hR1.ofReal_comp).add (((hR.ofReal_comp).const_mul (I / (ħ : ℂ))).mul
    (hS1.ofReal_comp))).mul (phase_hasDerivAt ħ S t (dSf t) hS)
  convert h using 1
  · funext y
    simp only [Function.comp]
    ring
  · simp only [Function.comp]
    field_simp
    linear_combination (-(↑ħ : ℂ) * (↑(R t) : ℂ) * (↑(dSf t) : ℂ) ^ 2 * phase ħ S t) * I_sq

/-- **Divergenz der Amplitude.** Ist `gα` die α-Ableitung von `R` (bei festem φ) mit
Ableitung `R_αα` und `gφ` die φ-Ableitung mit Ableitung `R_φφ`, so gilt
`∂_α(μM^{αα}∂_αR) = -R_αα` und `∂_φ(μM^{φφ}∂_φR) = R_φφ`, also
`∂_A(μM^{AB}∂_BR) = -(R_αα - R_φφ)` ohne erste Ableitungen. -/
theorem amplitude_divergence (β : ℝ) (hβ : β ≠ 0) (α φ : ℝ) (gα gφ : ℝ → ℝ) (Raa Rpp : ℝ)
    (hα : HasDerivAt gα Raa α) (hφ : HasDerivAt gφ Rpp φ) :
    HasDerivAt (fun y => mu β y * Maa β y * gα y) (-Raa) α ∧
    HasDerivAt (fun y => mu β α * Mpp β α * gφ y) Rpp φ := by
  constructor
  · have hf : (fun y => mu β y * Maa β y * gα y) = fun y => -gα y := by
      funext y
      rw [mu_Maa β y hβ]
      ring
    rw [hf]
    exact hα.neg
  · rw [mu_Mpp β α hβ]
    simpa using hφ

/-- Quantenpotential des vollen Constraints,
`Q_M = -(ħ^2/(2μR))∂_A(μM^{AB}∂_BR)` mit `∂_A(μM^{AB}∂_BR) = -R_αα + R_φφ`. -/
def QM (ħ β α R Raa Rpp : ℝ) : ℝ := -(ħ ^ 2 / (2 * mu β α * R)) * (-Raa + Rpp)

/-- Skaliertes Quantenpotential der Normalform, `Q_C = (ħ^2/(2R))(R_αα - R_φφ)`. -/
def QC (ħ R Raa Rpp : ℝ) : ℝ := ħ ^ 2 / (2 * R) * (Raa - Rpp)

/-- **Zwei Gewichte.** `Q_M = βe^{-3α}Q_C`. -/
theorem QM_eq_QC (ħ β α R Raa Rpp : ℝ) (hβ : β ≠ 0) (hR : R ≠ 0) :
    QM ħ β α R Raa Rpp = β * Real.exp (-3 * α) * QC ħ R Raa Rpp := by
  unfold QM QC mu
  have h := exp_pair α
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  field_simp
  linear_combination (ħ ^ 2 * β * (Raa - Rpp)) * h

/-- **Maßstromkomponenten.** `𝒥^α = μR^2M^{αα}S_α = -R^2S_α`, `𝒥^φ = μR^2M^{φφ}S_φ = R^2S_φ`. -/
theorem current_components (β α R Sa Sp : ℝ) (hβ : β ≠ 0) :
    mu β α * R ^ 2 * Maa β α * Sa = -(R ^ 2 * Sa) ∧
    mu β α * R ^ 2 * Mpp β α * Sp = R ^ 2 * Sp := by
  constructor
  · have h := mu_Maa β α hβ
    linear_combination R ^ 2 * Sa * h
  · have h := mu_Mpp β α hβ
    linear_combination R ^ 2 * Sp * h

/-- Divergenz einer Stromkomponente entlang einer Linie:
`∂(R^2S') = 2RR'S' + R^2S''`. -/
theorem current_derivative (R dSf : ℝ → ℝ) (t dR ddS : ℝ)
    (hR : HasDerivAt R dR t) (hS : HasDerivAt dSf ddS t) :
    HasDerivAt (fun y => R y ^ 2 * dSf y) (2 * R t * dR * dSf t + R t ^ 2 * ddS) t := by
  convert (hR.pow 2).mul hS using 1
  simp
  ring

/-- **Polarzerlegung der Normalform.** Mit den Polarformen der zweiten Ableitungen aus
`psi_second` ist die Normalform `(ħ^2/2)(Ψ_αα - Ψ_φφ) + (e^{6α}/β)𝒰Ψ = 0` für `Ψ = Re`,
`e ≠ 0`, genau dann erfüllt, wenn die Hamilton-Jacobi-Gleichung
`(βe^{-3α}/2)(-S_α^2 + S_φ^2) + e^{3α}𝒰 + Q_M = 0` und die Kontinuitätsgleichung
`-(2RR_αS_α + R^2S_αα) + (2RR_φS_φ + R^2S_φφ) = 0` gelten. -/
theorem polar_normal_form (ħ β α Uc R Ra Rp Raa Rpp Sa Sp Saa Spp : ℝ) (e : ℂ)
    (hħ : ħ ≠ 0) (hβ : 0 < β) (hR : R ≠ 0) (he : e ≠ 0) :
    (((ħ ^ 2 / 2 : ℝ) : ℂ) *
        (((Raa : ℂ) + 2 * (I / (ħ : ℂ)) * (Ra : ℂ) * (Sa : ℂ) + I / (ħ : ℂ) * (R : ℂ) * (Saa : ℂ)
            - (R : ℂ) * (Sa : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * e
          - ((Rpp : ℂ) + 2 * (I / (ħ : ℂ)) * (Rp : ℂ) * (Sp : ℂ) + I / (ħ : ℂ) * (R : ℂ) * (Spp : ℂ)
            - (R : ℂ) * (Sp : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * e)
        + ((Real.exp (6 * α) / β * Uc : ℝ) : ℂ) * ((R : ℂ) * e) = 0)
      ↔ (β * Real.exp (-3 * α) / 2 * (-Sa ^ 2 + Sp ^ 2) + Real.exp (3 * α) * Uc
            + QM ħ β α R Raa Rpp = 0 ∧
         -(2 * R * Ra * Sa + R ^ 2 * Saa) + (2 * R * Rp * Sp + R ^ 2 * Spp) = 0) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hβ0 : β ≠ 0 := hβ.ne'
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  have hp := exp_pair α
  have h6 : Real.exp (6 * α) = Real.exp (3 * α) * Real.exp (3 * α) := by
    rw [← Real.exp_add]
    ring_nf
  set X : ℝ := ħ ^ 2 / 2 * (Raa - Rpp) - R / 2 * (Sa ^ 2 - Sp ^ 2)
    + Real.exp (6 * α) / β * Uc * R with hX
  set Y : ℝ := ħ / 2 * (2 * Ra * Sa + R * Saa - 2 * Rp * Sp - R * Spp) with hY
  have hexpr : ((ħ ^ 2 / 2 : ℝ) : ℂ) *
        (((Raa : ℂ) + 2 * (I / (ħ : ℂ)) * (Ra : ℂ) * (Sa : ℂ) + I / (ħ : ℂ) * (R : ℂ) * (Saa : ℂ)
            - (R : ℂ) * (Sa : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * e
          - ((Rpp : ℂ) + 2 * (I / (ħ : ℂ)) * (Rp : ℂ) * (Sp : ℂ) + I / (ħ : ℂ) * (R : ℂ) * (Spp : ℂ)
            - (R : ℂ) * (Sp : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * e)
        + ((Real.exp (6 * α) / β * Uc : ℝ) : ℂ) * ((R : ℂ) * e)
      = ((X : ℂ) + I * (Y : ℂ)) * e := by
    rw [hX, hY]
    push_cast
    field_simp
    ring
  rw [hexpr, mul_eq_zero, or_iff_left he]
  have hsplit : ((X : ℂ) + I * (Y : ℂ) = 0) ↔ (X = 0 ∧ Y = 0) := by
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      exact ⟨hre, him⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
  rw [hsplit]
  have hXiff : X = 0 ↔ β * Real.exp (-3 * α) / 2 * (-Sa ^ 2 + Sp ^ 2) + Real.exp (3 * α) * Uc
      + QM ħ β α R Raa Rpp = 0 := by
    have hrel : β * Real.exp (-3 * α) / 2 * (-Sa ^ 2 + Sp ^ 2) + Real.exp (3 * α) * Uc
        + QM ħ β α R Raa Rpp = β * Real.exp (-3 * α) / R * X := by
      rw [hX]
      unfold QM mu
      rw [h6]
      field_simp
      linear_combination (2 * ħ ^ 2 * β ^ 2 * (Raa - Rpp) - 2 * β ^ 2 * R ^ 2 * (Sa ^ 2 - Sp ^ 2)
        + 2 * β * R ^ 2 * Real.exp (3 * α) * Uc * 0) * 0
        + (-(2 * β * R ^ 2 * Uc) * Real.exp (3 * α) * Real.exp (3 * α) * Real.exp (-3 * α)
          * β + 2 * β ^ 2 * R ^ 2 * Uc * Real.exp (3 * α)) * 0
        + (2 * β ^ 2 * R ^ 2 * Uc * Real.exp (3 * α)) * (hp - hp)
    have hne : β * Real.exp (-3 * α) / R ≠ 0 := by positivity
    rw [hrel]
    constructor
    · intro h
      rw [h, mul_zero]
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hne
  have hYiff : Y = 0 ↔ -(2 * R * Ra * Sa + R ^ 2 * Saa) + (2 * R * Rp * Sp + R ^ 2 * Spp) = 0 := by
    have hrel : -(2 * R * Ra * Sa + R ^ 2 * Saa) + (2 * R * Rp * Sp + R ^ 2 * Spp)
        = -(2 * R / ħ) * Y := by
      rw [hY]
      field_simp
      ring
    have hne : -(2 * R / ħ) ≠ 0 := by
      have : 2 * R / ħ ≠ 0 := by positivity
      exact neg_ne_zero.mpr this
    rw [hrel]
    constructor
    · intro h
      rw [h, mul_zero]
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hne
  rw [hXiff, hYiff]

end

end PotentialPolar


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
