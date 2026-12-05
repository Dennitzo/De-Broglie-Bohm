import Lean
import Mathlib
/-
Beweis: Legendre-Transformation, Konfigurationsmetrik und Normalform des Constraints im Potentialmodell
Kapitel: 7
Baut auf: GeometrieFeld/FLRW/PotentialLagrange; GeometrieFeld/Quantenstruktur/KonfigurationsMassdichte; NFelder/GammaNMetricCoefficient
Aussage: Für L_cl = (e^{3α}/(2βN))(-α̇^2 + φ̇^2) - Ne^{3α}𝒰 mit β > 0 und N ≠ 0 sind p_α = -(e^{3α}/(βN))α̇ und p_φ = +(e^{3α}/(βN))φ̇ die partiellen Ableitungen nach den Geschwindigkeiten, aufgelöst α̇ = -βNe^{-3α}p_α und φ̇ = βNe^{-3α}p_φ; es gilt p_αα̇ + p_φφ̇ = 2L_kin und p_αα̇ + p_φφ̇ - L_cl = N𝒞 mit 𝒞 = (βe^{-3α}/2)(-p_α^2 + p_φ^2) + e^{3α}𝒰, und die Ableitung von L_cl nach N ist -𝒞; die inverse Konfigurationsmetrik M^{AB} = βe^{-3α}diag(-1,1) hat die Inverse M_{AB} = β^{-1}e^{3α}diag(-1,1), der kinetische Teil ist (1/2)M^{AB}p_Ap_B, die kinetische Lagrange-Funktion (1/(2N))M_{AB}q̇^Aq̇^B, det M_{AB} = -β^{-2}e^{6α} und μ = √|det M_{AB}| = β^{-1}e^{3α}; μM^{αα} = -1, μM^{φφ} = +1, μM^{αφ} = 0, daher ist ∂_A(μM^{AB}∂_BΨ) = -∂_α^2Ψ + ∂_φ^2Ψ ohne erste Ableitungen, und -(ħ^2/(2μ))(-Ψ_αα + Ψ_φφ) + e^{3α}𝒰Ψ = 0 ist äquivalent zur Normalform (ħ^2/2)(Ψ_αα - Ψ_φφ) + (e^{6α}/β)𝒰Ψ = 0; für U = 0 und Λ = 0 ist 𝒰 = 0, Constraint und Normalform werden potentialfrei, und die Impulse und damit die Führung α̇ = -βNe^{-3α}p_α hängen nicht vom Potential ab.
-/



/-!
Legendre-Transformation und Constraintoperator des Potentialmodells (Abschnitte 7.2 und 7.3)

Die Impulse werden als echte partielle Ableitungen (`HasDerivAt`) in den
Geschwindigkeiten bewiesen. Die Konfigurationsmetrik ist eine 2×2-Matrix in den
Koordinaten `(α, φ)`. Für den Operator werden die partiellen Ableitungen von
`Ψ` als Funktionen einer Variablen bei festgehaltener zweiter Variable
vorausgesetzt; die Rechnung zeigt, dass die Koeffizienten `μM^{AB}` konstant sind
und daher keine ersten Ableitungen entstehen.
-/

namespace PotentialConstraint

open Matrix

noncomputable section

/-- Kombinierte Potentialfunktion `𝒰(φ) = U(φ/√β) + Λ/κ`. -/
def calU (U : ℝ → ℝ) (β Λ κ φ : ℝ) : ℝ := U (φ / Real.sqrt β) + Λ / κ

/-- Die reduzierte Lagrange-Funktion des Potentialmodells. -/
def lagCl (β N α dα dφ Uc : ℝ) : ℝ :=
  Real.exp (3 * α) / (2 * β * N) * (-dα ^ 2 + dφ ^ 2) - N * Real.exp (3 * α) * Uc

/-- Ihr kinetischer Anteil. -/
def lagKin (β N α dα dφ : ℝ) : ℝ :=
  Real.exp (3 * α) / (2 * β * N) * (-dα ^ 2 + dφ ^ 2)

/-- Die Zwangsfunktion `𝒞 = (βe^{-3α}/2)(-p_α^2 + p_φ^2) + e^{3α}𝒰`. -/
def constraintC (β α pα pφ Uc : ℝ) : ℝ :=
  β * Real.exp (-3 * α) / 2 * (-pα ^ 2 + pφ ^ 2) + Real.exp (3 * α) * Uc

lemma exp_pair (α : ℝ) : Real.exp (3 * α) * Real.exp (-3 * α) = 1 := by
  rw [← Real.exp_add]
  simp

/-- `p_α = ∂L_cl/∂α̇ = -(e^{3α}/(βN))α̇`. -/
theorem momentum_alpha (β N α dα dφ Uc : ℝ) :
    HasDerivAt (fun v => lagCl β N α v dφ Uc) (-(Real.exp (3 * α) / (β * N)) * dα) dα := by
  have h := (((hasDerivAt_id dα).pow 2).neg.add_const (dφ ^ 2)).const_mul
    (Real.exp (3 * α) / (2 * β * N))
  convert h.sub_const (N * Real.exp (3 * α) * Uc) using 1
  simp only [id]
  push_cast
  rcases eq_or_ne β 0 with hβ | hβ
  · subst hβ
    simp
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    simp
  field_simp
  ring

/-- `p_φ = ∂L_cl/∂φ̇ = +(e^{3α}/(βN))φ̇`. -/
theorem momentum_phi (β N α dα dφ Uc : ℝ) :
    HasDerivAt (fun v => lagCl β N α dα v Uc) ((Real.exp (3 * α) / (β * N)) * dφ) dφ := by
  have h := (((hasDerivAt_id dφ).pow 2).const_add (-dα ^ 2)).const_mul
    (Real.exp (3 * α) / (2 * β * N))
  convert h.sub_const (N * Real.exp (3 * α) * Uc) using 1
  simp only [id]
  push_cast
  rcases eq_or_ne β 0 with hβ | hβ
  · subst hβ
    simp
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    simp
  field_simp
  ring

/-- Auflösung nach den Geschwindigkeiten: `p_α = -(e^{3α}/(βN))α̇ ↔ α̇ = -βNe^{-3α}p_α`. -/
theorem velocity_alpha (β N α dα pα : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) :
    pα = -(Real.exp (3 * α) / (β * N)) * dα ↔ dα = -β * N * Real.exp (-3 * α) * pα := by
  have he := exp_pair α
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    rw [h]
    field_simp
    linear_combination (-(β * N * dα)) * he
  · intro h
    rw [h]
    field_simp
    linear_combination (β * N * pα) * he

/-- `p_φ = (e^{3α}/(βN))φ̇ ↔ φ̇ = βNe^{-3α}p_φ`. -/
theorem velocity_phi (β N α dφ pφ : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) :
    pφ = (Real.exp (3 * α) / (β * N)) * dφ ↔ dφ = β * N * Real.exp (-3 * α) * pφ := by
  have he := exp_pair α
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    rw [h]
    field_simp
    linear_combination (β * N * dφ) * he
  · intro h
    rw [h]
    field_simp
    linear_combination (-(β * N * pφ)) * he

/-- Der kinetische Anteil ist homogen vom Grad zwei: `p_A q̇^A = 2L_kin`. -/
theorem kinetic_doubling (β N α dα dφ : ℝ) :
    (-(Real.exp (3 * α) / (β * N)) * dα) * dα + ((Real.exp (3 * α) / (β * N)) * dφ) * dφ
      = 2 * lagKin β N α dα dφ := by
  unfold lagKin
  rcases eq_or_ne β 0 with hβ | hβ
  · subst hβ
    simp
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    simp
  field_simp
  ring

/-- **Hamiltonfunktion.** Mit `α̇ = -βNe^{-3α}p_α` und `φ̇ = βNe^{-3α}p_φ` ist
`p_αα̇ + p_φφ̇ - L_cl = N𝒞`. -/
theorem hamiltonian (β N α pα pφ Uc : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) :
    pα * (-β * N * Real.exp (-3 * α) * pα) + pφ * (β * N * Real.exp (-3 * α) * pφ)
        - lagCl β N α (-β * N * Real.exp (-3 * α) * pα) (β * N * Real.exp (-3 * α) * pφ) Uc
      = N * constraintC β α pα pφ Uc := by
  have he := exp_pair α
  unfold lagCl constraintC
  field_simp
  linear_combination (β ^ 2 * N ^ 2 * Real.exp (-3 * α) * (pφ ^ 2 - pα ^ 2)) * he

/-- **Lapse-Variation.** Bei festen Geschwindigkeiten ist
`∂L_cl/∂N = -(e^{3α}/(2βN^2))(-α̇^2 + φ̇^2) - e^{3α}𝒰`. -/
theorem lapse_derivative (β N α dα dφ Uc : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => lagCl β n α dα dφ Uc)
      (-(Real.exp (3 * α) / (2 * β * N ^ 2)) * (-dα ^ 2 + dφ ^ 2) - Real.exp (3 * α) * Uc) N := by
  have hinv : HasDerivAt (fun n : ℝ => 1 / n) (-1 / N ^ 2) N := by
    convert (hasDerivAt_const N (1:ℝ)).div (hasDerivAt_id N) hN using 1
    simp
  have h := (hinv.const_mul (Real.exp (3 * α) / (2 * β) * (-dα ^ 2 + dφ ^ 2))).sub
    ((hasDerivAt_id N).mul_const (Real.exp (3 * α) * Uc))
  unfold lagCl
  convert h using 1
  · funext n
    simp only [id]
    rcases eq_or_ne β 0 with hβ | hβ
    · subst hβ
      simp
      ring
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      simp
    field_simp
  · rcases eq_or_ne β 0 with hβ | hβ
    · subst hβ
      simp
    field_simp

/-- Die Variation nach `N` ist `-𝒞`: mit den Geschwindigkeiten aus den Impulsen ist
`∂L_cl/∂N = -𝒞`, die Variation setzt also `𝒞 = 0`. -/
theorem lapse_variation_constraint (β N α pα pφ Uc : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) :
    HasDerivAt
      (fun n => lagCl β n α (-β * N * Real.exp (-3 * α) * pα) (β * N * Real.exp (-3 * α) * pφ) Uc)
      (-constraintC β α pα pφ Uc) N := by
  convert lapse_derivative β N α (-β * N * Real.exp (-3 * α) * pα)
    (β * N * Real.exp (-3 * α) * pφ) Uc hN using 1
  have he := exp_pair α
  unfold constraintC
  field_simp
  linear_combination (β ^ 2 * N ^ 2 * Real.exp (-3 * α) * (pα ^ 2 - pφ ^ 2)) * he

/-- Inverse Konfigurationsmetrik `M^{AB} = βe^{-3α}diag(-1,1)`. -/
def Minv (β α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(β * Real.exp (-3 * α)), 0; 0, β * Real.exp (-3 * α)]

/-- Konfigurationsmetrik `M_{AB} = β^{-1}e^{3α}diag(-1,1)`. -/
def Mlow (β α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(β⁻¹ * Real.exp (3 * α)), 0; 0, β⁻¹ * Real.exp (3 * α)]

/-- `M_{AB}M^{BC} = δ_A^C`. -/
theorem metric_inverse (β α : ℝ) (hβ : β ≠ 0) : Mlow β α * Minv β α = 1 := by
  have he := exp_pair α
  unfold Mlow Minv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linear_combination he

/-- Der kinetische Teil von `𝒞` ist `(1/2)M^{AB}p_Ap_B`. -/
theorem kinetic_quadratic_form (β α pα pφ : ℝ) :
    (1 / 2 : ℝ) * (![pα, pφ] ⬝ᵥ (Minv β α *ᵥ ![pα, pφ]))
      = β * Real.exp (-3 * α) / 2 * (-pα ^ 2 + pφ ^ 2) := by
  unfold Minv
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Die kinetische Lagrange-Funktion ist `(1/(2N))M_{AB}q̇^Aq̇^B`, trägt also dasselbe
Gewicht `e^{3α}` wie die Konfigurationsmetrik. -/
theorem kinetic_lagrangian_form (β N α dα dφ : ℝ) :
    (1 / (2 * N)) * (![dα, dφ] ⬝ᵥ (Mlow β α *ᵥ ![dα, dφ])) = lagKin β N α dα dφ := by
  unfold Mlow lagKin
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases eq_or_ne β 0 with hβ | hβ
  · subst hβ
    simp
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    simp
  field_simp
  ring

/-- `det M_{AB} = -β^{-2}e^{6α}`. -/
theorem det_Mlow (β α : ℝ) : (Mlow β α).det = -(β⁻¹ ^ 2 * Real.exp (6 * α)) := by
  unfold Mlow
  rw [Matrix.det_fin_two_of]
  have : Real.exp (6 * α) = Real.exp (3 * α) * Real.exp (3 * α) := by
    rw [← Real.exp_add]
    ring_nf
  rw [this]
  ring

/-- Maßdichte `μ = √|det M_{AB}| = β^{-1}e^{3α}` für `β > 0`. -/
theorem measure_density (β α : ℝ) (hβ : 0 < β) :
    Real.sqrt |(Mlow β α).det| = Real.exp (3 * α) / β := by
  rw [det_Mlow, abs_neg, abs_of_pos (by positivity)]
  have : β⁻¹ ^ 2 * Real.exp (6 * α) = (Real.exp (3 * α) / β) ^ 2 := by
    rw [div_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [this, Real.sqrt_sq (by positivity)]

/-- Die Maßdichte `μ = e^{3α}/β`. -/
def mu (β α : ℝ) : ℝ := Real.exp (3 * α) / β

/-- `μM^{αα} = -1`, `μM^{φφ} = +1`, `μM^{αφ} = μM^{φα} = 0`. -/
theorem mu_times_inverse (β α : ℝ) (hβ : β ≠ 0) :
    mu β α • Minv β α = !![-1, 0; 0, 1] := by
  have he := exp_pair α
  unfold mu Minv
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linear_combination he

/-- **Keine ersten Ableitungen.** Ist `gα` die α-Ableitung von `Ψ` bei festem `φ`
mit Ableitung `Ψ_αα` und `gφ` die φ-Ableitung bei festem `α` mit Ableitung `Ψ_φφ`,
so ist `∂_α(μM^{αα}∂_αΨ) + ∂_φ(μM^{φφ}∂_φΨ) = -Ψ_αα + Ψ_φφ`; der Faktor `μM^{αα}`
hängt von α ab, ist aber konstant gleich `-1`. -/
theorem laplace_beltrami (β : ℝ) (hβ : β ≠ 0) (α φ : ℝ) (gα gφ : ℝ → ℂ) (Ψαα Ψφφ : ℂ)
    (hα : HasDerivAt gα Ψαα α) (hφ : HasDerivAt gφ Ψφφ φ) :
    HasDerivAt (fun y => ((mu β y * Minv β y 0 0 : ℝ) : ℂ) * gα y) (-Ψαα) α ∧
    HasDerivAt (fun y => ((mu β α * Minv β α 1 1 : ℝ) : ℂ) * gφ y) Ψφφ φ := by
  have key : ∀ y, mu β y * Minv β y 0 0 = -1 := by
    intro y
    have h := congrFun (congrFun (mu_times_inverse β y hβ) 0) 0
    simpa using h
  have key1 : mu β α * Minv β α 1 1 = 1 := by
    have h := congrFun (congrFun (mu_times_inverse β α hβ) 1) 1
    simpa using h
  constructor
  · have hf : (fun y => ((mu β y * Minv β y 0 0 : ℝ) : ℂ) * gα y) = fun y => -gα y := by
      funext y
      rw [key y]
      push_cast
      ring
    rw [hf]
    exact hα.neg
  · rw [key1]
    simpa using hφ

/-- **Normalform.** Für `β > 0` ist `-(ħ^2/(2μ))(-Ψ_αα + Ψ_φφ) + e^{3α}𝒰Ψ = 0`
äquivalent zu `(ħ^2/2)(Ψ_αα - Ψ_φφ) + (e^{6α}/β)𝒰Ψ = 0`. -/
theorem normal_form_iff (β ħ α Uc : ℝ) (hβ : 0 < β) (Ψ Ψαα Ψφφ : ℂ) :
    (-((ħ ^ 2 / (2 * mu β α) : ℝ) : ℂ) * (-Ψαα + Ψφφ) + ((Real.exp (3 * α) * Uc : ℝ) : ℂ) * Ψ = 0)
      ↔ (((ħ ^ 2 / 2 : ℝ) : ℂ) * (Ψαα - Ψφφ)
          + ((Real.exp (6 * α) / β * Uc : ℝ) : ℂ) * Ψ = 0) := by
  have hmu : mu β α ≠ 0 := by unfold mu; positivity
  have h6 : Real.exp (6 * α) = mu β α * Real.exp (3 * α) * β := by
    unfold mu
    rw [div_mul_cancel₀ _ hβ.ne', ← Real.exp_add]
    ring_nf
  have hmuC : ((mu β α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmu
  have hβC : ((β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hrel : ((ħ ^ 2 / 2 : ℝ) : ℂ) * (Ψαα - Ψφφ) + ((Real.exp (6 * α) / β * Uc : ℝ) : ℂ) * Ψ
      = ((mu β α : ℝ) : ℂ) *
        (-((ħ ^ 2 / (2 * mu β α) : ℝ) : ℂ) * (-Ψαα + Ψφφ)
          + ((Real.exp (3 * α) * Uc : ℝ) : ℂ) * Ψ) := by
    rw [h6]
    push_cast
    field_simp
    ring
  rw [hrel, mul_eq_zero, or_iff_right hmuC]

/-- Das Potential gewinnt in der Normalform genau das Gewicht `μ`: `μe^{3α} = e^{6α}/β`. -/
theorem potential_weight (β α : ℝ) : mu β α * Real.exp (3 * α) = Real.exp (6 * α) / β := by
  unfold mu
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  ring_nf

/-- **Rückanschluss (7.3).** Für `U = 0` und `Λ = 0` verschwindet das kombinierte Potential. -/
theorem calU_zero (β κ φ : ℝ) : calU (fun _ => 0) β 0 κ φ = 0 := by
  simp [calU]

/-- Für `𝒰 = 0` wird der Constraint rein kinetisch. -/
theorem constraint_potential_free (β α pα pφ : ℝ) :
    constraintC β α pα pφ 0 = β * Real.exp (-3 * α) / 2 * (-pα ^ 2 + pφ ^ 2) := by
  simp [constraintC]

/-- Für `𝒰 = 0` ist die Normalform `(ħ^2/2)(Ψ_αα - Ψ_φφ) = 0`. -/
theorem normal_form_potential_free (β ħ α : ℝ) (Ψ Ψαα Ψφφ : ℂ) :
    ((ħ ^ 2 / 2 : ℝ) : ℂ) * (Ψαα - Ψφφ) + ((Real.exp (6 * α) / β * 0 : ℝ) : ℂ) * Ψ
      = ((ħ ^ 2 / 2 : ℝ) : ℂ) * (Ψαα - Ψφφ) := by
  simp

/-- Das Potential tritt in `L_cl` nur additiv auf, die Impulse und damit die Führung
`α̇ = -βNe^{-3α}p_α` sind vom Potential unabhängig. -/
theorem potential_additive (β N α dα dφ Uc : ℝ) :
    lagCl β N α dα dφ Uc = lagCl β N α dα dφ 0 - N * Real.exp (3 * α) * Uc := by
  simp [lagCl]

end

end PotentialConstraint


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
