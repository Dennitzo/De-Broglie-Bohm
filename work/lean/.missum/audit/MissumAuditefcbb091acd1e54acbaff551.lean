import Lean
import Mathlib
/-
Beweis: Wirbelmodell, Flussform-Potential und Phasenperiode
Kapitel: 18
Baut auf: Konsistenz/Perioden/PeriodenKurveMehrdim; NFelder/Fluss/FlussformN
Aussage: Für Ψ = (α + iφ)^k ist (∂_α² - ∂_φ²)Ψ = 2k(k-1)(α + iφ)^(k-2), also Rest 4 bei k = 2 und 0 bei k = 1; für k = 1 verschwindet Ψ genau im Ursprung, S = ħ arctan(φ/α) hat für α ≠ 0 die Ableitungen S_α = -ħφ/(α² + φ²), S_φ = ħα/(α² + φ²), mit μ_1 = β⁻¹e^(3α) und M = βe^(-3α) diag(-1, 1) (β ≠ 0) gilt μ_1M^αα = -1, μ_1M^φφ = 1, 𝒥^α = ħφ und 𝒥^φ = ħα, die Flussform Ω = ħ(φdφ - αdα) ist auf ganz ℝ² das Differential von ħ/2(φ² - α²) mit ∮Ω = 0 über den Einheitskreis, während die Phasenform dS = ħ(-φdα + αdφ)/(α² + φ²) dort die Periode 2πħ hat und daher für ħ ≠ 0 kein differenzierbarer reeller Phasenzweig auf ℝ² ohne den Ursprung existiert.
-/



open Complex MeasureTheory

/-!
Wirbelmodell n = 1: Zustand, Strom, Flussform und Perioden

Koordinaten p = (α, φ) in ℝ × ℝ. Die Flussform ist nach der Konvention
Ω = 𝒥^α dφ - 𝒥^φ dα (vgl. FlussformN.one_form) die Linearform
v ↦ ħ(φ v_φ - α v_α). Die Phasenform ist v ↦ ħ(-φ v_α + α v_φ)/(α² + φ²).
Die Integrationskurve ist der Einheitskreis c(θ) = (cos θ, sin θ),
c'(θ) = (-sin θ, cos θ); sie wird nicht als Bohmbahn behauptet.
-/

namespace WirbelPerioden

/-- Zustand Ψ_k(α, φ) = (α + iφ)^k. -/
noncomputable def psi (k : ℕ) (α φ : ℝ) : ℂ := ((α : ℂ) + φ * I) ^ k

/-- Für k = 1 liegt die Knotenmenge genau im Ursprung (Kodimension zwei). -/
theorem knoten_k1 (α φ : ℝ) : psi 1 α φ = 0 ↔ α = 0 ∧ φ = 0 := by
  simp [psi, Complex.ext_iff]

theorem hasDerivAt_alpha (n : ℕ) (φ a : ℝ) :
    HasDerivAt (fun a : ℝ => ((a : ℂ) + φ * I) ^ (n + 1))
      (((n : ℂ) + 1) * ((a : ℂ) + φ * I) ^ n) a := by
  have h : HasDerivAt (fun a : ℝ => (a : ℂ) + φ * I) 1 a := by
    simpa using ((hasDerivAt_id a).ofReal_comp).add_const ((φ : ℂ) * I)
  convert h.pow (n + 1) using 1
  push_cast
  simp

theorem hasDerivAt_phi (n : ℕ) (α p : ℝ) :
    HasDerivAt (fun p : ℝ => ((α : ℂ) + p * I) ^ (n + 1))
      (((n : ℂ) + 1) * ((α : ℂ) + p * I) ^ n * I) p := by
  have h : HasDerivAt (fun p : ℝ => (α : ℂ) + p * I) I p := by
    simpa using (((hasDerivAt_id p).ofReal_comp).mul_const I).const_add (α : ℂ)
  convert h.pow (n + 1) using 1
  push_cast
  simp

/-- Restterm der potentialfreien Gleichung: für k = m + 2 gilt
    (∂_α² - ∂_φ²)Ψ = 2k(k-1)(α + iφ)^(k-2). -/
theorem rest_allgemein (m : ℕ) (α φ : ℝ) :
    deriv (fun a => deriv (fun a' => psi (m + 2) a' φ) a) α
      - deriv (fun p => deriv (fun p' => psi (m + 2) α p') p) φ
      = 2 * ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((α : ℂ) + φ * I) ^ m := by
  have e1 : (fun a => deriv (fun a' => psi (m + 2) a' φ) a)
      = fun a : ℝ => (((m + 1 : ℕ) : ℂ) + 1) * ((a : ℂ) + φ * I) ^ (m + 1) := by
    funext a
    exact (hasDerivAt_alpha (m + 1) φ a).deriv
  have e2 : (fun p => deriv (fun p' => psi (m + 2) α p') p)
      = fun p : ℝ => (((m + 1 : ℕ) : ℂ) + 1) * ((α : ℂ) + p * I) ^ (m + 1) * I := by
    funext p
    exact (hasDerivAt_phi (m + 1) α p).deriv
  rw [e1, e2, (((hasDerivAt_alpha m φ α).const_mul (((m + 1 : ℕ) : ℂ) + 1))).deriv,
    ((((hasDerivAt_phi m α φ).const_mul (((m + 1 : ℕ) : ℂ) + 1))).mul_const I).deriv]
  push_cast
  linear_combination (-(((m : ℂ) + 1 + 1) * (((m : ℂ) + 1) * ((α : ℂ) + φ * I) ^ m))) * I_sq

/-- k = 2: der Rest ist die Konstante 4, also nicht potentialfrei. -/
theorem rest_k2 (α φ : ℝ) :
    deriv (fun a => deriv (fun a' => psi 2 a' φ) a) α
      - deriv (fun p => deriv (fun p' => psi 2 α p') p) φ = 4 := by
  have h := rest_allgemein 0 α φ
  norm_num at h
  rw [h]

/-- k = 1: der Zustand α + iφ erfüllt (∂_α² - ∂_φ²)Ψ = 0. -/
theorem rest_k1 (α φ : ℝ) :
    deriv (fun a => deriv (fun a' => psi 1 a' φ) a) α
      - deriv (fun p => deriv (fun p' => psi 1 α p') p) φ = 0 := by
  have e1 : (fun a => deriv (fun a' => psi 1 a' φ) a) = fun _ : ℝ => (1 : ℂ) := by
    funext a
    have h : HasDerivAt (fun a' => psi 1 a' φ) 1 a := by
      simpa [psi] using ((hasDerivAt_id a).ofReal_comp).add_const ((φ : ℂ) * I)
    exact h.deriv
  have e2 : (fun p => deriv (fun p' => psi 1 α p') p) = fun _ : ℝ => I := by
    funext p
    have h : HasDerivAt (fun p' => psi 1 α p') I p := by
      simpa [psi] using (((hasDerivAt_id p).ofReal_comp).mul_const I).const_add (α : ℂ)
    exact h.deriv
  rw [e1, e2]
  simp

/-- S_α = -ħφ/(α² + φ²) für S = ħ arctan(φ/α), α ≠ 0. -/
theorem phase_alpha (ħ α φ : ℝ) (hα : α ≠ 0) :
    HasDerivAt (fun a => ħ * Real.arctan (φ / a)) (-ħ * φ / (α ^ 2 + φ ^ 2)) α := by
  have h := (((hasDerivAt_const α φ).div (hasDerivAt_id α) hα).arctan).const_mul ħ
  have hpos : α ^ 2 + φ ^ 2 ≠ 0 := by positivity
  convert h using 1
  simp only [Pi.div_apply, id]
  field_simp
  ring

/-- S_φ = ħα/(α² + φ²) für S = ħ arctan(φ/α), α ≠ 0. -/
theorem phase_phi (ħ α φ : ℝ) (hα : α ≠ 0) :
    HasDerivAt (fun p => ħ * Real.arctan (p / α)) (ħ * α / (α ^ 2 + φ ^ 2)) φ := by
  have h := (((hasDerivAt_id φ).div_const α).arctan).const_mul ħ
  have hpos : α ^ 2 + φ ^ 2 ≠ 0 := by positivity
  convert h using 1
  simp only [id]
  field_simp

/-- Die β-Faktoren kürzen: μ_1M^αα = -1 und μ_1M^φφ = +1. -/
theorem mass_faktoren (β α : ℝ) (hβ : β ≠ 0) :
    β⁻¹ * Real.exp (3 * α) * (β * Real.exp (-(3 * α)) * (-1)) = -1 ∧
    β⁻¹ * Real.exp (3 * α) * (β * Real.exp (-(3 * α)) * 1) = 1 := by
  have he : Real.exp (3 * α) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg]
  constructor
  · field_simp
  · field_simp

/-- Maßstrom 𝒥^α = μ_1R²M^ααS_α = ħφ und 𝒥^φ = μ_1R²M^φφS_φ = ħα (α ≠ 0, β ≠ 0). -/
theorem strom (ħ β α φ : ℝ) (hβ : β ≠ 0) (hα : α ≠ 0) :
    β⁻¹ * Real.exp (3 * α) * (α ^ 2 + φ ^ 2) * (β * Real.exp (-(3 * α)) * (-1))
        * deriv (fun a => ħ * Real.arctan (φ / a)) α = ħ * φ ∧
    β⁻¹ * Real.exp (3 * α) * (α ^ 2 + φ ^ 2) * (β * Real.exp (-(3 * α)) * 1)
        * deriv (fun p => ħ * Real.arctan (p / α)) φ = ħ * α := by
  rw [(phase_alpha ħ α φ hα).deriv, (phase_phi ħ α φ hα).deriv]
  obtain ⟨h1, h2⟩ := mass_faktoren β α hβ
  have hpos : α ^ 2 + φ ^ 2 ≠ 0 := by positivity
  constructor
  · calc _ = (β⁻¹ * Real.exp (3 * α) * (β * Real.exp (-(3 * α)) * (-1)))
            * ((α ^ 2 + φ ^ 2) * (-ħ * φ / (α ^ 2 + φ ^ 2))) := by ring
      _ = ħ * φ := by rw [h1]; field_simp
  · calc _ = (β⁻¹ * Real.exp (3 * α) * (β * Real.exp (-(3 * α)) * 1))
            * ((α ^ 2 + φ ^ 2) * (ħ * α / (α ^ 2 + φ ^ 2))) := by ring
      _ = ħ * α := by rw [h2]; field_simp

/-- Flussform Ω_p(v) = ħ(φ v_φ - α v_α), d. h. Ω = 𝒥^α dφ - 𝒥^φ dα mit 𝒥 = (ħφ, ħα). -/
noncomputable def omega (ħ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-(ħ * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ħ * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem omega_komponenten (ħ : ℝ) (p : ℝ × ℝ) :
    omega ħ p (1, 0) = -(ħ * p.1) ∧ omega ħ p (0, 1) = ħ * p.2 := by
  simp [omega]

/-- Globale Exaktheit: Ω = d[ħ/2(φ² - α²)] auf ganz ℝ². -/
theorem omega_exakt (ħ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ħ / 2 * (q.2 ^ 2 - q.1 ^ 2)) (omega ħ p) p := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h := ((hs.mul hs).sub (hf.mul hf)).const_mul (ħ / 2)
  convert h using 1
  · funext q
    ring
  · ext v <;> simp [omega] <;> ring

/-- Phasenform dS_p(v) = ħ(-φ v_α + α v_φ)/(α² + φ²). -/
noncomputable def dS (ħ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (ħ / (p.1 ^ 2 + p.2 ^ 2)) •
    ((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Einheitskreis c(θ) = (cos θ, sin θ). -/
noncomputable def kreis (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Tangente c'(θ) = (-sin θ, cos θ). -/
noncomputable def kreis' (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

theorem kreis_hasDerivAt (θ : ℝ) : HasDerivAt kreis (kreis' θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

theorem kreis_geschlossen : kreis (2 * Real.pi) = kreis 0 := by
  simp [kreis]

theorem kreis_ne_null (θ : ℝ) : kreis θ ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.cos_sq_add_sin_sq θ
  rw [h1, h2] at this
  norm_num at this

theorem dS_kreis (ħ θ : ℝ) : dS ħ (kreis θ) (kreis' θ) = ħ := by
  have := Real.cos_sq_add_sin_sq θ
  simp only [dS, kreis, kreis', ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [this]
  linear_combination ħ * this

/-- ∮ dS = 2πħ über den Einheitskreis. -/
theorem phasen_periode (ħ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, dS ħ (kreis θ) (kreis' θ) = 2 * Real.pi * ħ := by
  simp only [dS_kreis]
  simp

/-- ∮ Ω = 0 über den Einheitskreis (Ω besitzt das globale Potential ħ/2(φ² - α²)). -/
theorem fluss_periode (ħ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, omega ħ (kreis θ) (kreis' θ) = 0 := by
  have hcont : Continuous fun θ => omega ħ (kreis θ) (kreis' θ) := by
    simp only [omega, kreis, kreis', ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => ħ / 2 * ((kreis θ).2 ^ 2 - (kreis θ).1 ^ 2))
    (fun θ _ => (omega_exakt ħ (kreis θ)).comp_hasDerivAt θ (kreis_hasDerivAt θ))
    (hcont.intervalIntegrable _ _), kreis_geschlossen, sub_self]

/-- Kein globaler reeller Phasenzweig: Besitzt dS auf ℝ² ohne den Ursprung eine
    Stammfunktion S, so ist ħ = 0. -/
theorem kein_phasenzweig (ħ : ℝ) (S : ℝ × ℝ → ℝ)
    (hS : ∀ p : ℝ × ℝ, p ≠ 0 → HasFDerivAt S (dS ħ p) p) : ħ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ => S (kreis θ)) ħ θ := by
    intro θ _
    have h := (hS (kreis θ) (kreis_ne_null θ)).comp_hasDerivAt θ (kreis_hasDerivAt θ)
    rwa [dS_kreis] at h
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (μ := volume) (c := ħ))
  rw [kreis_geschlossen, sub_self] at hI
  simp at hI
  rcases hI with h | h
  · exact absurd h Real.pi_ne_zero
  · exact h

end WirbelPerioden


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
