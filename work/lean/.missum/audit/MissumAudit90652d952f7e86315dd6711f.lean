import Lean
import Mathlib
/-
Beweis: Exakter potentialfreier Mehrfeld-Referenzzustand, Quantenpotential, Strom und Führung
Kapitel: 9
Baut auf: NFelder/Konfiguration/KonfigurationsMetrikN; NFelder/Fuehrung/GuidedFlowExplicit
Aussage: Für β > 0, n Felder und γ = γ_n = 3(n-1)/2 überführt Ψ = e^{-γα/2}χ den potentialfreien Operator ∂_α^2 + γ∂_α - Σ∂_{φ^I}^2 in e^{-γα/2}(∂_α^2 - Σ∂_{φ^I}^2 - γ^2/4)χ; die ebene Welle Ψ = e^{-γα/2}e^{i(k·φ-ωα)} ergibt den Operatorwert (|k|^2 - ω^2 - γ^2/4)Ψ und löst die Normalform genau bei ω^2 = |k|^2 - γ^2/4; für R = e^{-γα/2} ist Q_M = -(ħ^2γ^2/8)βe^{-3α}, das die kinetische Hamilton-Jacobi-Seite ħ^2γ^2βe^{-3α}/8 exakt kompensiert (für n = 2, ħ = 1 der Wert 9/32), die Stromkomponenten 𝒥^α = β^{-(n-1)/2}ħω und 𝒥^{φ^I} = β^{-(n-1)/2}ħk_I sind konstant, der ungekürzte Strom hat die Divergenz γβ^{-(n-1)/2}ħωe^{γα} ≠ 0 für γ, ω ≠ 0, μ_nR^2 = β^{-(n+1)/2}e^{3α} und die Führung α̇ = Nħωβe^{-3α}, φ̇^I = Nħk_Iβe^{-3α} stimmt mit N𝒥^A/(μ_nR^2) überein; ein Zustand mit Ψ_αα = Ψ_{φ^1φ^1} ohne Abhängigkeit von weiteren Feldern lässt in der n-Normalform den Rest (ħ^2/2)γΨ_α.
-/



open Real Complex

namespace MehrfeldReferenzzustand

noncomputable section

/-- Maßdichte μ_n = (β^{-1}e^{3α})^{(n+1)/2}. -/
def mu (n : ℕ) (β α : ℝ) : ℝ := (β⁻¹ * Real.exp (3 * α)) ^ (((n : ℝ) + 1) / 2)

/-- γ_n = 3(n-1)/2. -/
def gam (n : ℕ) : ℝ := 3 / 2 * ((n : ℝ) - 1)

/-- β^{-(n-1)/2}. -/
def Bn (n : ℕ) (β : ℝ) : ℝ := β ^ (-((n : ℝ) - 1) / 2)

theorem mu_pos (n : ℕ) (β α : ℝ) (hβ : 0 < β) : 0 < mu n β α :=
  Real.rpow_pos_of_pos (by positivity) _

theorem mu_closed (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α = β ^ (-((n : ℝ) + 1) / 2) * Real.exp (3 * ((n : ℝ) + 1) / 2 * α) := by
  unfold mu
  rw [Real.mul_rpow (inv_nonneg.mpr hβ.le) (Real.exp_pos _).le, Real.inv_rpow hβ.le,
    ← Real.exp_mul, ← Real.rpow_neg hβ.le]
  congr 2 <;> ring

/-- μ_n βe^{-3α} = β^{-(n-1)/2}e^{γ_nα} (wiederholt aus der Metrikdatei). -/
theorem mu_Mphi (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α * (β * Real.exp (-3 * α)) = Bn n β * Real.exp (gam n * α) := by
  rw [mu_closed n β α hβ]
  have h1 : β ^ (-((n : ℝ) + 1) / 2) * β = β ^ (-((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add_one hβ.ne']
    congr 1
    ring
  have h2 : Real.exp (3 * ((n : ℝ) + 1) / 2 * α) * Real.exp (-3 * α)
      = Real.exp (gam n * α) := by
    rw [← Real.exp_add]
    congr 1
    unfold gam
    ring
  calc β ^ (-((n : ℝ) + 1) / 2) * Real.exp (3 * ((n : ℝ) + 1) / 2 * α)
        * (β * Real.exp (-3 * α))
      = (β ^ (-((n : ℝ) + 1) / 2) * β)
          * (Real.exp (3 * ((n : ℝ) + 1) / 2 * α) * Real.exp (-3 * α)) := by ring
    _ = Bn n β * Real.exp (gam n * α) := by rw [h1, h2]; rfl

/-! 1. Substitution Ψ = e^{-γα/2}χ. -/

/-- Erste und zweite α-Ableitung von e^{-γα/2}χ und die Operatoridentität
∂²Ψ + γ∂Ψ - ΣΨ_φφ = e^{-γα/2}(χ_αα - Σχ_φφ - γ²/4 χ). -/
theorem substitution (γ : ℝ) (χ dχ : ℝ → ℂ) (a : ℝ) (χaa Spp : ℂ)
    (hχ : ∀ x, HasDerivAt χ (dχ x) x) (hdχ : HasDerivAt dχ χaa a) :
    (∀ x, HasDerivAt (fun y => ((Real.exp (-(γ / 2) * y) : ℝ) : ℂ) * χ y)
        (((Real.exp (-(γ / 2) * x) : ℝ) : ℂ) * (dχ x - ((γ / 2 : ℝ) : ℂ) * χ x)) x) ∧
      HasDerivAt (fun y => ((Real.exp (-(γ / 2) * y) : ℝ) : ℂ) * (dχ y - ((γ / 2 : ℝ) : ℂ) * χ y))
        (((Real.exp (-(γ / 2) * a) : ℝ) : ℂ)
          * (χaa - (γ : ℂ) * dχ a + ((γ ^ 2 / 4 : ℝ) : ℂ) * χ a)) a ∧
      (((Real.exp (-(γ / 2) * a) : ℝ) : ℂ)
            * (χaa - (γ : ℂ) * dχ a + ((γ ^ 2 / 4 : ℝ) : ℂ) * χ a)
          + (γ : ℂ) * (((Real.exp (-(γ / 2) * a) : ℝ) : ℂ) * (dχ a - ((γ / 2 : ℝ) : ℂ) * χ a))
          - ((Real.exp (-(γ / 2) * a) : ℝ) : ℂ) * Spp
        = ((Real.exp (-(γ / 2) * a) : ℝ) : ℂ)
            * (χaa - Spp - ((γ ^ 2 / 4 : ℝ) : ℂ) * χ a)) := by
  have hE : ∀ x, HasDerivAt (fun y => ((Real.exp (-(γ / 2) * y) : ℝ) : ℂ))
      (((Real.exp (-(γ / 2) * x) * (-(γ / 2)) : ℝ) : ℂ)) x := by
    intro x
    exact (((hasDerivAt_id x).const_mul (-(γ / 2))).exp.congr_deriv (by simp)).ofReal_comp
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have h := (hE x).mul (hχ x)
    convert h using 1
    push_cast
    ring
  · have h := (hE a).mul ((hdχ).sub ((hχ a).const_mul ((γ / 2 : ℝ) : ℂ)))
    convert h using 1
    simp only [Pi.sub_apply]
    push_cast
    ring
  · push_cast
    ring

/-! 2. Ebene Welle. -/

/-- α-Linie: Ψ(a) = exp(λa)c mit λ = -γ/2 - iω hat die Ableitung λΨ. -/
theorem plane_alpha (lam c : ℂ) (a : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (lam * (x : ℂ)) * c)
      (lam * (Complex.exp (lam * (a : ℂ)) * c)) a := by
  have h := (((hasDerivAt_id a).ofReal_comp).const_mul lam).cexp.mul_const c
  convert h using 1
  simp only [id, Complex.ofReal_one, mul_one]
  ring

/-- Operatorwert der ebenen Welle: λ² + γλ + |k|² = |k|² - ω² - γ²/4 für λ = -γ/2 - iω. -/
theorem plane_operator (γ ω K : ℝ) (Ψ : ℂ) :
    let lam : ℂ := -((γ / 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)
    lam * (lam * Ψ) + (γ : ℂ) * (lam * Ψ) - (-(K : ℂ) * Ψ)
      = ((K - ω ^ 2 - γ ^ 2 / 4 : ℝ) : ℂ) * Ψ := by
  intro lam
  simp only [lam]
  push_cast
  linear_combination ((ω : ℂ) ^ 2 * Ψ) * Complex.I_sq

/-- Die ebene Welle löst die potentialfreie Normalform genau bei ω² = |k|² - γ²/4. -/
theorem plane_solves_iff (γ ω K : ℝ) (Ψ : ℂ) (hΨ : Ψ ≠ 0) :
    let lam : ℂ := -((γ / 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)
    (lam * (lam * Ψ) + (γ : ℂ) * (lam * Ψ) - (-(K : ℂ) * Ψ) = 0) ↔ ω ^ 2 = K - γ ^ 2 / 4 := by
  intro lam
  rw [plane_operator γ ω K Ψ]
  constructor
  · intro h
    have h1 := (mul_eq_zero.mp h).resolve_right hΨ
    have h2 : K - ω ^ 2 - γ ^ 2 / 4 = 0 := by exact_mod_cast h1
    linarith
  · intro h
    have h2 : K - ω ^ 2 - γ ^ 2 / 4 = 0 := by linarith
    rw [h2]
    simp

/-! 3. Quantenpotential des Referenzzustands. -/

/-- Für R = e^{-γα/2} ist (μ_nM^{αα})R_α = (β^{-(n-1)/2}γ/2)e^{γα/2} mit der Ableitung
(β^{-(n-1)/2}γ²/4)e^{γα/2}; die φ-Anteile verschwinden, weil R nicht von φ abhängt. -/
theorem flux_R_deriv (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    HasDerivAt
      (fun a => mu n β a * (-(β * Real.exp (-3 * a)))
        * (-(gam n / 2) * Real.exp (-(gam n / 2) * a)))
      (Bn n β * gam n ^ 2 / 4 * Real.exp (gam n / 2 * α)) α := by
  have hf : (fun a => mu n β a * (-(β * Real.exp (-3 * a)))
        * (-(gam n / 2) * Real.exp (-(gam n / 2) * a)))
      = fun a => Bn n β * gam n / 2 * Real.exp (gam n / 2 * a) := by
    funext a
    have h := mu_Mphi n β a hβ
    have he : Real.exp (gam n * a) * Real.exp (-(gam n / 2) * a) = Real.exp (gam n / 2 * a) := by
      rw [← Real.exp_add]; congr 1; ring
    calc mu n β a * (-(β * Real.exp (-3 * a))) * (-(gam n / 2) * Real.exp (-(gam n / 2) * a))
        = gam n / 2 * (mu n β a * (β * Real.exp (-3 * a))) * Real.exp (-(gam n / 2) * a) := by
          ring
      _ = gam n / 2 * Bn n β * (Real.exp (gam n * a) * Real.exp (-(gam n / 2) * a)) := by
          rw [h]; ring
      _ = Bn n β * gam n / 2 * Real.exp (gam n / 2 * a) := by rw [he]; ring
  rw [hf]
  have h := (((hasDerivAt_id α).const_mul (gam n / 2)).exp).const_mul (Bn n β * gam n / 2)
  convert h using 1
  simp only [id]
  ring

/-- Q_M = -(ħ²/(2μ_nR))∂_A(μ_nM^{AB}∂_BR) = -(ħ²γ²/8)βe^{-3α}. -/
theorem quantum_potential (n : ℕ) (β α ħ : ℝ) (hβ : 0 < β) :
    -(ħ ^ 2 / (2 * mu n β α * Real.exp (-(gam n / 2) * α)))
        * (Bn n β * gam n ^ 2 / 4 * Real.exp (gam n / 2 * α))
      = -(ħ ^ 2 * gam n ^ 2 / 8) * (β * Real.exp (-3 * α)) := by
  have hmu := (mu_pos n β α hβ).ne'
  have hE := (Real.exp_pos (-(gam n / 2) * α)).ne'
  have key : Bn n β * Real.exp (gam n / 2 * α)
      = mu n β α * (β * Real.exp (-3 * α)) * Real.exp (-(gam n / 2) * α) := by
    rw [mu_Mphi n β α hβ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrw : Bn n β * gam n ^ 2 / 4 * Real.exp (gam n / 2 * α)
      = gam n ^ 2 / 4 * (Bn n β * Real.exp (gam n / 2 * α)) := by ring
  rw [hrw, key]
  field_simp
  ring

/-- Hamilton-Jacobi-Kompensation: ½M^{AB}S_AS_B + Q_M = 0 mit S_α = -ħω, S_I = ħk_I,
K = |k|², bei ω² = K - γ²/4. -/
theorem hj_compensation (γ β α ħ ω K : ℝ) (hdisp : ω ^ 2 = K - γ ^ 2 / 4) :
    (1 / 2) * (β * Real.exp (-3 * α)) * (-(-(ħ * ω)) ^ 2 + ħ ^ 2 * K)
      + (-(ħ ^ 2 * γ ^ 2 / 8) * (β * Real.exp (-3 * α))) = 0 := by
  have : -(-(ħ * ω)) ^ 2 + ħ ^ 2 * K = ħ ^ 2 * (γ ^ 2 / 4) := by
    rw [neg_sq, mul_pow, hdisp]; ring
  rw [this]
  ring

/-- Konventionsgegenprüfung n = 2, ħ = 1: der kinetische Beitrag ist (9/32)βe^{-3α}. -/
theorem two_field_value : gam 2 ^ 2 / 8 = 9 / 32 := by
  norm_num [gam]

/-! 4. Strom und Führung. -/

/-- 𝒥^α = μ_nR²M^{αα}S_α = β^{-(n-1)/2}ħω, 𝒥^{φ^I} = β^{-(n-1)/2}ħk_I: konstant. -/
theorem current_components (n : ℕ) (β α ħ ω k : ℝ) (hβ : 0 < β) :
    mu n β α * Real.exp (-(gam n) * α) * (-(β * Real.exp (-3 * α))) * (-(ħ * ω))
        = Bn n β * (ħ * ω) ∧
      mu n β α * Real.exp (-(gam n) * α) * (β * Real.exp (-3 * α)) * (ħ * k)
        = Bn n β * (ħ * k) := by
  have h := mu_Mphi n β α hβ
  have he : Real.exp (gam n * α) * Real.exp (-(gam n) * α) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · calc mu n β α * Real.exp (-(gam n) * α) * (-(β * Real.exp (-3 * α))) * (-(ħ * ω))
        = (mu n β α * (β * Real.exp (-3 * α))) * Real.exp (-(gam n) * α) * (ħ * ω) := by ring
      _ = Bn n β * (ħ * ω) * (Real.exp (gam n * α) * Real.exp (-(gam n) * α)) := by
          rw [h]; ring
      _ = Bn n β * (ħ * ω) := by rw [he, mul_one]
  · calc mu n β α * Real.exp (-(gam n) * α) * (β * Real.exp (-3 * α)) * (ħ * k)
        = (mu n β α * (β * Real.exp (-3 * α))) * Real.exp (-(gam n) * α) * (ħ * k) := by ring
      _ = Bn n β * (ħ * k) * (Real.exp (gam n * α) * Real.exp (-(gam n) * α)) := by
          rw [h]; ring
      _ = Bn n β * (ħ * k) := by rw [he, mul_one]

/-- Ohne den Faktor R² bliebe 𝒥̃^α = β^{-(n-1)/2}ħωe^{γα} mit der Divergenz
γβ^{-(n-1)/2}ħωe^{γα}, die für γ ≠ 0 und ω ≠ 0 nicht verschwindet. -/
theorem uncut_divergence (n : ℕ) (β α ħ ω : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun a => mu n β a * (-(β * Real.exp (-3 * a))) * (-(ħ * ω)))
      (gam n * Bn n β * ħ * ω * Real.exp (gam n * α)) α := by
  have hf : (fun a => mu n β a * (-(β * Real.exp (-3 * a))) * (-(ħ * ω)))
      = fun a => Bn n β * ħ * ω * Real.exp (gam n * a) := by
    funext a
    have h := mu_Mphi n β a hβ
    calc mu n β a * (-(β * Real.exp (-3 * a))) * (-(ħ * ω))
        = (mu n β a * (β * Real.exp (-3 * a))) * ħ * ω := by ring
      _ = Bn n β * ħ * ω * Real.exp (gam n * a) := by rw [h]; ring
  rw [hf]
  have h := (((hasDerivAt_id α).const_mul (gam n)).exp).const_mul (Bn n β * ħ * ω)
  convert h using 1
  simp only [id]
  ring

theorem uncut_divergence_ne (n : ℕ) (β α ħ ω : ℝ) (hβ : 0 < β) (hγ : gam n ≠ 0)
    (hħ : ħ ≠ 0) (hω : ω ≠ 0) :
    gam n * Bn n β * ħ * ω * Real.exp (gam n * α) ≠ 0 := by
  have hB : Bn n β ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hE := (Real.exp_pos (gam n * α)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ hB) hħ) hω) hE

/-- μ_nR² = β^{-(n+1)/2}e^{3α} für R² = e^{-γα}. -/
theorem density_closed (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α * Real.exp (-(gam n) * α) = β ^ (-((n : ℝ) + 1) / 2) * Real.exp (3 * α) := by
  rw [mu_closed n β α hβ, mul_assoc, ← Real.exp_add]
  congr 2
  unfold gam
  ring

/-- Führung: NM^{αα}S_α = Nħωβe^{-3α} = N𝒥^α/(μ_nR²), ebenso für φ^I. -/
theorem guidance (n : ℕ) (β α ħ ω k N : ℝ) (hβ : 0 < β) :
    N * (-(β * Real.exp (-3 * α))) * (-(ħ * ω)) = N * ħ * ω * (β * Real.exp (-3 * α)) ∧
      N * (Bn n β * (ħ * ω)) / (mu n β α * Real.exp (-(gam n) * α))
        = N * ħ * ω * (β * Real.exp (-3 * α)) ∧
      N * (Bn n β * (ħ * k)) / (mu n β α * Real.exp (-(gam n) * α))
        = N * ħ * k * (β * Real.exp (-3 * α)) := by
  have hmu := (mu_pos n β α hβ).ne'
  have hE := (Real.exp_pos (-(gam n) * α)).ne'
  have key : Bn n β = mu n β α * Real.exp (-(gam n) * α) * (β * Real.exp (-3 * α)) := by
    have h := mu_Mphi n β α hβ
    have he : Real.exp (gam n * α) * Real.exp (-(gam n) * α) = 1 := by
      rw [← Real.exp_add]; simp
    calc Bn n β = Bn n β * (Real.exp (gam n * α) * Real.exp (-(gam n) * α)) := by rw [he, mul_one]
      _ = (mu n β α * (β * Real.exp (-3 * α))) * Real.exp (-(gam n) * α) := by rw [h]; ring
      _ = _ := by ring
  refine ⟨by ring, ?_, ?_⟩
  · rw [key]; field_simp
  · rw [key]; field_simp

/-! 5. Rückanschluss (ii): der Einfeld-Zustand löst die n-Normalform nicht. -/

/-- Erfüllt Ψ die Einfeld-Gleichung Ψ_αα = Ψ_{φ^1φ^1} und hängt nicht von weiteren Feldern ab,
so bleibt in der potentialfreien n-Normalform der Rest (ħ²/2)γΨ_α. -/
theorem single_field_residual (γ ħ : ℝ) (ψa ψaa ψ11 : ℂ) (h1 : ψaa = ψ11) :
    ((ħ ^ 2 / 2 : ℝ) : ℂ) * (ψaa + (γ : ℂ) * ψa - ψ11) = ((ħ ^ 2 / 2 : ℝ) : ℂ) * (γ : ℂ) * ψa := by
  rw [h1]; ring

theorem single_field_residual_ne (γ ħ : ℝ) (ψa : ℂ) (hħ : ħ ≠ 0) (hγ : γ ≠ 0) (hψ : ψa ≠ 0) :
    ((ħ ^ 2 / 2 : ℝ) : ℂ) * (γ : ℂ) * ψa ≠ 0 := by
  have h1 : ((ħ ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  exact mul_ne_zero (mul_ne_zero h1 (Complex.ofReal_ne_zero.mpr hγ)) hψ

end

end MehrfeldReferenzzustand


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
