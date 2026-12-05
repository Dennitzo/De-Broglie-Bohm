import Lean
import Mathlib
/-
Beweis: Konfigurationsmetrik, Maßdichte, Laplace-Beltrami-Operator und Normalform für n Felder
Kapitel: 9
Baut auf: NFelder/GammaNMetricCoefficient; GeometrieFeld/FLRW/PotentialConstraint; GeometrieFeld/Quantenstruktur/KonfigurationsMassdichte
Aussage: Für β > 0 und n Felder ist M_(n) = β^{-1}e^{3α}diag(-1,1,…,1) invers zu M^(n) = βe^{-3α}diag(-1,1,…,1), det M_(n) = -(β^{-1}e^{3α})^{n+1}, μ_n = √|det M_(n)| = (β^{-1}e^{3α})^{(n+1)/2}, μ_nM^{φφ} = β^{-(n-1)/2}e^{γ_nα} und μ_nM^{αα} = -β^{-(n-1)/2}e^{γ_nα} mit γ_n = 3(n-1)/2 und ∂_α(μ_nM^{αα}) = +γ_nμ_nM^{αα}; damit ist (1/μ_n)∂_A(μ_nM^{AB}∂_BΨ) = βe^{-3α}(-Ψ_αα - γ_nΨ_α + Σ_IΨ_{φ^Iφ^I}), Multiplikation des Constraints mit e^{3α}/β liefert genau die Normalform (ħ^2/2)(Ψ_αα + γ_nΨ_α - ΣΨ_{φφ}) + (e^{6α}/β)𝒰Ψ, der kinetische Teil ist (βe^{-3α}/2)(-p_α^2 + Σp_I^2), für n = 1 ist γ_1 = 0 und μ_1 = β^{-1}e^{3α}, γ_2 = 3/2, γ_3 = 3, und der Ansatz γ_n = n weicht um (n-3)/2 ab.
-/



open Real

namespace KonfigurationsMetrikN

noncomputable section

/-- Signatur: -1 in der Uhrkoordinate α (Index 0), sonst +1. -/
def sig {n : ℕ} (i : Fin (n + 1)) : ℝ := if i = 0 then -1 else 1

lemma sig_sq {n : ℕ} (i : Fin (n + 1)) : sig i * sig i = 1 := by
  unfold sig
  split_ifs <;> norm_num

lemma sig_succ {n : ℕ} (I : Fin n) : sig I.succ = 1 := by
  unfold sig
  simp [Fin.succ_ne_zero]

/-- Konfigurationsmetrik M_(n)_{AB} = β^{-1}e^{3α} diag(-1,1,…,1). -/
def Mlow (n : ℕ) (β α : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun i => β⁻¹ * exp (3 * α) * sig i)

/-- Inverse Konfigurationsmetrik M^(n)^{AB} = βe^{-3α} diag(-1,1,…,1). -/
def Minv (n : ℕ) (β α : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun i => β * exp (-3 * α) * sig i)

lemma exp_pair (α : ℝ) : exp (3 * α) * exp (-3 * α) = 1 := by
  rw [← exp_add]; simp

theorem metric_inverse (n : ℕ) (β α : ℝ) (hβ : β ≠ 0) :
    Mlow n β α * Minv n β α = 1 := by
  rw [Mlow, Minv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  have h1 := sig_sq i
  have h2 := exp_pair α
  calc β⁻¹ * exp (3 * α) * sig i * (β * exp (-3 * α) * sig i)
      = (β⁻¹ * β) * (exp (3 * α) * exp (-3 * α)) * (sig i * sig i) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hβ, h1, h2]; ring

lemma prod_sig (n : ℕ) : ∏ i : Fin (n + 1), sig i = -1 := by
  rw [Fin.prod_univ_succ]
  simp [sig]

theorem det_Mlow (n : ℕ) (β α : ℝ) :
    (Mlow n β α).det = -(β⁻¹ * exp (3 * α)) ^ (n + 1) := by
  rw [Mlow, Matrix.det_diagonal, Finset.prod_mul_distrib, prod_sig, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- Maßdichte μ_n = (β^{-1}e^{3α})^{(n+1)/2}. -/
def mu (n : ℕ) (β α : ℝ) : ℝ := (β⁻¹ * exp (3 * α)) ^ (((n : ℝ) + 1) / 2)

/-- γ_n = 3(n-1)/2. -/
def gam (n : ℕ) : ℝ := 3 / 2 * ((n : ℝ) - 1)

/-- Vorfaktor β^{-(n-1)/2}. -/
def Bn (n : ℕ) (β : ℝ) : ℝ := β ^ (-((n : ℝ) - 1) / 2)

theorem measure_density (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    Real.sqrt |(Mlow n β α).det| = mu n β α := by
  have hc : 0 < β⁻¹ * exp (3 * α) := by positivity
  rw [det_Mlow, abs_neg, abs_of_pos (pow_pos hc _), Real.sqrt_eq_rpow, mu,
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1
  push_cast
  ring

theorem mu_pos (n : ℕ) (β α : ℝ) (hβ : 0 < β) : 0 < mu n β α := by
  unfold mu
  exact Real.rpow_pos_of_pos (by positivity) _

theorem mu_closed (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α = β ^ (-((n : ℝ) + 1) / 2) * exp (3 * ((n : ℝ) + 1) / 2 * α) := by
  unfold mu
  rw [Real.mul_rpow (inv_nonneg.mpr hβ.le) (exp_pos _).le, Real.inv_rpow hβ.le,
    ← Real.exp_mul, ← Real.rpow_neg hβ.le]
  congr 2 <;> ring

/-- μ_n M^{φ^Iφ^I} = β^{-(n-1)/2} e^{γ_n α}, unabhängig von φ. -/
theorem mu_Mphi (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α * (β * exp (-3 * α)) = Bn n β * exp (gam n * α) := by
  rw [mu_closed n β α hβ]
  have h1 : β ^ (-((n : ℝ) + 1) / 2) * β = β ^ (-((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add_one hβ.ne']
    congr 1
    ring
  have h2 : exp (3 * ((n : ℝ) + 1) / 2 * α) * exp (-3 * α) = exp (gam n * α) := by
    rw [← exp_add]
    congr 1
    unfold gam
    ring
  calc β ^ (-((n : ℝ) + 1) / 2) * exp (3 * ((n : ℝ) + 1) / 2 * α) * (β * exp (-3 * α))
      = (β ^ (-((n : ℝ) + 1) / 2) * β) * (exp (3 * ((n : ℝ) + 1) / 2 * α) * exp (-3 * α)) := by
        ring
    _ = Bn n β * exp (gam n * α) := by rw [h1, h2]; rfl

/-- μ_n M^{αα} = -β^{-(n-1)/2} e^{γ_n α} (Lorentz-Signatur). -/
theorem mu_Malpha (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    mu n β α * (-(β * exp (-3 * α))) = -(Bn n β * exp (gam n * α)) := by
  rw [mul_neg, mu_Mphi n β α hβ]

/-- ∂_α(μ_n M^{αα}) = +γ_n μ_n M^{αα}. -/
theorem mu_Malpha_deriv (n : ℕ) (β α : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun a => mu n β a * (-(β * exp (-3 * a))))
      (gam n * (mu n β α * (-(β * exp (-3 * α))))) α := by
  have hf : (fun a => mu n β a * (-(β * exp (-3 * a))))
      = fun a => -(Bn n β * exp (gam n * a)) := by
    funext a
    exact mu_Malpha n β a hβ
  rw [hf, mu_Malpha n β α hβ]
  have h := (((hasDerivAt_id α).const_mul (gam n)).exp.const_mul (Bn n β)).neg
  convert h using 1
  simp only [id]
  ring

/-- **Laplace-Beltrami-Operator für n Felder.** `gα` ist ∂_αΨ längs der α-Linie, `gφ I` ist
∂_{φ^I}Ψ längs der φ^I-Linie; die Divergenzterme haben die angegebenen Ableitungen, und
(1/μ_n) mal ihre Summe ist βe^{-3α}(-Ψ_αα - γ_nΨ_α + Σ_I Ψ_{φ^Iφ^I}). -/
theorem laplace_beltrami (n : ℕ) (β α : ℝ) (hβ : 0 < β) (φ : Fin n → ℝ)
    (gα : ℝ → ℂ) (gφ : Fin n → ℝ → ℂ) (ψa ψaa : ℂ) (ψpp : Fin n → ℂ)
    (hga : gα α = ψa) (hα : HasDerivAt gα ψaa α) (hφ : ∀ I, HasDerivAt (gφ I) (ψpp I) (φ I)) :
    HasDerivAt (fun a => ((mu n β a * (-(β * exp (-3 * a))) : ℝ) : ℂ) * gα a)
        (((gam n * (mu n β α * (-(β * exp (-3 * α)))) : ℝ) : ℂ) * ψa
          + ((mu n β α * (-(β * exp (-3 * α))) : ℝ) : ℂ) * ψaa) α ∧
      (∀ I, HasDerivAt (fun f => ((mu n β α * (β * exp (-3 * α)) : ℝ) : ℂ) * gφ I f)
        (((mu n β α * (β * exp (-3 * α)) : ℝ) : ℂ) * ψpp I) (φ I)) ∧
      ((mu n β α : ℂ))⁻¹ *
          ((((gam n * (mu n β α * (-(β * exp (-3 * α)))) : ℝ) : ℂ) * ψa
            + ((mu n β α * (-(β * exp (-3 * α))) : ℝ) : ℂ) * ψaa)
            + ∑ I, ((mu n β α * (β * exp (-3 * α)) : ℝ) : ℂ) * ψpp I)
        = ((β * exp (-3 * α) : ℝ) : ℂ) * (-ψaa - (gam n : ℂ) * ψa + ∑ I, ψpp I) := by
  refine ⟨?_, fun I => (hφ I).const_mul _, ?_⟩
  · have h := (mu_Malpha_deriv n β α hβ).ofReal_comp.mul hα
    convert h using 1
    rw [hga]
  · have hmu : (mu n β α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mu_pos n β α hβ).ne'
    rw [← Finset.mul_sum]
    push_cast
    field_simp
    ring

/-- **Normalform.** Multiplikation des Constraints -(ħ²/2)Δ_MΨ + e^{3α}𝒰Ψ mit e^{3α}/β. -/
theorem normal_form (n : ℕ) (β α ħ U : ℝ) (hβ : 0 < β) (Ψ ψa ψaa Spp : ℂ) :
    ((exp (3 * α) / β : ℝ) : ℂ) *
        (-((ħ ^ 2 / 2 : ℝ) : ℂ) * (((β * exp (-3 * α) : ℝ) : ℂ) * (-ψaa - (gam n : ℂ) * ψa + Spp))
          + ((exp (3 * α) * U : ℝ) : ℂ) * Ψ)
      = ((ħ ^ 2 / 2 : ℝ) : ℂ) * (ψaa + (gam n : ℂ) * ψa - Spp)
          + ((exp (6 * α) / β * U : ℝ) : ℂ) * Ψ := by
  have h6 : exp (6 * α) = exp (3 * α) * exp (3 * α) := by rw [← exp_add]; ring_nf
  have hp := exp_pair α
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpc : (exp (3 * α) : ℂ) * (exp (-3 * α) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hp, Complex.ofReal_one]
  rw [h6]
  push_cast
  field_simp
  linear_combination (-(ħ : ℂ) ^ 2 * β * (-ψaa - (gam n : ℂ) * ψa + Spp)) * hpc

/-- Die Normalform ist äquivalent zum unskalierten Constraint. -/
theorem normal_form_iff (n : ℕ) (β α ħ U : ℝ) (hβ : 0 < β) (Ψ ψa ψaa Spp : ℂ) :
    (-((ħ ^ 2 / 2 : ℝ) : ℂ) * (((β * exp (-3 * α) : ℝ) : ℂ) * (-ψaa - (gam n : ℂ) * ψa + Spp))
          + ((exp (3 * α) * U : ℝ) : ℂ) * Ψ = 0)
      ↔ (((ħ ^ 2 / 2 : ℝ) : ℂ) * (ψaa + (gam n : ℂ) * ψa - Spp)
          + ((exp (6 * α) / β * U : ℝ) : ℂ) * Ψ = 0) := by
  rw [← normal_form n β α ħ U hβ]
  have hf : ((exp (3 * α) / β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (exp_pos _) hβ).ne'
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hf

/-- Kinetischer Teil ½M^{AB}p_Ap_B = (βe^{-3α}/2)(-p_α² + Σ_I p_I²). -/
theorem kinetic_form (n : ℕ) (β α : ℝ) (p : Fin (n + 1) → ℝ) :
    (1 / 2 : ℝ) * ∑ A, ∑ B, Minv n β α A B * p A * p B
      = β * exp (-3 * α) / 2 * (-(p 0) ^ 2 + ∑ I : Fin n, p I.succ ^ 2) := by
  simp only [Minv, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fin.sum_univ_succ]
  have sig0 : sig (0 : Fin (n + 1)) = -1 := by simp [sig]
  simp only [sig_succ, sig0, mul_one]
  have hs : ∑ i : Fin n, β * exp (-3 * α) * p i.succ * p i.succ
      = β * exp (-3 * α) * ∑ i : Fin n, p i.succ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs]
  ring

/-- Rückanschluss n = 1: γ_1 = 0, μ_1 = β^{-1}e^{3α}, Vorfaktor 1. -/
theorem one_field (β α : ℝ) :
    gam 1 = 0 ∧ mu 1 β α = β⁻¹ * exp (3 * α) ∧ Bn 1 β = 1 := by
  refine ⟨by norm_num [gam], ?_, by norm_num [Bn]⟩
  unfold mu
  norm_num

theorem gamma_values : gam 2 = 3 / 2 ∧ gam 3 = 3 := by
  constructor <;> norm_num [gam]

/-- Negativtest: γ_n = n weicht um (n-3)/2 ab, bei n = 2 um -1/2. -/
theorem gamma_vs_n (n : ℕ) : gam n - n = ((n : ℝ) - 3) / 2 := by
  unfold gam; ring

theorem gamma_vs_n_two : gam 2 - 2 = -1 / 2 := by
  norm_num [gam]

/-- Für n ≥ 1 ist γ_n ≥ 0. -/
theorem gam_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ gam n := by
  unfold gam
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end

end KonfigurationsMetrikN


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
