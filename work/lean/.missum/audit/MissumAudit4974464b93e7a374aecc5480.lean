import Lean
import Mathlib
/-
Beweis: Bedingte Feldnorm und bedingte Dichte des rationalen Zustands Psi_0
Kapitel: 20
Baut auf: Bounce/Interferenz/InterferenzZustand; Konsistenz/Wahrscheinlichkeit/KonditionierteDichteFeld
Aussage: Für sigma > 0 und reelles alpha ist |(sigma - i phi)^2 + alpha^2|^2 = (sigma^2 + (phi+alpha)^2)(sigma^2 + (phi-alpha)^2), die Dichte R_0^2 = 4(sigma^2 + phi^2)/D ist über phi integrierbar mit N_0(alpha) = Integral von R_0^2 d phi = 2 pi (2 sigma^2 + alpha^2)/(sigma(sigma^2 + alpha^2)); die bedingte Dichte R_0^2/N_0 ist positiv und auf 1 normiert, für die skalierte Wellenfunktion sigma Psi_0 ist die Norm sigma^2 N_0, und bei sigma = 1 gelten N_0(0) = 4 pi, N_0(1) = 3 pi, N_0(2) = 12 pi/5 sowie die bedingten Dichten bei phi = 0: 1/pi, 1/(3 pi), 1/(15 pi).
-/



open MeasureTheory Real Filter Topology

noncomputable section

namespace BedingteNormRational

def P (σ α φ : ℝ) : ℝ := σ ^ 2 + (φ + α) ^ 2
def Pm (σ α φ : ℝ) : ℝ := σ ^ 2 + (φ - α) ^ 2

/-- Dichte R_0^2 bei festem alpha. -/
def dens (σ α φ : ℝ) : ℝ := 4 * (σ ^ 2 + φ ^ 2) / (P σ α φ * Pm σ α φ)

theorem P_pos (σ α φ : ℝ) (hσ : 0 < σ) : 0 < P σ α φ := by unfold P; positivity
theorem Pm_pos (σ α φ : ℝ) (hσ : 0 < σ) : 0 < Pm σ α φ := by unfold Pm; positivity

/-- Der Nenner D des Zustands faktorisiert. -/
theorem denominator_factor (σ α φ : ℝ) :
    Complex.normSq (((σ : ℂ) - (φ : ℂ) * Complex.I) ^ 2 + (α : ℂ) ^ 2) = P σ α φ * Pm σ α φ := by
  unfold P Pm
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

theorem dens_pos (σ α φ : ℝ) (hσ : 0 < σ) : 0 < dens σ α φ := by
  unfold dens
  have := P_pos σ α φ hσ; have := Pm_pos σ α φ hσ
  positivity

/-- Stammfunktion. -/
def K (σ α : ℝ) : ℝ := (2 * σ ^ 2 + α ^ 2) / (σ ^ 2 + α ^ 2)
def A (σ α : ℝ) : ℝ := -α / (σ ^ 2 + α ^ 2)

def F (σ α φ : ℝ) : ℝ :=
  K σ α / σ * (arctan ((φ + α) / σ) + arctan ((φ - α) / σ)) +
    A σ α / 2 * (log (P σ α φ) - log (Pm σ α φ))

theorem F_deriv (σ α φ : ℝ) (hσ : 0 < σ) : HasDerivAt (F σ α) (dens σ α φ) φ := by
  have hP := P_pos σ α φ hσ
  have hPm := Pm_pos σ α φ hσ
  have h1 : HasDerivAt (fun x => arctan ((x + α) / σ)) (1 / (1 + ((φ + α) / σ) ^ 2) * (1 / σ)) φ :=
    (Real.hasDerivAt_arctan _).comp φ (((hasDerivAt_id φ).add_const α).div_const σ)
  have h2 : HasDerivAt (fun x => arctan ((x - α) / σ)) (1 / (1 + ((φ - α) / σ) ^ 2) * (1 / σ)) φ :=
    (Real.hasDerivAt_arctan _).comp φ (((hasDerivAt_id φ).sub_const α).div_const σ)
  have h3 : HasDerivAt (fun x => P σ α x) (2 * (φ + α)) φ := by
    unfold P
    have := (((hasDerivAt_id φ).add_const α).pow 2).const_add (σ ^ 2)
    convert this using 1; simp
  have h4 : HasDerivAt (fun x => Pm σ α x) (2 * (φ - α)) φ := by
    unfold Pm
    have := (((hasDerivAt_id φ).sub_const α).pow 2).const_add (σ ^ 2)
    convert this using 1; simp
  have h := ((h1.add h2).const_mul (K σ α / σ)).add
    (((h3.log hP.ne').sub (h4.log hPm.ne')).const_mul (A σ α / 2))
  convert h using 1
  unfold dens K A
  simp only [P, Pm] at hP hPm ⊢
  have hs2 : 0 < σ ^ 2 + α ^ 2 := by positivity
  field_simp
  ring

theorem integrable_inv_shift (σ α : ℝ) (hσ : 0 < σ) :
    Integrable (fun φ : ℝ => (1 + ((φ + α) / σ) ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_div hσ.ne')
  have h2 := h.comp_add_right α
  exact h2

theorem dens_integrable (σ α : ℝ) (hσ : 0 < σ) : Integrable (dens σ α) := by
  have hg := ((integrable_inv_shift σ α hσ).add (integrable_inv_shift σ (-α) hσ)).const_mul
    (2 / σ ^ 2)
  refine hg.mono' ?_ ?_
  · have hc : Continuous (dens σ α) := by
      unfold dens
      refine Continuous.div (by fun_prop) (by unfold P Pm; fun_prop) ?_
      intro φ; exact (mul_pos (P_pos σ α φ hσ) (Pm_pos σ α φ hσ)).ne'
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall (fun φ => ?_)
    have hP := P_pos σ α φ hσ
    have hPm := Pm_pos σ α φ hσ
    rw [Real.norm_eq_abs, abs_of_pos (dens_pos σ α φ hσ)]
    have e1 : (1 + ((φ + α) / σ) ^ 2)⁻¹ = σ ^ 2 / P σ α φ := by
      unfold P; field_simp
    have e2 : (1 + ((φ + -α) / σ) ^ 2)⁻¹ = σ ^ 2 / Pm σ α φ := by
      unfold Pm; field_simp; ring
    simp only [Pi.add_apply]
    rw [e1, e2]
    unfold dens
    rw [div_le_iff₀ (mul_pos hP hPm)]
    have hrhs : 2 / σ ^ 2 * (σ ^ 2 / P σ α φ + σ ^ 2 / Pm σ α φ) * (P σ α φ * Pm σ α φ) =
        2 * (P σ α φ + Pm σ α φ) := by
      field_simp; ring
    rw [hrhs]
    unfold P Pm
    nlinarith [sq_nonneg α]

/-- Quotient P/Pm in der Variablen y = 1/phi. -/
def g (σ α y : ℝ) : ℝ := (σ ^ 2 * y ^ 2 + (1 + α * y) ^ 2) / (σ ^ 2 * y ^ 2 + (1 - α * y) ^ 2)

theorem g_cont (σ α : ℝ) : ContinuousAt (g σ α) 0 := by
  unfold g
  refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)

theorem ratio_eq (σ α φ : ℝ) (hσ : 0 < σ) (hφ : φ ≠ 0) :
    P σ α φ / Pm σ α φ = g σ α φ⁻¹ := by
  unfold P Pm g
  have hPm := Pm_pos σ α φ hσ
  unfold Pm at hPm
  have hd : σ ^ 2 * φ⁻¹ ^ 2 + (1 - α * φ⁻¹) ^ 2 ≠ 0 := by
    have : σ ^ 2 * φ⁻¹ ^ 2 + (1 - α * φ⁻¹) ^ 2 = (σ ^ 2 + (φ - α) ^ 2) / φ ^ 2 := by
      field_simp
    rw [this]; exact div_ne_zero hPm.ne' (pow_ne_zero 2 hφ)
  rw [div_eq_div_iff hPm.ne' hd]
  field_simp

theorem log_diff_tendsto (σ α : ℝ) (hσ : 0 < σ) (l : Filter ℝ)
    (hl : Tendsto (fun φ : ℝ => φ⁻¹) l (𝓝 0)) (hne : ∀ᶠ φ in l, φ ≠ 0) :
    Tendsto (fun φ => log (P σ α φ) - log (Pm σ α φ)) l (𝓝 0) := by
  have h1 : Tendsto (fun φ : ℝ => g σ α φ⁻¹) l (𝓝 1) := by
    have := (g_cont σ α).tendsto.comp hl
    rwa [show g σ α 0 = 1 by simp [g]] at this
  have h2 := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto).comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [hne] with φ hφ
  simp only [Function.comp]
  rw [← ratio_eq σ α φ hσ hφ, Real.log_div (P_pos σ α φ hσ).ne' (Pm_pos σ α φ hσ).ne']

theorem F_top (σ α : ℝ) (hσ : 0 < σ) :
    Tendsto (F σ α) atTop (𝓝 (K σ α / σ * (π / 2 + π / 2) + A σ α / 2 * 0)) := by
  have ha : Tendsto (fun φ => arctan ((φ + α) / σ)) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right _ α tendsto_id).atTop_div_const hσ)
  have hb : Tendsto (fun φ => arctan ((φ - α) / σ)) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right _ (-α) tendsto_id).atTop_div_const hσ)
  have hlog := log_diff_tendsto σ α hσ atTop tendsto_inv_atTop_zero
    (eventually_ne_atTop 0)
  exact ((ha.add hb).const_mul (K σ α / σ)).add (hlog.const_mul (A σ α / 2))

theorem F_bot (σ α : ℝ) (hσ : 0 < σ) :
    Tendsto (F σ α) atBot (𝓝 (K σ α / σ * (-(π / 2) + -(π / 2)) + A σ α / 2 * 0)) := by
  have ha : Tendsto (fun φ => arctan ((φ + α) / σ)) atBot (𝓝 (-(π / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atBot_add_const_right _ α tendsto_id).atBot_div_const hσ)
  have hb : Tendsto (fun φ => arctan ((φ - α) / σ)) atBot (𝓝 (-(π / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atBot_add_const_right _ (-α) tendsto_id).atBot_div_const hσ)
  have hlog := log_diff_tendsto σ α hσ atBot tendsto_inv_atBot_zero
    (eventually_ne_atBot 0)
  exact ((ha.add hb).const_mul (K σ α / σ)).add (hlog.const_mul (A σ α / 2))

/-- Geschlossene Form der bedingten Norm N_0(alpha). -/
theorem N0_closed (σ α : ℝ) (hσ : 0 < σ) :
    ∫ φ, dens σ α φ = 2 * π * (2 * σ ^ 2 + α ^ 2) / (σ * (σ ^ 2 + α ^ 2)) := by
  rw [integral_of_hasDerivAt_of_tendsto (fun φ => F_deriv σ α φ hσ) (dens_integrable σ α hσ)
    (F_bot σ α hσ) (F_top σ α hσ)]
  unfold K
  have hs2 : 0 < σ ^ 2 + α ^ 2 := by positivity
  field_simp
  ring

theorem cond_normalized (σ α : ℝ) (hσ : 0 < σ) :
    ∫ φ, dens σ α φ / (∫ ψ, dens σ α ψ) = 1 := by
  rw [integral_div]
  rw [N0_closed σ α hσ]
  have : 0 < 2 * π * (2 * σ ^ 2 + α ^ 2) / (σ * (σ ^ 2 + α ^ 2)) := by positivity
  exact div_self this.ne'

theorem cond_pos (σ α φ : ℝ) (hσ : 0 < σ) : 0 < dens σ α φ / (∫ ψ, dens σ α ψ) := by
  rw [N0_closed σ α hσ]
  have := dens_pos σ α φ hσ
  positivity

theorem scaled_norm (σ α : ℝ) (hσ : 0 < σ) :
    ∫ φ, σ ^ 2 * dens σ α φ = σ ^ 2 * (2 * π * (2 * σ ^ 2 + α ^ 2) / (σ * (σ ^ 2 + α ^ 2))) := by
  rw [integral_const_mul, N0_closed σ α hσ]

theorem values :
    ∫ φ, dens 1 0 φ = 4 * π ∧ ∫ φ, dens 1 1 φ = 3 * π ∧ ∫ φ, dens 1 2 φ = 12 * π / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [N0_closed _ _ one_pos] <;> ring

theorem cond_values :
    dens 1 0 0 / (∫ ψ, dens 1 0 ψ) = 1 / π ∧
    dens 1 1 0 / (∫ ψ, dens 1 1 ψ) = 1 / (3 * π) ∧
    dens 1 2 0 / (∫ ψ, dens 1 2 ψ) = 1 / (15 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> rw [N0_closed _ _ one_pos] <;> unfold dens P Pm <;> field_simp <;> ring

end BedingteNormRational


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
