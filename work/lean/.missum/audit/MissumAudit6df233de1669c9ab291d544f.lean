import Lean
import Mathlib
/-
Beweis: Partialbruchstruktur und schwere Schwänze der bedingten Felddichte
Kapitel: 23
Baut auf: Konsistenz/Wahrscheinlichkeit/BedingteNormRational
Aussage: Für sigma > 0, reelles alpha, A = sigma^2 - alpha^2 und nu = 2 sigma alpha ist der Nenner (sigma^2 + alpha^2 - phi^2)^2 + 4 sigma^2 phi^2 = (phi^2 + A)^2 + nu^2 und der Zähler 4(phi^2 + sigma^2) = 4[(phi^2 + A) + alpha^2]; es gilt (alpha +- i sigma)^2 = -A +- i nu und (P)/(P^2 + nu^2) = (1/2)[1/(P - i nu) + 1/(P + i nu)]; die Dichte R_0^2 = 4(sigma^2 + phi^2)/((sigma^2 + (phi+alpha)^2)(sigma^2 + (phi-alpha)^2)) erfüllt phi^2 R_0^2 -> 4 für phi -> unendlich (kein Faktor sigma^2), und für jedes reelle p >= 1 ist |phi|^p R_0^2 auf (1, unendlich) nicht integrierbar, die absoluten Momente divergieren also.
-/



namespace BedingteNormSchwaenze

open Real MeasureTheory Filter Topology

noncomputable section

def dens (σ α φ : ℝ) : ℝ :=
  4 * (σ ^ 2 + φ ^ 2) / ((σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2))

theorem denominator_shift (σ α φ : ℝ) :
    (σ ^ 2 + α ^ 2 - φ ^ 2) ^ 2 + 4 * σ ^ 2 * φ ^ 2
      = (φ ^ 2 + (σ ^ 2 - α ^ 2)) ^ 2 + (2 * σ * α) ^ 2 ∧
    (σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2)
      = (φ ^ 2 + (σ ^ 2 - α ^ 2)) ^ 2 + (2 * σ * α) ^ 2 := by
  constructor <;> ring

theorem numerator_split (σ α φ : ℝ) :
    4 * (φ ^ 2 + σ ^ 2) = 4 * ((φ ^ 2 + (σ ^ 2 - α ^ 2)) + α ^ 2) := by ring

theorem roots (σ α : ℝ) :
    ((α : ℂ) + Complex.I * σ) ^ 2 = -((σ : ℂ) ^ 2 - (α : ℂ) ^ 2) + Complex.I * (2 * σ * α) ∧
      ((α : ℂ) - Complex.I * σ) ^ 2
        = -((σ : ℂ) ^ 2 - (α : ℂ) ^ 2) - Complex.I * (2 * σ * α) := by
  constructor <;> linear_combination ((σ : ℂ) ^ 2) * Complex.I_sq

theorem partial_fraction (P ν : ℝ) (hν : ν ≠ 0) :
    ((P / (P ^ 2 + ν ^ 2) : ℝ) : ℂ)
      = (1 / 2) * (1 / ((P : ℂ) - Complex.I * ν) + 1 / ((P : ℂ) + Complex.I * ν)) := by
  have hpos : P ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have h1 : (P : ℂ) - Complex.I * ν ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hν this
  have h2 : (P : ℂ) + Complex.I * ν ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hν this
  have hprod : ((P : ℂ) - Complex.I * ν) * ((P : ℂ) + Complex.I * ν) = ((P ^ 2 + ν ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(ν : ℂ) ^ 2) * Complex.I_sq
  have hc : ((P ^ 2 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
  rw [Complex.ofReal_div, ← hprod]
  field_simp
  ring

def H (σ α y : ℝ) : ℝ :=
  4 * (σ ^ 2 * y ^ 2 + 1) / ((σ ^ 2 * y ^ 2 + (1 + α * y) ^ 2) * (σ ^ 2 * y ^ 2 + (1 - α * y) ^ 2))

theorem H_cont (σ α : ℝ) : ContinuousAt (H σ α) 0 := by
  unfold H
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · norm_num

theorem H_zero (σ α : ℝ) : H σ α 0 = 4 := by norm_num [H]

theorem sq_dens_eq (σ α φ : ℝ) (hφ : φ ≠ 0) : φ ^ 2 * dens σ α φ = H σ α φ⁻¹ := by
  unfold dens H
  have h1 : 0 < σ ^ 2 + (φ + α) ^ 2 ∨ σ ^ 2 + (φ + α) ^ 2 = 0 := by
    rcases (add_nonneg (sq_nonneg σ) (sq_nonneg (φ + α))).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have e1 : σ ^ 2 * φ⁻¹ ^ 2 + (1 + α * φ⁻¹) ^ 2 = (σ ^ 2 + (φ + α) ^ 2) / φ ^ 2 := by
    field_simp
  have e2 : σ ^ 2 * φ⁻¹ ^ 2 + (1 - α * φ⁻¹) ^ 2 = (σ ^ 2 + (φ - α) ^ 2) / φ ^ 2 := by
    field_simp
  have e3 : σ ^ 2 * φ⁻¹ ^ 2 + 1 = (σ ^ 2 + φ ^ 2) / φ ^ 2 := by
    field_simp
  rw [e1, e2, e3]
  rcases h1 with h1 | h1
  · have h2 : 0 < σ ^ 2 + (φ - α) ^ 2 ∨ σ ^ 2 + (φ - α) ^ 2 = 0 := by
      rcases (add_nonneg (sq_nonneg σ) (sq_nonneg (φ - α))).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    rcases h2 with h2 | h2
    · field_simp
    · rw [h2]
      simp
  · rw [h1]
    simp

/-- phi^2 R_0^2 -> 4 für phi -> unendlich. -/
theorem tail_asymptotic (σ α : ℝ) : Tendsto (fun φ => φ ^ 2 * dens σ α φ) atTop (𝓝 4) := by
  have h := (H_cont σ α).tendsto.comp tendsto_inv_atTop_zero
  rw [H_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  exact (sq_dens_eq σ α φ hφ.ne').symm

/-- Untere Schranke R_0^2 >= 4/(C^2 phi^2) für phi >= 1 mit C = sigma^2 + (|alpha| + 1)^2. -/
theorem dens_lower (σ α φ : ℝ) (hσ : 0 < σ) (hφ : 1 ≤ φ) :
    4 / ((σ ^ 2 + (|α| + 1) ^ 2) ^ 2 * φ ^ 2) ≤ dens σ α φ := by
  set C := σ ^ 2 + (|α| + 1) ^ 2 with hC
  have hφ0 : 0 < φ := by linarith
  have hC0 : 0 < C := by positivity
  have hφ2 : 1 ≤ φ ^ 2 := by nlinarith
  have hb1 : σ ^ 2 + (φ + α) ^ 2 ≤ C * φ ^ 2 := by
    have : (φ + α) ^ 2 ≤ ((|α| + 1) * φ) ^ 2 := by
      apply sq_le_sq'
      · nlinarith [neg_abs_le α, le_abs_self α, abs_nonneg α,
          mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hφ)]
      · nlinarith [neg_abs_le α, le_abs_self α, abs_nonneg α,
          mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hφ)]
    have hs : σ ^ 2 ≤ σ ^ 2 * φ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hφ2 (sq_nonneg σ)]
    rw [hC]
    nlinarith
  have hb2 : σ ^ 2 + (φ - α) ^ 2 ≤ C * φ ^ 2 := by
    have : (φ - α) ^ 2 ≤ ((|α| + 1) * φ) ^ 2 := by
      apply sq_le_sq'
      · nlinarith [neg_abs_le α, le_abs_self α, abs_nonneg α,
          mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hφ)]
      · nlinarith [neg_abs_le α, le_abs_self α, abs_nonneg α,
          mul_nonneg (abs_nonneg α) (sub_nonneg.mpr hφ)]
    have hs : σ ^ 2 ≤ σ ^ 2 * φ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hφ2 (sq_nonneg σ)]
    rw [hC]
    nlinarith
  have hP : 0 < σ ^ 2 + (φ + α) ^ 2 := by positivity
  have hQ : 0 < σ ^ 2 + (φ - α) ^ 2 := by positivity
  have hden : (σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2) ≤ C ^ 2 * φ ^ 4 := by
    calc (σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2) ≤ (C * φ ^ 2) * (C * φ ^ 2) :=
          mul_le_mul hb1 hb2 hQ.le (by positivity)
      _ = C ^ 2 * φ ^ 4 := by ring
  unfold dens
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : 4 * φ ^ 2 ≤ 4 * (σ ^ 2 + φ ^ 2) := by nlinarith [sq_nonneg σ]
  calc 4 * ((σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2)) ≤ 4 * (C ^ 2 * φ ^ 4) := by
        linarith
    _ = 4 * φ ^ 2 * (C ^ 2 * φ ^ 2) := by ring
    _ ≤ 4 * (σ ^ 2 + φ ^ 2) * (C ^ 2 * φ ^ 2) := by
        apply mul_le_mul_of_nonneg_right hn (by positivity)

theorem dens_cont (σ α : ℝ) (hσ : 0 < σ) : Continuous (dens σ α) := by
  unfold dens
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro φ
  have : 0 < (σ ^ 2 + (φ + α) ^ 2) * (σ ^ 2 + (φ - α) ^ 2) := by positivity
  exact this.ne'

/-- Absolute Momente divergieren: |phi|^p R_0^2 ist für p >= 1 auf (1, unendlich) nicht integrierbar. -/
theorem moments_diverge (σ α p : ℝ) (hσ : 0 < σ) (hp : 1 ≤ p) :
    ¬ IntegrableOn (fun φ => |φ| ^ p * dens σ α φ) (Set.Ioi 1) := by
  intro hI
  set C := σ ^ 2 + (|α| + 1) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hdom : IntegrableOn (fun φ : ℝ => 4 / C ^ 2 * φ⁻¹) (Set.Ioi 1) := by
    refine Integrable.mono' hI (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun φ hφ => ?_)
    have hφ1 : 1 ≤ φ := le_of_lt hφ
    have hφ0 : 0 < φ := by linarith
    have hpow : φ ≤ |φ| ^ p := by
      rw [abs_of_pos hφ0]
      have := Real.rpow_le_rpow_of_exponent_le hφ1 hp
      rwa [Real.rpow_one] at this
    have hl := dens_lower σ α φ hσ hφ1
    have hpos : 0 < 4 / C ^ 2 * φ⁻¹ := by positivity
    rw [Real.norm_of_nonneg hpos.le]
    calc 4 / C ^ 2 * φ⁻¹ = φ * (4 / (C ^ 2 * φ ^ 2)) := by
          field_simp
      _ ≤ |φ| ^ p * dens σ α φ := by
          apply mul_le_mul hpow hl (by positivity) (by positivity)
  have hinv : IntegrableOn (fun φ : ℝ => φ⁻¹) (Set.Ioi 1) := by
    have := hdom.const_mul (C ^ 2 / 4)
    refine this.congr (Filter.Eventually.of_forall (fun φ => ?_))
    show C ^ 2 / 4 * (4 / C ^ 2 * φ⁻¹) = φ⁻¹
    field_simp
  exact not_integrableOn_Ioi_inv hinv

end

end BedingteNormSchwaenze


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
