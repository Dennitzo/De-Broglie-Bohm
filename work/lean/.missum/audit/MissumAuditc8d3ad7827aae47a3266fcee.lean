import Lean
import Mathlib
/-
Beweis: Explizites Nichtgleichgewichts-Gaußbeispiel
Kapitel: 2
Baut auf: Basis/Gleichgewicht/Aequivarianz; Basis/Gleichgewicht/EntropyTransport; Basis/Gauss/GausspaketBahn
Aussage: Für die Anfangsdichten rho0 = N(0,4) und q0 = N(0,1/2) gilt rho0(x)/q0(x) = exp(7 x^2/8)/sqrt(8); unter dem Fluss x(t) = J(t) x0 mit J > 0 und dem Transport f(x,t) = f0(x/J)/J bleibt der Quotient auf jeder Bahn gleich seinem Anfangswert, und die feinkörnige relative Entropie ist H = Integral rho0 log(rho0/q0) = (8 - 1 - log 8)/2.
-/



namespace NichtgleichgewichtGauss

open ProbabilityTheory MeasureTheory Real

noncomputable section

/-- Ensembledichte N(0,4) und Born-Dichte N(0,1/2). -/
def rho0 : ℝ → ℝ := gaussianPDFReal 0 4
def q0 : ℝ → ℝ := gaussianPDFReal 0 (1 / 2)

theorem log_ratio (x : ℝ) : log (rho0 x / q0 x) = 7 / 8 * x ^ 2 - log 8 / 2 := by
  have h8 : sqrt (2 * π * 4) = sqrt 8 * sqrt π := by
    rw [← sqrt_mul (by norm_num)]
    ring_nf
  have h1 : sqrt (2 * π * (1 / 2)) = sqrt π := by
    ring_nf
  unfold rho0 q0
  simp only [gaussianPDFReal_def]
  push_cast
  rw [h8, h1]
  have hπ : 0 < sqrt π := sqrt_pos.mpr pi_pos
  have h8p : 0 < sqrt 8 := by positivity
  have hratio : (sqrt 8 * sqrt π)⁻¹ * exp (-(x - 0) ^ 2 / (2 * 4)) /
      ((sqrt π)⁻¹ * exp (-(x - 0) ^ 2 / (2 * (1 / 2))))
      = exp (7 / 8 * x ^ 2) / sqrt 8 := by
    rw [div_eq_div_iff (by positivity) h8p.ne']
    have he : exp (7 / 8 * x ^ 2) = exp (-(x - 0) ^ 2 / (2 * 4)) /
        exp (-(x - 0) ^ 2 / (2 * (1 / 2))) := by
      rw [← exp_sub]
      congr 1
      ring
    rw [he]
    field_simp
  rw [hratio, log_div (exp_pos _).ne' h8p.ne', log_exp, log_sqrt (by norm_num)]

/-- Quotient in geschlossener Form. -/
theorem ratio_formula (x : ℝ) : rho0 x / q0 x = exp (7 / 8 * x ^ 2) / sqrt 8 := by
  have hpos : 0 < rho0 x / q0 x := by
    unfold rho0 q0
    exact div_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (gaussianPDFReal_pos _ _ _ (by norm_num))
  have hpos2 : 0 < exp (7 / 8 * x ^ 2) / sqrt 8 := by positivity
  apply log_injOn_pos hpos hpos2
  rw [log_ratio, log_div (exp_pos _).ne' (by positivity), log_exp, log_sqrt (by norm_num)]

/-- Transport f(x,t) = f0(x/J)/J: auf der Bahn x = J x0 ist der Quotient gleich dem Anfangsquotienten. -/
theorem ratio_along_flow (f0 g0 : ℝ → ℝ) (J x0 : ℝ) (hJ : 0 < J) :
    (f0 (J * x0 / J) / J) / (g0 (J * x0 / J) / J) = f0 x0 / g0 x0 := by
  have hJ' : J ≠ 0 := hJ.ne'
  rw [mul_div_cancel_left₀ x0 hJ']
  by_cases hg : g0 x0 = 0
  · simp [hg]
  · field_simp

/-- Zweites Moment von N(0,4). -/
theorem second_moment : ∫ x, x ^ 2 ∂gaussianReal 0 4 = 4 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 4)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq] at hv
  rw [integral_id_gaussianReal] at hv
  simpa using hv

/-- Feinkörnige relative Entropie H = (8 - 1 - log 8)/2. -/
theorem relative_entropy :
    ∫ x, rho0 x * log (rho0 x / q0 x) = (8 - 1 - log 8) / 2 := by
  have h4 : (4 : NNReal) ≠ 0 := by norm_num
  have hconv : ∫ x, rho0 x * log (rho0 x / q0 x) =
      ∫ x, (7 / 8 * x ^ 2 - log 8 / 2) ∂gaussianReal 0 4 := by
    rw [integral_gaussianReal_eq_integral_smul h4]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [smul_eq_mul, log_ratio]
    rfl
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 4) :=
    (memLp_id_gaussianReal (μ := 0) (v := 4) 2).integrable_sq
  rw [hconv, integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul,
    second_moment, integral_const]
  simp
  ring

end

end NichtgleichgewichtGauss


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
