import Lean
import Mathlib
/-
Beweis: Momente der Vakuumkoordinaten
Kapitel: 14
Baut auf: Konsistenz/Lokal/LocalVariance
Aussage: Für eine Vakuummode mit Frequenz omega > 0 ist die Born-Dichte die Normalverteilung mit Varianz 1/(2 omega); es gelten E[q^2] = 1/(2 omega), E[q^4] = 3/(4 omega^2), E[V_a] = omega/4 und E[V_a^2] - E[V_a]^2 = omega^2/8 für V_a = omega^2 q^2/2.
-/



/-! Gaussian moments from the moment generating function of `gaussianReal`.
Independence of the modes and the summation over the cutoff lattice are
treated in `LocalVariance`; this file supplies the single-mode moments. -/
namespace GaussMomente
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Born density of the mode ground state: `|psi_0(q)|^2 = sqrt(omega/pi) exp(-omega q^2)`
equals the normal density with mean `0` and variance `1/(2 omega)`. -/
theorem born_density_gaussian (ω : ℝ) (hω : 0 < ω) (q : ℝ) :
    gaussianPDFReal 0 (1 / (2 * ω)).toNNReal q = sqrt (ω / π) * exp (-ω * q ^ 2) := by
  have hv : ((1 / (2 * ω)).toNNReal : ℝ) = 1 / (2 * ω) := Real.coe_toNNReal _ (by positivity)
  have hs : (√(2 * π * (1 / (2 * ω))))⁻¹ = sqrt (ω / π) := by
    rw [show 2 * π * (1 / (2 * ω)) = π / ω by field_simp]
    rw [sqrt_div' π (le_of_lt hω), sqrt_div' ω pi_pos.le]
    have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hsω : sqrt ω ≠ 0 := (sqrt_pos.mpr hω).ne'
    field_simp
  have he : -(q - 0) ^ 2 / (2 * (1 / (2 * ω))) = -ω * q ^ 2 := by
    rw [sub_zero]
    field_simp
  rw [gaussianPDFReal_def, hv, hs, he]

theorem mgf_deriv1 (v t : ℝ) :
    HasDerivAt (fun s => exp (0 * s + v * s ^ 2 / 2)) (v * t * exp (0 * t + v * t ^ 2 / 2)) t := by
  have h := (((hasDerivAt_id t).const_mul 0).add
    ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2)).exp
  exact h.congr_deriv (by simp only [id, Pi.pow_apply, Pi.add_apply]; ring)

theorem mgf_deriv2 (v t : ℝ) :
    HasDerivAt (fun s => v * s * exp (0 * s + v * s ^ 2 / 2))
      ((v + v ^ 2 * t ^ 2) * exp (0 * t + v * t ^ 2 / 2)) t := by
  have h := ((hasDerivAt_id t).const_mul v).mul (mgf_deriv1 v t)
  exact h.congr_deriv (by simp only [id, Pi.pow_apply, Pi.add_apply]; ring)

theorem mgf_deriv3 (v t : ℝ) :
    HasDerivAt (fun s => (v + v ^ 2 * s ^ 2) * exp (0 * s + v * s ^ 2 / 2))
      ((3 * v ^ 2 * t + v ^ 3 * t ^ 3) * exp (0 * t + v * t ^ 2 / 2)) t := by
  have h := ((((hasDerivAt_id t).pow 2).const_mul (v ^ 2)).const_add v).mul (mgf_deriv1 v t)
  exact h.congr_deriv (by simp only [id, Pi.pow_apply, Pi.add_apply]; ring)

theorem mgf_deriv4 (v t : ℝ) :
    HasDerivAt (fun s => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * exp (0 * s + v * s ^ 2 / 2))
      ((3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * exp (0 * t + v * t ^ 2 / 2)) t := by
  have h := ((((hasDerivAt_id t).const_mul (3 * v ^ 2)).add
    (((hasDerivAt_id t).pow 3).const_mul (v ^ 3)))).mul (mgf_deriv1 v t)
  exact h.congr_deriv (by simp only [id, Pi.pow_apply, Pi.add_apply]; ring)

theorem zero_mem_interior (v : ℝ≥0) :
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
  rw [integrableExpSet_id_gaussianReal]
  simp

/-- Second moment of the centered normal law: `E[q^2] = v`. -/
theorem second_moment (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior v) 2
  rw [mgf_id_gaussianReal] at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  have e1 : deriv (fun s => exp (0 * s + (v : ℝ) * s ^ 2 / 2)) =
      fun s => v * s * exp (0 * s + v * s ^ 2 / 2) := funext fun s => (mgf_deriv1 v s).deriv
  rw [e1, (mgf_deriv2 v 0).deriv] at h
  have h' : (∫ x, (id ^ 2) x ∂(gaussianReal 0 v)) = v := by
    rw [← h]
    simp
  simpa using h'

/-- Fourth moment of the centered normal law: `E[q^4] = 3 v^2`. -/
theorem fourth_moment (v : ℝ≥0) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior v) 4
  rw [mgf_id_gaussianReal] at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  have e1 : deriv (fun s => exp (0 * s + (v : ℝ) * s ^ 2 / 2)) =
      fun s => v * s * exp (0 * s + v * s ^ 2 / 2) := funext fun s => (mgf_deriv1 v s).deriv
  have e2 : deriv (fun s => (v : ℝ) * s * exp (0 * s + v * s ^ 2 / 2)) =
      fun s => (v + v ^ 2 * s ^ 2) * exp (0 * s + v * s ^ 2 / 2) :=
    funext fun s => (mgf_deriv2 v s).deriv
  have e3 : deriv (fun s => ((v : ℝ) + v ^ 2 * s ^ 2) * exp (0 * s + v * s ^ 2 / 2)) =
      fun s => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * exp (0 * s + v * s ^ 2 / 2) :=
    funext fun s => (mgf_deriv3 v s).deriv
  rw [e1, e2, e3, (mgf_deriv4 v 0).deriv] at h
  have h' : (∫ x, (id ^ 4) x ∂(gaussianReal 0 v)) = 3 * (v : ℝ) ^ 2 := by
    rw [← h]
    simp
  simpa using h'

/-- Mode moments for variance `1/(2 omega)`. -/
theorem mode_moments (ω : ℝ) (hω : 0 < ω) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal) = 1 / (2 * ω) ∧
    ∫ x, x ^ 4 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal) = 3 / (4 * ω ^ 2) := by
  have hv : ((1 / (2 * ω)).toNNReal : ℝ) = 1 / (2 * ω) := Real.coe_toNNReal _ (by positivity)
  constructor
  · rw [second_moment, hv]
  · rw [fourth_moment, hv]
    field_simp
    ring

/-- Mean and variance of the mode potential `V_a = omega^2 q^2 / 2`. -/
theorem mode_potential_mean_variance (ω : ℝ) (hω : 0 < ω) :
    ∫ x, ω ^ 2 * x ^ 2 / 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal) = ω / 4 ∧
    (∫ x, (ω ^ 2 * x ^ 2 / 2) ^ 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal)) -
      (∫ x, ω ^ 2 * x ^ 2 / 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal)) ^ 2 = ω ^ 2 / 8 := by
  obtain ⟨h2, h4⟩ := mode_moments ω hω
  have hm : ∫ x, ω ^ 2 * x ^ 2 / 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal) = ω / 4 := by
    simp_rw [mul_div_assoc]
    rw [integral_const_mul, integral_div, h2]
    field_simp
    ring
  have hsq : ∫ x, (ω ^ 2 * x ^ 2 / 2) ^ 2 ∂(gaussianReal 0 (1 / (2 * ω)).toNNReal) =
      3 * ω ^ 2 / 16 := by
    have hfun : (fun x : ℝ => (ω ^ 2 * x ^ 2 / 2) ^ 2) = fun x => ω ^ 4 / 4 * x ^ 4 := by
      funext x
      ring
    rw [hfun, integral_const_mul, h4]
    field_simp
    ring
  refine ⟨hm, ?_⟩
  rw [hsq, hm]
  ring

end
end GaussMomente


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
