import Lean
import Mathlib
/-
Beweis: Konditionierte Felddichte und schwache Dirac-Observablen
Kapitel: 14
Baut auf: Konsistenz/Wahrscheinlichkeit/ConditionalNormalization
Aussage: Bei festgehaltener Metrik ist rho(phi | g) = P(g, phi) / int P(g, .) d mu_g genau dann auf eins normiert, wenn der Nenner nicht verschwindet, und für positiven Nenner eine nichtnegative Wahrscheinlichkeitsdichte; für eine auf dem Produkt integrierbare Dichte liefert der Satz von Fubini die Marginale der Geometrie und die Zerlegung P = p_G rho; die starke Bedingung {O, C} = 0 impliziert die schwache {O, C} = 0 auf C = 0, aber nicht umgekehrt (Zeuge O = q p, C = p).
-/



/-! Conditioning on a fixed metric: normalization runs over the field variable
with a given measure `mu_g` on the field configuration space. No infinite
dimensional measure is constructed; `mu_g` is an arbitrary measure, which is
exactly the regularization input the text requires. -/
namespace KonditionierteDichteFeld
noncomputable section
open MeasureTheory

section Konditionierung
variable {F : Type*} [MeasurableSpace F]

/-- Conditional density at fixed metric. -/
def condDensity (μ : Measure F) (P : F → ℝ) (φ : F) : ℝ := P φ / ∫ ψ, P ψ ∂μ

/-- With a nonzero denominator the conditional density is normalized over the field. -/
theorem condDensity_normalized (μ : Measure F) (P : F → ℝ) (hZ : (∫ ψ, P ψ ∂μ) ≠ 0) :
    ∫ φ, condDensity μ P φ ∂μ = 1 := by
  unfold condDensity
  rw [integral_div]
  exact div_self hZ

/-- Normalization fails without a nonzero denominator (e.g. a non-integrable or
vanishing `P`): normalizability forces `int P d mu != 0`. -/
theorem normalization_needs_denominator (μ : Measure F) (P : F → ℝ)
    (h : ∫ φ, condDensity μ P φ ∂μ = 1) : (∫ ψ, P ψ ∂μ) ≠ 0 := by
  intro hZ
  unfold condDensity at h
  rw [hZ] at h
  simp at h

/-- For nonnegative `P` and positive denominator the density is nonnegative. -/
theorem condDensity_nonneg (μ : Measure F) (P : F → ℝ) (hP : ∀ φ, 0 ≤ P φ)
    (hZ : 0 < ∫ ψ, P ψ ∂μ) (φ : F) : 0 ≤ condDensity μ P φ :=
  div_nonneg (hP φ) hZ.le

/-- Witness: a non-integrable `P` has no normalizable conditional density. -/
theorem nonintegrable_not_normalizable (μ : Measure F) (P : F → ℝ)
    (hP : ¬ Integrable P μ) : ∫ φ, condDensity μ P φ ∂μ ≠ 1 := by
  intro h
  exact normalization_needs_denominator μ P h (integral_undef hP)

end Konditionierung

section Fubini
variable {G F : Type*} [MeasurableSpace G] [MeasurableSpace F]

/-- Marginal density of the geometry: integrate over the field. -/
def marginal (ν : Measure F) (P : G × F → ℝ) (g : G) : ℝ := ∫ φ, P (g, φ) ∂ν

/-- Fubini: for `P` integrable on the product the marginal of the geometry
integrates to the total integral. -/
theorem marginal_total (μ : Measure G) (ν : Measure F) [SFinite μ] [SFinite ν]
    (P : G × F → ℝ) (hP : Integrable P (μ.prod ν)) :
    ∫ g, marginal ν P g ∂μ = ∫ z, P z ∂(μ.prod ν) := by
  rw [integral_prod P hP]
  rfl

/-- A normalized joint density has a normalized marginal of the geometry. -/
theorem marginal_normalized (μ : Measure G) (ν : Measure F) [SFinite μ] [SFinite ν]
    (P : G × F → ℝ) (hP : Integrable P (μ.prod ν)) (h1 : ∫ z, P z ∂(μ.prod ν) = 1) :
    ∫ g, marginal ν P g ∂μ = 1 := by
  rw [marginal_total μ ν P hP, h1]

/-- Chain rule `P(g, phi) = p_G(g) rho(phi | g)` where the marginal is nonzero,
and `rho(. | g)` is normalized over the field. -/
theorem joint_factorization (ν : Measure F) (P : G × F → ℝ) (g : G)
    (hg : marginal ν P g ≠ 0) :
    (∀ φ, P (g, φ) = marginal ν P g * condDensity ν (fun ψ => P (g, ψ)) φ) ∧
    ∫ φ, condDensity ν (fun ψ => P (g, ψ)) φ ∂ν = 1 := by
  refine ⟨fun φ => ?_, condDensity_normalized ν _ hg⟩
  unfold condDensity
  rw [show (∫ ψ, P (g, ψ) ∂ν) = marginal ν P g from rfl]
  field_simp

end Fubini

section Dirac

/-- Canonical bracket on the phase space `(q, p)`. -/
def pb (O C : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  deriv (fun x => O x p) q * deriv (fun y => C q y) p -
    deriv (fun y => O q y) p * deriv (fun x => C x p) q

/-- Strong vanishing implies weak vanishing on the constraint surface. -/
theorem strong_implies_weak (O C : ℝ → ℝ → ℝ) (h : ∀ q p, pb O C q p = 0) :
    ∀ q p, C q p = 0 → pb O C q p = 0 :=
  fun q p _ => h q p

/-- For `O = q p` and `C = p` the bracket equals the constraint: `{O, C} = C`. -/
theorem witness_bracket (q p : ℝ) : pb (fun x y => x * y) (fun _ y => y) q p = p := by
  unfold pb
  have h1 : deriv (fun x => x * p) q = p := by
    simpa using ((hasDerivAt_id q).mul_const p).deriv
  have h2 : deriv (fun y : ℝ => y) p = 1 := deriv_id p
  have h3 : deriv (fun y => q * y) p = q := by
    simpa using ((hasDerivAt_id p).const_mul q).deriv
  have h4 : deriv (fun _ : ℝ => p) q = 0 := deriv_const q p
  rw [h1, h2, h3, h4]
  ring

/-- The witness is a weak but not a strong Dirac observable. -/
theorem weak_not_strong :
    (∀ q p, p = 0 → pb (fun x y => x * y) (fun _ y => y) q p = 0) ∧
    ¬ (∀ q p, pb (fun x y => x * y) (fun _ y => y) q p = 0) := by
  refine ⟨fun q p hp => by rw [witness_bracket, hp], fun h => ?_⟩
  have h1 := h 0 1
  rw [witness_bracket] at h1
  norm_num at h1

end Dirac

end
end KonditionierteDichteFeld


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
