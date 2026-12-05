import Lean
import Mathlib
/-
Beweis: Skalarsektor der Klammer in der Zweitableitungsfamilie
Kapitel: 14
Baut auf: Konsistenz/Lokal/LocalDispersion
Aussage: Für den Skalarsektor von H[N] mit konstanten Koeffizienten C und D, glatter Lapse N, M, positiver Volumendichte und symmetrischer inverser Metrik ist die Dichte der kanonischen Klammer gleich C D mal der Dichte von D_phi[w] mit w^i = h^ij (N d_j M - M d_j N); das Potential U fällt heraus, und mit den unabhängigen Sektoren folgt die klassische Algebra genau für AB = CD = 1.
-/



/-! Pointwise core of the scalar-sector bracket. The functional derivatives
after integration by parts are written as the densities
`E_N = -D div(N F) + N sqrt(h) U'` and `P_N = C N Pi / sqrt(h)`, where
`F^i = sqrt(h) h^ij d_j phi`. Directional derivatives along the coordinate
axes are taken with `HasDerivAt`. The gravitational sector (curvature
variation) is not formalized here. -/
namespace SkalarsektorKlammer
noncomputable section
open scoped BigOperators

/-- Coordinate line through `x` in direction `i`. -/
def line {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  x + t • Pi.single i (1 : ℝ)

/-- Product rule for the flux term along one coordinate direction. -/
theorem flux_product_deriv {n : ℕ} (N : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (dN dG : ℝ)
    (hN : HasDerivAt (fun t => N (line x i t)) dN 0)
    (hG : HasDerivAt (fun t => G (line x i t)) dG 0) :
    deriv (fun t => N (line x i t) * G (line x i t)) 0 = dN * G x + N x * dG := by
  have h := (hN.mul hG).deriv
  simpa [line] using h

/-- The two lapse weights cancel the second derivatives of the flux. -/
theorem lapse_flux_cancellation {n : ℕ} (N M : (Fin n → ℝ) → ℝ)
    (F : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (dN dM dF : Fin n → ℝ)
    (hN : ∀ i, HasDerivAt (fun t => N (line x i t)) (dN i) 0)
    (hM : ∀ i, HasDerivAt (fun t => M (line x i t)) (dM i) 0)
    (hF : ∀ i, HasDerivAt (fun t => F i (line x i t)) (dF i) 0) :
    N x * (∑ i, deriv (fun t => M (line x i t) * F i (line x i t)) 0) -
      M x * (∑ i, deriv (fun t => N (line x i t) * F i (line x i t)) 0) =
      ∑ i, (N x * dM i - M x * dN i) * F i x := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [flux_product_deriv M (F i) x i (dM i) (dF i) (hM i) (hF i),
    flux_product_deriv N (F i) x i (dN i) (dF i) (hN i) (hF i)]
  ring

/-- Field derivative density of the scalar sector of `H[N]`. -/
def fieldDensity {n : ℕ} (D s u : ℝ) (N : (Fin n → ℝ) → ℝ)
    (F : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -D * (∑ i, deriv (fun t => N (line x i t) * F i (line x i t)) 0) + N x * s * u

/-- Momentum derivative density of the scalar sector of `H[N]`. -/
def momentumDensity {n : ℕ} (C s p : ℝ) (N : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  C * N x * p / s

/-- Bracket density of the scalar sector: the potential term cancels and only
`C D` times the antisymmetrized lapse gradient remains. -/
theorem scalar_bracket_density {n : ℕ} (C D s p u : ℝ) (hs : s ≠ 0)
    (N M : (Fin n → ℝ) → ℝ) (F : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (dN dM dF : Fin n → ℝ)
    (hN : ∀ i, HasDerivAt (fun t => N (line x i t)) (dN i) 0)
    (hM : ∀ i, HasDerivAt (fun t => M (line x i t)) (dM i) 0)
    (hF : ∀ i, HasDerivAt (fun t => F i (line x i t)) (dF i) 0) :
    fieldDensity D s u N F x * momentumDensity C s p M x -
      momentumDensity C s p N x * fieldDensity D s u M F x =
      C * D * p / s * ∑ i, (N x * dM i - M x * dN i) * F i x := by
  have hc := lapse_flux_cancellation N M F x dN dM dF hN hM hF
  unfold fieldDensity momentumDensity
  rw [← hc]
  field_simp
  ring

/-- With `F^i = s h^ij d_j phi` and symmetric `h^ij`, the bracket density is
`C D` times the density `w^j Pi d_j phi` of `D_phi[w]`,
`w^j = h^ij (N d_i M - M d_i N)`. -/
theorem scalar_bracket_is_diffeo {n : ℕ} (C D s p u : ℝ) (hs : s ≠ 0)
    (hinv : Fin n → Fin n → ℝ) (hsym : ∀ i j, hinv i j = hinv j i)
    (dphi : Fin n → ℝ)
    (N M : (Fin n → ℝ) → ℝ) (F : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (dN dM dF : Fin n → ℝ)
    (hFx : ∀ i, F i x = s * ∑ j, hinv i j * dphi j)
    (hN : ∀ i, HasDerivAt (fun t => N (line x i t)) (dN i) 0)
    (hM : ∀ i, HasDerivAt (fun t => M (line x i t)) (dM i) 0)
    (hF : ∀ i, HasDerivAt (fun t => F i (line x i t)) (dF i) 0) :
    fieldDensity D s u N F x * momentumDensity C s p M x -
      momentumDensity C s p N x * fieldDensity D s u M F x =
      C * D * (∑ j, (∑ i, hinv j i * (N x * dM i - M x * dN i)) * p * dphi j) := by
  rw [scalar_bracket_density C D s p u hs N M F x dN dM dF hN hM hF]
  have hl : C * D * p / s * ∑ i, (N x * dM i - M x * dN i) * F i x =
      ∑ i, ∑ j, C * D * (hinv i j * (N x * dM i - M x * dN i) * p * dphi j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hFx i, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp
  have hr : C * D * (∑ j, (∑ i, hinv j i * (N x * dM i - M x * dN i)) * p * dphi j) =
      ∑ j, ∑ i, C * D * (hinv j i * (N x * dM i - M x * dN i) * p * dphi j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  rw [hl, hr, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [hsym i j]

/-- Constant lapse functions give no bracket in the scalar sector. -/
theorem constant_lapse_no_bracket {n : ℕ} (C D s p u : ℝ) (hs : s ≠ 0)
    (N M : (Fin n → ℝ) → ℝ) (F : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (dF : Fin n → ℝ)
    (hN : ∀ i, HasDerivAt (fun t => N (line x i t)) 0 0)
    (hM : ∀ i, HasDerivAt (fun t => M (line x i t)) 0 0)
    (hF : ∀ i, HasDerivAt (fun t => F i (line x i t)) (dF i) 0) :
    fieldDensity D s u N F x * momentumDensity C s p M x -
      momentumDensity C s p N x * fieldDensity D s u M F x = 0 := by
  rw [scalar_bracket_density C D s p u hs N M F x (fun _ => 0) (fun _ => 0) dF hN hM hF]
  simp

/-- Classification: with independently variable gravitational and scalar
momentum constraints, `AB D_g + CD D_phi` equals `D_g + D_phi` exactly for
`AB = CD = 1`. -/
theorem family_classical_iff (A B C D : ℝ) :
    (∀ g f : ℝ, A * B * g + C * D * f = g + f) ↔ A * B = 1 ∧ C * D = 1 := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ g f
    rw [h1, h2]
    ring

end
end SkalarsektorKlammer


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
