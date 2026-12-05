import Lean
import Mathlib
/-
Beweis: Kausalität des Dirac-Stroms und positive Hyperflächendichte
Kapitel: 3
Baut auf: Relativistisch/Dirac/DiracStromErhaltung
Aussage: Sind alpha_1, alpha_2, alpha_3 selbstadjungiert mit alpha_i^2 = 1 und paarweise antikommutierend, so sind die Stromkomponenten j^i = psi^dagger alpha_i psi reell, es gilt |j| <= j^0 = psi^dagger psi und damit |dX/dt| <= 1 für dX^i/dt = j^i/j^0 bei j^0 > 0; die Projektion q = -n_mu j^mu eines zukunftsgerichteten kausalen Stroms auf eine zukunftsgerichtete kausale Normale ist nichtnegativ (am Minkowski-Schnitt gleich j^0, mit n^mu n_mu = -1), und eine Stromlinie dX^mu/dlambda = a j^mu mit a > 0 liefert nach Umparametrisierung auf die Koordinatenzeit dX^i/dt = j^i/j^0.
-/



namespace DiracKausalitaet

open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Erwartungswerte selbstadjungierter Operatoren sind reell. -/
theorem selfadjoint_expectation_real (M : E → E) (hM : ∀ y z, ⟪M y, z⟫_ℂ = ⟪y, M z⟫_ℂ)
    (x : E) : (⟪x, M x⟫_ℂ).im = 0 := by
  have h := inner_conj_symm (𝕜 := ℂ) (M x) x
  rw [hM] at h
  have h2 := congrArg Complex.im h
  simp only [Complex.conj_im] at h2
  linarith

/-- Kernlemma: Ist M selbstadjungiert mit M(M y) = l^2 y und l >= 0, so ist
Re(x, M x) <= l |x|^2. -/
theorem expectation_le (M : E → E) (hM : ∀ y z, ⟪M y, z⟫_ℂ = ⟪y, M z⟫_ℂ)
    (l : ℝ) (hl : 0 ≤ l) (hsq : ∀ y, M (M y) = ((l ^ 2 : ℝ) : ℂ) • y) (x : E) :
    (⟪x, M x⟫_ℂ).re ≤ l * ‖x‖ ^ 2 := by
  have hMM : ‖M x‖ ^ 2 = l ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hM, hsq, inner_smul_right, norm_sq_eq_re_inner (𝕜 := ℂ) x]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have h0 := norm_sub_sq (𝕜 := ℂ) (((l : ℝ) : ℂ) • x) (M x)
  rw [inner_smul_left, norm_smul, hMM] at h0
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] at h0
  have hnn : 0 ≤ ‖((l : ℝ) : ℂ) • x - M x‖ ^ 2 := sq_nonneg _
  rcases lt_or_eq_of_le hl with hpos | hzero
  · have : l * (2 * (l * ‖x‖ ^ 2) - 2 * (⟪x, M x⟫_ℂ).re) ≥ 0 := by nlinarith
    have h3 : 0 ≤ 2 * (l * ‖x‖ ^ 2) - 2 * (⟪x, M x⟫_ℂ).re := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  · subst hzero
    have hMx : M x = 0 := by
      have : ‖M x‖ ^ 2 = 0 := by rw [hMM]; ring
      exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    rw [hMx, inner_zero_right]
    simp

/-- Die Linearkombination M = sum c_i alpha_i der Clifford-Operatoren quadriert zu |c|^2. -/
theorem clifford_square (α : Fin 3 → E →ₗ[ℂ] E)
    (hsq : ∀ i y, α i (α i y) = y)
    (hanti : ∀ i j, i ≠ j → ∀ y, α i (α j y) = -(α j (α i y)))
    (c : Fin 3 → ℝ) (y : E) :
    (∑ i, ((c i : ℝ) : ℂ) • α i (∑ j, ((c j : ℝ) : ℂ) • α j y)) =
      (((∑ i, c i ^ 2 : ℝ)) : ℂ) • y := by
  have h01 := hanti 0 1 (by decide) y
  have h02 := hanti 0 2 (by decide) y
  have h12 := hanti 1 2 (by decide) y
  simp only [Fin.sum_univ_three, map_add, map_smul, hsq, h01, h02, h12]
  push_cast
  module

/-- Kausalität: die Stromkomponenten j_i = Re(psi, alpha_i psi) erfüllen
sum j_i^2 <= (psi^dagger psi)^2, also |j| <= j^0. -/
theorem current_causal (α : Fin 3 → E →ₗ[ℂ] E)
    (hsa : ∀ i y z, ⟪α i y, z⟫_ℂ = ⟪y, α i z⟫_ℂ)
    (hsq : ∀ i y, α i (α i y) = y)
    (hanti : ∀ i j, i ≠ j → ∀ y, α i (α j y) = -(α j (α i y))) (x : E) :
    ∑ i, ((⟪x, α i x⟫_ℂ).re) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by
  set c : Fin 3 → ℝ := fun i => (⟪x, α i x⟫_ℂ).re with hc
  set s : ℝ := ∑ i, c i ^ 2 with hs
  have hs0 : 0 ≤ s := sum_nonneg (fun i _ => sq_nonneg (c i))
  set l : ℝ := Real.sqrt s with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg s
  have hll : l ^ 2 = s := Real.sq_sqrt hs0
  let M : E → E := fun y => ∑ i, ((c i : ℝ) : ℂ) • α i y
  have hMsa : ∀ y z, ⟪M y, z⟫_ℂ = ⟪y, M z⟫_ℂ := by
    intro y z
    simp only [M, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hsa]
  have hMsq : ∀ y, M (M y) = ((l ^ 2 : ℝ) : ℂ) • y := by
    intro y
    rw [hll]
    exact clifford_square α hsq hanti c y
  have hexp : (⟪x, M x⟫_ℂ).re = s := by
    simp only [M, inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, hs]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [hc]
    ring
  have hle := expectation_le M hMsa l hl0 hMsq x
  rw [hexp, ← hll] at hle
  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hl_le : l ≤ ‖x‖ ^ 2 := by
    rcases lt_or_eq_of_le hl0 with hpos | hzero
    · nlinarith
    · rw [← hzero]
      exact hx0
  calc ∑ i, ((⟪x, α i x⟫_ℂ).re) ^ 2 = l ^ 2 := by rw [hll]
    _ ≤ (‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ hl0 hl_le 2

/-- Geschwindigkeitsschranke: bei j^0 = |psi|^2 > 0 ist |dX/dt|^2 = sum (j_i/j^0)^2 <= 1. -/
theorem guidance_velocity_le_one (α : Fin 3 → E →ₗ[ℂ] E)
    (hsa : ∀ i y z, ⟪α i y, z⟫_ℂ = ⟪y, α i z⟫_ℂ)
    (hsq : ∀ i y, α i (α i y) = y)
    (hanti : ∀ i j, i ≠ j → ∀ y, α i (α j y) = -(α j (α i y))) (x : E) (hx : x ≠ 0) :
    ∑ i, ((⟪x, α i x⟫_ℂ).re / ‖x‖ ^ 2) ^ 2 ≤ 1 := by
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h := current_causal α hsa hsq hanti x
  have hrw : ∑ i, ((⟪x, α i x⟫_ℂ).re / ‖x‖ ^ 2) ^ 2 =
      (∑ i, ((⟪x, α i x⟫_ℂ).re) ^ 2) / (‖x‖ ^ 2) ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    rw [div_pow]
  rw [hrw, div_le_one (by positivity)]
  exact h

/-- Hyperflächendichte: für zukunftsgerichtete kausale j und n (kontravariante
Komponenten, Signatur (-,+,+,+)) ist q = -n_mu j^mu = n0 j0 - n.j nichtnegativ. -/
theorem hypersurface_density_nonneg (n0 j0 : ℝ) (n j : Fin 3 → ℝ)
    (hn0 : 0 ≤ n0) (hn : ∑ i, n i ^ 2 ≤ n0 ^ 2)
    (hj0 : 0 ≤ j0) (hj : ∑ i, j i ^ 2 ≤ j0 ^ 2) :
    0 ≤ n0 * j0 - ∑ i, n i * j i := by
  have hCS := sum_mul_sq_le_sq_mul_sq univ n j
  have hprod : (∑ i, n i ^ 2) * (∑ i, j i ^ 2) ≤ n0 ^ 2 * j0 ^ 2 :=
    mul_le_mul hn hj (sum_nonneg (fun i _ => sq_nonneg (j i))) (sq_nonneg n0)
  have hnj : 0 ≤ n0 * j0 := mul_nonneg hn0 hj0
  have hsq : (∑ i, n i * j i) ^ 2 ≤ (n0 * j0) ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- Minkowski-Schnitt: n^mu = (1,0,0,0), n_mu = (-1,0,0,0), n^mu n_mu = -1 und q = j^0. -/
theorem minkowski_slice (j0 : ℝ) (j : Fin 3 → ℝ) :
    -(1 * 1) + ∑ _i : Fin 3, (0 : ℝ) * 0 = -1 ∧
    1 * j0 - ∑ i, (0 : ℝ) * j i = j0 := by
  constructor <;> simp

/-- Umparametrisierung: ist dX^mu/dlambda = a j^mu mit a j^0 ungleich 0 und lam die
Umkehrung von X^0 (also X^0(lam t) = t), dann ist d/dt X^i(lam t) = j^i/j^0. -/
theorem reparametrized_velocity (X0 Xi lam : ℝ → ℝ) (t lam' a j0 ji : ℝ)
    (hinv : ∀ s, X0 (lam s) = s) (hlam : HasDerivAt lam lam' t)
    (hX0 : HasDerivAt X0 (a * j0) (lam t)) (hXi : HasDerivAt Xi (a * ji) (lam t))
    (ha : a * j0 ≠ 0) :
    HasDerivAt (fun s => Xi (lam s)) (ji / j0) t := by
  have h1 : HasDerivAt (fun s => X0 (lam s)) (a * j0 * lam') t := hX0.comp t hlam
  have h2 : HasDerivAt (fun s => X0 (lam s)) 1 t := by
    have : (fun s => X0 (lam s)) = id := funext hinv
    rw [this]
    exact hasDerivAt_id t
  have hl : a * j0 * lam' = 1 := h1.unique h2
  have h3 : HasDerivAt (fun s => Xi (lam s)) (a * ji * lam') t := hXi.comp t hlam
  convert h3 using 1
  have hj0 : j0 ≠ 0 := right_ne_zero_of_mul ha
  field_simp
  linear_combination (-ji) * hl

end DiracKausalitaet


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
