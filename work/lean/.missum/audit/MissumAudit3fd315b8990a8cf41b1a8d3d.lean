import Lean
import Mathlib
/-
Beweis: Adjungierte Dirac-Gleichung, Stromerhaltung und positive Zeitkomponente
Kapitel: 3
Baut auf: keine
Aussage: Für Gamma-Matrizen mit gamma0 gamma0 = 1 und gamma0 (gamma^mu)^dagger gamma0 = gamma^mu folgt aus der Dirac-Gleichung i gamma^mu d_mu psi = mu psi (mu reell) die adjungierte Gleichung i (d_mu psibar) gamma^mu = -mu psibar mit psibar = psi^dagger gamma0, der Strom j^mu = psibar gamma^mu psi hat entlang der Koordinatenlinien die Produktregel-Divergenz (d_mu psibar) gamma^mu psi + psibar gamma^mu d_mu psi, und diese verschwindet; ferner ist j^0 = psi^dagger psi nichtnegativ, während psibar psi für den Spinor (0,0,1,0) in der Dirac-Darstellung gamma0 = diag(1,1,-1,-1) den Wert -1 bei j^0 = 1 hat.
-/



namespace DiracStromErhaltung

open Matrix Complex

abbrev Spinor := Fin 4 → ℂ
abbrev Gam := Matrix (Fin 4) (Fin 4) ℂ

/-- Dirac-Adjungierte psibar = psi^dagger gamma0 als Zeilenvektor. -/
def bar (g0 : Gam) (ψ : Spinor) : Spinor := star ψ ᵥ* g0

/-- Strom j^mu = psibar gamma^mu psi. -/
def current (g0 γ : Gam) (ψ : Spinor) : ℂ := bar g0 ψ ⬝ᵥ (γ *ᵥ ψ)

/-- Aus gamma0 gamma0 = 1 und gamma0 gamma^dagger gamma0 = gamma folgt
gamma^dagger gamma0 = gamma0 gamma. -/
theorem dagger_g0 (g0 γ : Gam) (h00 : g0 * g0 = 1) (hγ : g0 * γᴴ * g0 = γ) :
    γᴴ * g0 = g0 * γ := by
  calc γᴴ * g0 = (g0 * g0) * γᴴ * g0 := by rw [h00, Matrix.one_mul]
    _ = g0 * (g0 * γᴴ * g0) := by simp only [Matrix.mul_assoc]
    _ = g0 * γ := by rw [hγ]

/-- Adjungierte Dirac-Gleichung: sum_mu i (d_mu psibar) gamma^mu = -mu psibar. -/
theorem adjoint_equation (g0 : Gam) (γ : Fin 4 → Gam) (mu : ℝ) (ψ : Spinor) (D : Fin 4 → Spinor)
    (h00 : g0 * g0 = 1) (hγ : ∀ k, g0 * (γ k)ᴴ * g0 = γ k)
    (hDirac : ∑ k, I • (γ k *ᵥ D k) = (mu : ℂ) • ψ) :
    ∑ k, I • (bar g0 (D k) ᵥ* γ k) = -((mu : ℂ) • bar g0 ψ) := by
  have hs := congrArg (fun v => star v ᵥ* g0) hDirac
  simp only [star_sum, star_smul, Matrix.star_mulVec, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Matrix.sum_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul] at hs
  simp only [bar, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
  have hterm : ∀ k, star (D k) ᵥ* ((γ k)ᴴ * g0) = star (D k) ᵥ* (g0 * γ k) := by
    intro k
    rw [dagger_g0 g0 (γ k) h00 (hγ k)]
  simp only [hterm] at hs
  have hs' : ∑ k, I • (star (D k) ᵥ* (g0 * γ k)) = -(-(∑ k, (-I) • (star (D k) ᵥ* (g0 * γ k)))) := by
    rw [neg_neg]
    simp only [neg_smul, Finset.sum_neg_distrib, neg_neg]
  rw [hs', hs]
  simp [Complex.star_def]

/-- Darstellung des Stroms als star psi (gamma0 gamma) psi. -/
theorem current_eq (g0 γ : Gam) (ψ : Spinor) :
    current g0 γ ψ = star ψ ⬝ᵥ ((g0 * γ) *ᵥ ψ) := by
  unfold current bar
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]

/-- Produktregel entlang einer Koordinatenlinie. -/
theorem current_line_hasDerivAt (g0 γ : Gam) (f : ℝ → Spinor) (D : Spinor) (x : ℝ)
    (hf : HasDerivAt f D x) :
    HasDerivAt (fun s => current g0 γ (f s))
      (star D ⬝ᵥ ((g0 * γ) *ᵥ f x) + star (f x) ⬝ᵥ ((g0 * γ) *ᵥ D)) x := by
  have hc : ∀ i, HasDerivAt (fun s => f s i) (D i) x := hasDerivAt_pi.mp hf
  have hcs : ∀ i, HasDerivAt (fun s => star (f s i)) (star (D i)) x := fun i => (hc i).star
  have hexp : (fun s => current g0 γ (f s)) =
      fun s => ∑ a, ∑ b, star (f s a) * ((g0 * γ) a b * f s b) := by
    funext s
    rw [current_eq]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have hderiv : (star D ⬝ᵥ ((g0 * γ) *ᵥ f x) + star (f x) ⬝ᵥ ((g0 * γ) *ᵥ D)) =
      ∑ a, ∑ b, (star (D a) * ((g0 * γ) a b * f x b) +
        star (f x a) * ((g0 * γ) a b * D b)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [hexp, hderiv]
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun a _ => HasDerivAt.sum (u := Finset.univ)
    (fun b _ => (hcs a).mul ((hc b).const_mul ((g0 * γ) a b))))
  convert hsum using 1
  · funext s
    simp only [Finset.sum_apply]
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring

/-- Algebraischer Kern der Erhaltung: die Summe der Produktregel-Terme verschwindet. -/
theorem divergence_zero (g0 : Gam) (γ : Fin 4 → Gam) (mu : ℝ) (ψ : Spinor) (D : Fin 4 → Spinor)
    (h00 : g0 * g0 = 1) (hγ : ∀ k, g0 * (γ k)ᴴ * g0 = γ k)
    (hDirac : ∑ k, I • (γ k *ᵥ D k) = (mu : ℂ) • ψ) :
    ∑ k, (star (D k) ⬝ᵥ ((g0 * γ k) *ᵥ ψ) + star ψ ⬝ᵥ ((g0 * γ k) *ᵥ D k)) = 0 := by
  have hD : ∑ k, γ k *ᵥ D k = (-(I * mu)) • ψ := by
    have h := congrArg (fun v => (-I) • v) hDirac
    simp only [Finset.smul_sum, smul_smul] at h
    rw [show (-I * I) = 1 by rw [neg_mul, I_mul_I, neg_neg]] at h
    simp only [one_smul] at h
    rw [h, smul_smul]
    ring_nf
  have hterm1 : ∀ k, star (D k) ⬝ᵥ ((g0 * γ k) *ᵥ ψ) = star (γ k *ᵥ D k) ⬝ᵥ (g0 *ᵥ ψ) := by
    intro k
    rw [← dagger_g0 g0 (γ k) h00 (hγ k), Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec]
  have hterm2 : ∀ k, star ψ ⬝ᵥ ((g0 * γ k) *ᵥ D k) = star ψ ⬝ᵥ (g0 *ᵥ (γ k *ᵥ D k)) := by
    intro k
    rw [Matrix.mulVec_mulVec]
  simp only [hterm1, hterm2, Finset.sum_add_distrib, ← sum_dotProduct, ← star_sum,
    ← dotProduct_sum, ← Matrix.mulVec_sum, hD]
  simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
    map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
  ring

/-- Zusammengefasst: entlang jeder Koordinatenlinie existiert die Ableitung von j^mu,
und die Summe dieser Ableitungen (die Divergenz) verschwindet. -/
theorem dirac_current_conserved (g0 : Gam) (γ : Fin 4 → Gam) (mu : ℝ) (ψ : Spinor)
    (f : Fin 4 → ℝ → Spinor) (D : Fin 4 → Spinor)
    (h00 : g0 * g0 = 1) (hγ : ∀ k, g0 * (γ k)ᴴ * g0 = γ k)
    (hpt : ∀ k, f k 0 = ψ) (hf : ∀ k, HasDerivAt (f k) (D k) 0)
    (hDirac : ∑ k, I • (γ k *ᵥ D k) = (mu : ℂ) • ψ) :
    (∀ k, HasDerivAt (fun s => current g0 (γ k) (f k s))
      (star (D k) ⬝ᵥ ((g0 * γ k) *ᵥ ψ) + star ψ ⬝ᵥ ((g0 * γ k) *ᵥ D k)) 0) ∧
    ∑ k, (star (D k) ⬝ᵥ ((g0 * γ k) *ᵥ ψ) + star ψ ⬝ᵥ ((g0 * γ k) *ᵥ D k)) = 0 := by
  refine ⟨fun k => ?_, divergence_zero g0 γ mu ψ D h00 hγ hDirac⟩
  have h := current_line_hasDerivAt g0 (γ k) (f k) (D k) 0 (hf k)
  rw [hpt k] at h
  exact h

/-- Zeitkomponente: j^0 = psi^dagger psi ist nichtnegativ. -/
theorem time_component_nonneg (g0 : Gam) (h00 : g0 * g0 = 1) (ψ : Spinor) :
    current g0 g0 ψ = star ψ ⬝ᵥ ψ ∧ 0 ≤ current g0 g0 ψ := by
  have h : current g0 g0 ψ = star ψ ⬝ᵥ ψ := by
    rw [current_eq, h00, Matrix.one_mulVec]
  exact ⟨h, h ▸ dotProduct_star_self_nonneg ψ⟩

/-- Dirac-Darstellung von gamma0. -/
def gammaDirac0 : Gam := Matrix.diagonal ![1, 1, -1, -1]

def spinor3 : Spinor := ![0, 0, 1, 0]

theorem gammaDirac0_sq : gammaDirac0 * gammaDirac0 = 1 := by
  unfold gammaDirac0
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- psibar psi ist kein positiver Dichteausdruck: für (0,0,1,0) ist psibar psi = -1,
während j^0 = 1 ist. -/
theorem scalar_density_negative :
    bar gammaDirac0 spinor3 ⬝ᵥ spinor3 = -1 ∧ current gammaDirac0 gammaDirac0 spinor3 = 1 := by
  constructor
  · simp [bar, gammaDirac0, spinor3, dotProduct, Fin.sum_univ_four, Matrix.vecMul_diagonal]
  · rw [(time_component_nonneg gammaDirac0 gammaDirac0_sq spinor3).1]
    simp [spinor3, dotProduct, Fin.sum_univ_four]

end DiracStromErhaltung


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
