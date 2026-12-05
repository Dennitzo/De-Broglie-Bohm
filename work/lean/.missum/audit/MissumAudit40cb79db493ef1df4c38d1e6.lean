import Lean
import Mathlib
/-
Beweis: Formale Symmetrie des Constraintoperators und Randbeitrag
Kapitel: 6
Baut auf: GeometrieFeld/Quantenstruktur/KonfigurationsMassdichte
Aussage: Für symmetrisches M^{AB} = rho Gamma^{AB} gilt punktweise die Green-Identität f d_A(M^{AB} d_B g) - g d_A(M^{AB} d_B f) = d_A(M^{AB}(f d_B g - g d_B f)); in einer Dimension ist für den Operator C g = -(hbar^2/(2 rho))(rho Gamma g')' + U g mit rho ungleich 0 das Integral von rho (f C g - g C f) über [a, b] gleich dem Randbeitrag -(hbar^2/2)[rho Gamma (f g' - g f')] von a bis b, und es verschwindet, wenn f und g an beiden Rändern verschwinden (insbesondere bei kompaktem Träger im Innern).
-/



namespace FormaleSymmetrie

open intervalIntegral

noncomputable section

variable {n : ℕ}

/-- Vertauschung in der symmetrischen Kontraktion: `Σ M^{AB} u_A v_B = Σ M^{AB} v_A u_B`. -/
theorem sym_swap (M : Fin n → Fin n → ℂ) (hM : ∀ A B, M A B = M B A) (u v : Fin n → ℂ) :
    ∑ A, ∑ B, M A B * u A * v B = ∑ A, ∑ B, M A B * v A * u B := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [hM B A]
  ring

/-- **Green-Identität (punktweise, Jets).** Mit `dM A B = d_A M^{AB}`, ersten Ableitungen
`fB, gB` und zweiten Ableitungen `fAB, gAB` ist die Differenz der beiden Divergenzterme
die Divergenz des Stroms `M^{AB}(f d_B g - g d_B f)`. -/
theorem green_pointwise (M dM : Fin n → Fin n → ℂ) (hM : ∀ A B, M A B = M B A)
    (f g : ℂ) (fB gB : Fin n → ℂ) (fAB gAB : Fin n → Fin n → ℂ) :
    f * (∑ A, ∑ B, (dM A B * gB B + M A B * gAB A B))
      - g * (∑ A, ∑ B, (dM A B * fB B + M A B * fAB A B))
      = ∑ A, ∑ B, (dM A B * (f * gB B - g * fB B)
          + M A B * (fB A * gB B + f * gAB A B - gB A * fB B - g * fAB A B)) := by
  have hs := sym_swap M hM fB gB
  have e : ∀ A B, dM A B * (f * gB B - g * fB B)
          + M A B * (fB A * gB B + f * gAB A B - gB A * fB B - g * fAB A B)
        = (f * (dM A B * gB B + M A B * gAB A B) - g * (dM A B * fB B + M A B * fAB A B))
          + (M A B * fB A * gB B - M A B * gB A * fB B) := by
    intro A B; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hs]
  ring

/-- **Randbeitrag in einer Dimension.** Für den Operator
`C f = -(hbar^2/(2ϱ)) (ϱΓ f')' + U f` mit `ϱ ≠ 0` gilt
`∫_a^b ϱ (f C g - g C f) = -(hbar^2/2) [ϱΓ (f g' - g f')]_a^b`. -/
theorem boundary_term (hbar a b : ℝ) (rho Gam U : ℝ → ℝ) (f g f' g' Pf' Pg' : ℝ → ℂ)
    (hrho : ∀ x ∈ Set.uIcc a b, rho x ≠ 0)
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (hPf : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => ((rho y * Gam y : ℝ) : ℂ) * f' y) (Pf' x) x)
    (hPg : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => ((rho y * Gam y : ℝ) : ℂ) * g' y) (Pg' x) x)
    (hint : IntervalIntegrable (fun x => f x * Pg' x - g x * Pf' x) MeasureTheory.volume a b) :
    (∫ x in a..b, ((rho x : ℝ) : ℂ) *
        (f x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pg' x + (U x : ℂ) * g x)
          - g x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pf' x
              + (U x : ℂ) * f x)))
      = -(((hbar ^ 2 : ℝ) : ℂ) / 2) *
          ((((rho b * Gam b : ℝ) : ℂ) * (f b * g' b - g b * f' b))
            - (((rho a * Gam a : ℝ) : ℂ) * (f a * g' a - g a * f' a))) := by
  have hcongr : Set.EqOn
      (fun x => ((rho x : ℝ) : ℂ) *
        (f x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pg' x + (U x : ℂ) * g x)
          - g x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pf' x
              + (U x : ℂ) * f x)))
      (fun x => -(((hbar ^ 2 : ℝ) : ℂ) / 2) * (f x * Pg' x - g x * Pf' x))
      (Set.uIcc a b) := by
    intro x hx
    have hr : ((rho x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hrho x hx)
    simp only
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => f y * (((rho y * Gam y : ℝ) : ℂ) * g' y)
          - g y * (((rho y * Gam y : ℝ) : ℂ) * f' y))
        (f x * Pg' x - g x * Pf' x) x := by
    intro x hx
    have h := ((hf x hx).mul (hPg x hx)).sub ((hg x hx).mul (hPf x hx))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Formale Symmetrie:** verschwinden `f, g, f', g'` an beiden Rändern, so ist
`∫_a^b ϱ (f C g - g C f) = 0`. -/
theorem formal_symmetry (hbar a b : ℝ) (rho Gam U : ℝ → ℝ) (f g f' g' Pf' Pg' : ℝ → ℂ)
    (hrho : ∀ x ∈ Set.uIcc a b, rho x ≠ 0)
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (hPf : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => ((rho y * Gam y : ℝ) : ℂ) * f' y) (Pf' x) x)
    (hPg : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => ((rho y * Gam y : ℝ) : ℂ) * g' y) (Pg' x) x)
    (hint : IntervalIntegrable (fun x => f x * Pg' x - g x * Pf' x) MeasureTheory.volume a b)
    (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0) :
    (∫ x in a..b, ((rho x : ℝ) : ℂ) *
        (f x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pg' x + (U x : ℂ) * g x)
          - g x * (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * ((rho x : ℝ) : ℂ))) * Pf' x
              + (U x : ℂ) * f x))) = 0 := by
  rw [boundary_term hbar a b rho Gam U f g f' g' Pf' Pg' hrho hf hg hPf hPg hint,
    hfa, hfb, hga, hgb]
  ring

end

end FormaleSymmetrie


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
