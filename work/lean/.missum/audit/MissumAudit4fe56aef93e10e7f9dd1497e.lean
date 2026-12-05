import Lean
import Mathlib
/-
Beweis: Maßdichte der Konfigurationsmetrik
Kapitel: 6
Baut auf: keine
Aussage: Ist G_{AB} die Inverse der reellen inversen Konfigurationsmetrik Gamma^{AB} (G Gamma = 1), so gilt det G det Gamma = 1, beide Determinanten sind ungleich null, G ist symmetrisch, wenn Gamma es ist, und die Volumendichte erfüllt sqrt|det G| = 1/sqrt|det Gamma|; die Determinante von Gamma allein ist im Allgemeinen nicht die Volumendichte.
-/



namespace KonfigurationsMassdichte

open Matrix

variable {n : ℕ}

/-- Aus `G Γ = 1` folgt `det G · det Γ = 1`. -/
theorem det_mul_det_eq_one (G Γ : Matrix (Fin n) (Fin n) ℝ) (h : G * Γ = 1) :
    G.det * Γ.det = 1 := by
  rw [← Matrix.det_mul, h, Matrix.det_one]

/-- Beide Determinanten sind ungleich null: `det G ≠ 0` genau dann, wenn `det Γ ≠ 0`,
und unter `G Γ = 1` gilt beides. -/
theorem det_ne_zero_both (G Γ : Matrix (Fin n) (Fin n) ℝ) (h : G * Γ = 1) :
    G.det ≠ 0 ∧ Γ.det ≠ 0 := by
  have h1 := det_mul_det_eq_one G Γ h
  constructor
  · intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1

/-- Die Inverse einer symmetrischen Matrix ist symmetrisch: aus `G Γ = 1` und `Γᵀ = Γ`
folgt `Gᵀ = G`. -/
theorem inverse_symmetric (G Γ : Matrix (Fin n) (Fin n) ℝ) (h : G * Γ = 1)
    (hΓ : Γ.IsSymm) : G.IsSymm := by
  have hGinv : G = Γ⁻¹ := (Matrix.inv_eq_left_inv h).symm
  have hT : Γ * Gᵀ = 1 := by
    have := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    rwa [hΓ.eq] at this
  have hGT : Gᵀ = Γ⁻¹ := (Matrix.inv_eq_right_inv hT).symm
  unfold Matrix.IsSymm
  rw [hGT, ← hGinv]

/-- **Volumendichte:** `ϱ = sqrt|det G| = 1/sqrt|det Γ|`. -/
theorem density_eq (G Γ : Matrix (Fin n) (Fin n) ℝ) (h : G * Γ = 1) :
    Real.sqrt |G.det| = 1 / Real.sqrt |Γ.det| := by
  have h1 := det_mul_det_eq_one G Γ h
  have hΓ := (det_ne_zero_both G Γ h).2
  have hG : G.det = (Γ.det)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [hG, abs_inv, Real.sqrt_inv, one_div]

/-- Die Determinante der Inversen ist nicht die Volumendichte: für `G = diag(4,1)`,
`Γ = diag(1/4,1)` ist `sqrt|det G| = 2`, aber `|det Γ| = 1/4`. -/
theorem inverse_det_not_density :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 0; 0, 1]
    G * Γ = 1 ∧ Real.sqrt |G.det| = 2 ∧ |Γ.det| = 1/4 := by
  intro G Γ
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Γ, Matrix.mul_apply, Fin.sum_univ_two]
  · have : G.det = 4 := by simp [G, Matrix.det_fin_two]
    rw [this, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  · have : Γ.det = 1/4 := by simp [Γ, Matrix.det_fin_two]
    rw [this, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]

end KonfigurationsMassdichte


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
