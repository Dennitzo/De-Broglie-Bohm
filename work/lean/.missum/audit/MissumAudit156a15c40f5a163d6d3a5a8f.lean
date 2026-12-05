import Lean
import Mathlib
/-
Beweis: Tensorstrom im Produktspezialfall und kommutierende Mehrzeit-Hamiltonoperatoren
Kapitel: 3
Baut auf: Relativistisch/Dirac/DiracStromErhaltung; Relativistisch/RelativisticTensor
Aussage: Operatoren, die auf verschiedene Tensorfaktoren wirken (A tensor 1 und 1 tensor B), kommutieren; für den Zweiteilchen-Tensorstrom J^{mu nu} = Psibar gamma^mu tensor gamma^nu Psi gilt im Produktfall Psi = psi1 tensor psi2 die Faktorisierung J^{mu nu} = j1^mu j2^nu, die Kontraktion mit -n_nu ergibt j1^mu q2 und die doppelte Kontraktion q1 q2; sind q1 und q2 nichtnegativ, so auch die Konfigurationsdichte.
-/



namespace TensorstromProdukt

open Matrix

noncomputable section

/-- Getrennte Faktorwirkungen kommutieren: (A tensor 1)(1 tensor B) = (1 tensor B)(A tensor 1). -/
theorem separate_factors_commute {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    kroneckerMap (· * ·) A 1 * kroneckerMap (· * ·) 1 B =
      kroneckerMap (· * ·) 1 B * kroneckerMap (· * ·) A 1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Zweiteilchen-Tensorstrom mit den Faktormatrizen A = gamma0 gamma^mu und
B = gamma0 gamma^nu: J = sum conj(Psi_ab) A_ac B_bd Psi_cd. -/
def tensorCurrent (A B : Matrix (Fin 4) (Fin 4) ℂ) (Ψ : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, star (Ψ a b) * A a c * B b d * Ψ c d

/-- Einteilchenstrom star psi (A psi). -/
def oneCurrent (A : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 4 → ℂ) : ℂ := star ψ ⬝ᵥ (A *ᵥ ψ)

/-- Produktfall: J^{mu nu} = j1^mu j2^nu. -/
theorem product_factorization (A B : Matrix (Fin 4) (Fin 4) ℂ) (ψ1 ψ2 : Fin 4 → ℂ) :
    tensorCurrent A B (fun a b => ψ1 a * ψ2 b) = oneCurrent A ψ1 * oneCurrent B ψ2 := by
  simp only [tensorCurrent, oneCurrent, dotProduct, Matrix.mulVec, Pi.star_apply, star_mul',
    Fin.sum_univ_four]
  ring

/-- Kontraktion des zweiten Index mit den Gewichten w_nu = -n_nu: j1^mu q2. -/
theorem single_contraction (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (w : Fin 4 → ℂ) (ψ1 ψ2 : Fin 4 → ℂ) :
    ∑ ν, tensorCurrent A (B ν) (fun a b => ψ1 a * ψ2 b) * w ν =
      oneCurrent A ψ1 * ∑ ν, oneCurrent (B ν) ψ2 * w ν := by
  simp only [product_factorization, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  ring

/-- Doppelte Kontraktion: q = q1 q2. -/
theorem double_contraction (A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ)
    (ψ1 ψ2 : Fin 4 → ℂ) :
    ∑ μ, ∑ ν, v μ * tensorCurrent (A μ) (B ν) (fun a b => ψ1 a * ψ2 b) * w ν =
      (∑ μ, v μ * oneCurrent (A μ) ψ1) * (∑ ν, oneCurrent (B ν) ψ2 * w ν) := by
  simp only [product_factorization]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
  ring

/-- Positivität im Produktfall: aus reellen nichtnegativen Einteilchendichten
q1, q2 folgt eine nichtnegative Konfigurationsdichte q1 q2. -/
theorem product_density_nonneg (A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ)
    (ψ1 ψ2 : Fin 4 → ℂ) (q1 q2 : ℝ) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (h1 : ∑ μ, v μ * oneCurrent (A μ) ψ1 = q1) (h2 : ∑ ν, oneCurrent (B ν) ψ2 * w ν = q2) :
    ∑ μ, ∑ ν, v μ * tensorCurrent (A μ) (B ν) (fun a b => ψ1 a * ψ2 b) * w ν = ((q1 * q2 : ℝ) : ℂ) ∧
      0 ≤ q1 * q2 := by
  refine ⟨?_, mul_nonneg hq1 hq2⟩
  rw [double_contraction, h1, h2]
  push_cast
  ring

end

end TensorstromProdukt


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
