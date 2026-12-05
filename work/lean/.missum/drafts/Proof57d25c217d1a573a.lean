import Mathlib
open BigOperators
open Complex

theorem normSq_nonneg (z : ℂ) : 0 ≤ Complex.normSq z := by
  exact Complex.normSq_nonneg z

theorem sum_normSq_nonneg (n : ℕ) (ψ : Fin n → ℂ) :
    0 ≤ ∑ i, Complex.normSq (ψ i) := by
  exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (ψ i))

def g0 : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1

def p : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

theorem dirac_bar_psi_psi_neg : (∑ i : Fin 4, (g0 i * p i) * p i) = -1 := by
  decide

theorem dirac_psi_dagger_psi_pos : (∑ i : Fin 4, p i * p i) = 1 := by
  decide

theorem dirac_not_equal :
    (∑ i : Fin 4, (g0 i * p i) * p i) ≠ (∑ i : Fin 4, p i * p i) := by
  decide

def j : Fin 2 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

theorem flux_counterexample :
    (∑ i : Fin 2, max (j i) 0) ≠ max (∑ i : Fin 2, j i) 0 := by
  decide