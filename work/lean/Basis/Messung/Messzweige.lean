/-
Beweis: Zweigwahrscheinlichkeit bei disjunkten Zeigerbereichen
Kapitel: 2
Baut auf: Basis/Messung/BellCHSH
Aussage: Ist Psi(x,y) = sum_j c_j phi_j(x) chi_j(y), verschwinden alle Apparatzweige chi_j mit j ungleich k auf dem Zeigerbereich Y_k, und sind phi_k sowie chi_k auf Y_k normiert, so ist das Integral von |Psi|^2 über X × Y_k gleich |c_k|^2; die Orthogonalität der Systemzustände wird dafür nicht benötigt.
-/

import Mathlib

namespace Messzweige

open MeasureTheory

theorem branch_probability {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (s : Finset ι) (c : ι → ℂ) (φ : ι → X → ℂ) (χ : ι → Y → ℂ) (k : ι) (hk : k ∈ s)
    (Yk : Set Y) (hYk : MeasurableSet Yk)
    (hdisj : ∀ j ∈ s, j ≠ k → ∀ y ∈ Yk, χ j y = 0)
    (hφ : ∫ x, ‖φ k x‖ ^ 2 ∂μ = 1) (hχ : ∫ y in Yk, ‖χ k y‖ ^ 2 ∂ν = 1) :
    ∫ p in Set.univ ×ˢ Yk, ‖∑ j ∈ s, c j * φ j p.1 * χ j p.2‖ ^ 2 ∂(μ.prod ν) = ‖c k‖ ^ 2 := by
  have hpt : Set.EqOn (fun p : X × Y => ‖∑ j ∈ s, c j * φ j p.1 * χ j p.2‖ ^ 2)
      (fun p : X × Y => (‖c k‖ ^ 2 * ‖φ k p.1‖ ^ 2) * ‖χ k p.2‖ ^ 2) (Set.univ ×ˢ Yk) := by
    intro p hp
    have hy : p.2 ∈ Yk := hp.2
    have hsum : ∑ j ∈ s, c j * φ j p.1 * χ j p.2 = c k * φ k p.1 * χ k p.2 := by
      refine Finset.sum_eq_single_of_mem k hk (fun j hj hjk => ?_)
      rw [hdisj j hj hjk p.2 hy, mul_zero]
    simp only [hsum, norm_mul, mul_pow]
  rw [setIntegral_congr_fun (MeasurableSet.univ.prod hYk) hpt]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [integral_prod_mul (fun x => ‖c k‖ ^ 2 * ‖φ k x‖ ^ 2) (fun y => ‖χ k y‖ ^ 2)]
  rw [integral_const_mul, hφ, hχ]
  ring

end Messzweige
