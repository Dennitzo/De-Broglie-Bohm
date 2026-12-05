/-
Beweis: Regularitätsstaffelung der abgeleiteten Größen
Kapitel: 12
Baut auf: keine
Aussage: Sind Amplitude R und Phase S auf der Ebene (alpha, phi) von Klasse C^3 und ist R nirgends null, so sind Maßstrom R^2 dS(u) und Führung dS(u) von Klasse C^2, das Quantenpotential Delta_M R/R mit beliebigen konstanten Koeffizienten M und Richtungen e von Klasse C^1, und seine Ableitung (Quantenkraft, Druck- und Austauschanteil) stetig, also C^0.
-/

import Mathlib

namespace Regularitaetsstaffelung

theorem staffel {R S : ℝ × ℝ → ℝ} (hR : ContDiff ℝ 3 R) (hS : ContDiff ℝ 3 S)
    (hR0 : ∀ x, R x ≠ 0) (M : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → ℝ × ℝ) (u : ℝ × ℝ) :
    ContDiff ℝ 2 (fun x => R x ^ 2 * fderiv ℝ S x u) ∧
    ContDiff ℝ 2 (fun x => fderiv ℝ S x u) ∧
    ContDiff ℝ 1 (fun x => (∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ R) x (e i) (e j)) / R x) ∧
    Continuous (fun x => fderiv ℝ
      (fun z => (∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ R) z (e i) (e j)) / R z) x u) := by
  have hS1 : ContDiff ℝ 2 (fderiv ℝ S) := hS.fderiv_right (by norm_num)
  have hR1 : ContDiff ℝ 2 (fderiv ℝ R) := hR.fderiv_right (by norm_num)
  have hR2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ R)) := hR1.fderiv_right (by norm_num)
  have hSu : ContDiff ℝ 2 (fun x => fderiv ℝ S x u) := hS1.clm_apply contDiff_const
  have hQ : ContDiff ℝ 1 (fun x => (∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ R) x (e i) (e j)) / R x) := by
    apply ContDiff.div _ (hR.of_le (by norm_num)) hR0
    apply ContDiff.sum; intro i _
    apply ContDiff.sum; intro j _
    exact contDiff_const.mul ((hR2.clm_apply contDiff_const).clm_apply contDiff_const)
  refine ⟨((hR.of_le (by norm_num)).pow 2).mul hSu, hSu, hQ, ?_⟩
  have := hQ.continuous_fderiv (by norm_num)
  exact this.clm_apply continuous_const


end Regularitaetsstaffelung
