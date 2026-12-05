/-
Beweis: Die Betragsamplitude der angeregten Mode ist am Knoten nicht differenzierbar
Kapitel: 23
Baut auf: Basis/Polar/KnotenQuantenpotential; GeometrieFeld/Quelle/GefuehrteModenbilanz
Aussage: Für jedes reelle sigma ist die Wellenfunktion psi(q) = q exp(-q^2/(2 sigma^2)) überall differenzierbar, die Amplitude R(q) = |psi(q)| = |q| exp(-q^2/(2 sigma^2)) ist dagegen am Knoten q = 0 nicht differenzierbar; die Endlichkeit von psi''/psi am Knoten sagt also nichts über die Glattheit von R und der Bohmschen Führung dort.
-/

import Mathlib

namespace KnotenBetragsamplitude

open Real

noncomputable section

def gaussFactor (σ q : ℝ) : ℝ := Real.exp (-q ^ 2 / (2 * σ ^ 2))

def psi (σ q : ℝ) : ℝ := q * gaussFactor σ q

def amp (σ q : ℝ) : ℝ := |q| * gaussFactor σ q

theorem psi_differentiable (σ : ℝ) : Differentiable ℝ (psi σ) := by
  unfold psi gaussFactor
  fun_prop

theorem amp_eq_abs_psi (σ q : ℝ) : amp σ q = |psi σ q| := by
  unfold amp psi gaussFactor
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

theorem amp_not_differentiable (σ : ℝ) : ¬ DifferentiableAt ℝ (amp σ) 0 := by
  intro h
  have he : DifferentiableAt ℝ (gaussFactor σ) 0 := by
    unfold gaussFactor
    fun_prop
  have hne : gaussFactor σ 0 ≠ 0 := (Real.exp_pos _).ne'
  have hq := h.div he hne
  have heq : amp σ / gaussFactor σ = fun q => |q| := by
    funext q
    rw [Pi.div_apply]
    unfold amp
    have : gaussFactor σ q ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [heq] at hq
  exact not_differentiableAt_abs_zero hq

end

end KnotenBetragsamplitude
