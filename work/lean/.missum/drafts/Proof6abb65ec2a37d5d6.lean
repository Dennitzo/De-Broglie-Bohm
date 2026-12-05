import Mathlib

namespace PlanProbe

/-!
Machbarkeitsprobe fuer die formale Absicherung der Stromrekursion.

Die Identitaet u * v'' - v * u'' = d/dx (u * v' - v * u') ist die niedrigste
Stufe der Rekursion, deren hoehere Stufen die Stroeme zu Differentialoperatoren
hoeherer Ordnung erzeugen. Der Beweis fuehrt ueber punktweise
Ableitungsnachweise und anschliessende Umwandlung in `deriv`.
-/

theorem wronskian_second_derivative
    (u v : ℝ → ℝ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (h2u : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (h2v : DifferentiableAt ℝ (deriv v) x) :
    deriv (fun y => u y * deriv v y - v y * deriv u y) x
      = u x * deriv (deriv v) x - v x * deriv (deriv u) x := by
  have h1 : HasDerivAt (fun y => u y * deriv v y)
      (deriv u x * deriv v x + u x * deriv (deriv v) x) x :=
    hu.hasDerivAt.mul h2v.hasDerivAt
  have h2 : HasDerivAt (fun y => v y * deriv u y)
      (deriv v x * deriv u x + v x * deriv (deriv u) x) x :=
    hv.hasDerivAt.mul h2u.hasDerivAt
  have hd := h1.sub h2
  rw [hd.deriv]
  ring

end PlanProbe
