import Mathlib

namespace PlanProbe

/-!
Machbarkeitsprobe fuer die formale Absicherung der Stromrekursion.

Ausgangspunkt ist die Identitaet, dass u * v'' - v * u'' eine totale Ableitung
ist, naemlich die Ableitung von u * v' - v * u'. Damit ist die niedrigste Stufe
der Rekursion formal gesichert, deren hoehere Stufen die Stroeme zu
Differentialoperatoren hoeherer Ordnung erzeugen.
-/

theorem wronskian_second_derivative
    (u v : ℝ → ℝ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (h2u : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (h2v : DifferentiableAt ℝ (deriv v) x) :
    deriv (fun y => u y * deriv v y - v y * deriv u y) x
      = u x * deriv (deriv v) x - v x * deriv (deriv u) x := by
  have hprod1 : deriv (fun y => u y * deriv v y) x
      = deriv u x * deriv v x + u x * deriv (deriv v) x := by
    refine deriv_mul hu h2v
  have hprod2 : deriv (fun y => v y * deriv u y) x
      = deriv v x * deriv u x + v x * deriv (deriv u) x := by
    refine deriv_mul hv h2u
  have hdiff1 : DifferentiableAt ℝ (fun y => u y * deriv v y) x := hu.mul h2v
  have hdiff2 : DifferentiableAt ℝ (fun y => v y * deriv u y) x := hv.mul h2u
  rw [deriv_sub hdiff1 hdiff2, hprod1, hprod2]
  ring

end PlanProbe
