import Mathlib

namespace PlanProbe

/-!
Machbarkeitsprobe fuer die formale Absicherung der Stromrekursion.

Ausgangspunkt ist die Identitaet, dass u * v'' - v * u'' die totale Ableitung
von u * v' - v * u' ist. Hoehere Stufen derselben Rekursion erzeugen die Stroeme
zu Differentialoperatoren hoeherer Ordnung. Formulierung mit Funktions-
subtraktion, weil das Ableitungsmuster dieser Mathlib-Fassung dieser Form folgt.
-/

theorem wronskian_second_derivative
    (u v : ℝ → ℝ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (h2u : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (h2v : DifferentiableAt ℝ (deriv v) x) :
    deriv ((fun y => u y * deriv v y) - fun y => v y * deriv u y) x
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
