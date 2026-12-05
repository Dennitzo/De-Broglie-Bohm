import Mathlib

/-! Kontinuitätsgleichung der freien zeitabhängigen Schrödinger-Gleichung
(i ∂t psi = -(1/2) ∂x^2 psi, hbar=m=1) in reellen Komponenten.
psi = x + I y; ∂x psi = u + I v; ∂x u =: a (Re ∂x^2 psi), ∂x v =: b (Im ∂x^2 psi).
∂t psi = (I/2) ∂x^2 psi ergibt dtx = ∂t x = -b/2 und dty = ∂t y = a/2.
Dichte rho = x^2 + y^2 = |psi|^2; Strom j = x*v - y*u = Im(conj psi ∂x psi). -/

-- Produktregel für den Strom j = x v - y u mit ∂x x=u, ∂x y=v, ∂x u=a, ∂x v=b:
-- ∂x j = (∂x x) v + x (∂x v) - (∂x y) u - y (∂x u) = u v + x b - v u - y a = x b - y a.
theorem div_j_eq (x y u v a b dj : ℝ)
    (hprod : dj = u * v + x * b - (v * u + y * a)) :
    dj = x * b - y * a := by
  linarith

-- Zeitableitung der Dichte rho = x^2 + y^2 unter ∂t x = -b/2, ∂t y = a/2:
-- ∂t rho = 2 x dtx + 2 y dty = -x b + y a.
theorem rho_dot_eq (x y a b drho dtx dty : ℝ)
    (hx : dtx = -b / 2) (hy : dty = a / 2)
    (h : drho = 2 * x * dtx + 2 * y * dty) :
    drho = -x * b + y * a := by
  rw [hx, hy] at h
  linarith

-- Hauptsatz Kontinuität: ∂t rho + ∂x j = 0, eingesetzt aus rho_dot_eq und div_j_eq.
theorem continuity_schrodinger (x y a b : ℝ) :
    (2 * x * (-b / 2) + 2 * y * (a / 2)) + (x * b - y * a) = 0 := by
  ring
