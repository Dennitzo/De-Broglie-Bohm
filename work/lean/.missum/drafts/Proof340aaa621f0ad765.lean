import Mathlib

/-! Kontinuitätsgleichung der freien zeitabhängigen Schrödinger-Gleichung
(i ∂t psi = -(1/2) ∂x^2 psi, hbar=m=1) in reellen Komponenten.
psi = x + I y; ∂x psi = u + I v; ∂x u =: a (Re ∂x^2 psi), ∂x v =: b (Im ∂x^2 psi).
∂t psi = (I/2) ∂x^2 psi ergibt ∂t x = -b/2 und ∂t y = a/2.
Dichte rho = x^2 + y^2 = |psi|^2; Strom j = x*v - y*u = Im(conj(psi) ∂x psi). -/

-- Produktregel für den Strom j = x v - y u mit ∂x x=u, ∂x y=v, ∂x u=a, ∂x v=b:
-- ∂x j = (∂x x) v + x (∂x v) - (∂x y) u - y (∂x u) = u v + x b - v u - y a = x b - y a.
theorem div_j_eq (x y u v a b dj : ℝ)
    (hprod : dj = u * v + x * b - (v * u + y * a)) :
    dj = x * b - y * a := by
  linarith

-- Zeitableitung der Dichte rho = x^2 + y^2 unter ∂t x = -b/2, ∂t y = a/2:
-- ∂t rho = 2 x ∂t x + 2 y ∂t y = -x b + y a.
theorem rho_dot_eq (x y a b drho : ℝ)
    (hx : ∂t_x = -b / 2) (hy : ∂t_y = a / 2)
    (h : drho = 2 * x * ∂t_x + 2 * y * ∂t_y) :
    drho = -x * b + y * a := by
  rw [hx, hy] at h
  linarith

-- Hauptsatz Kontinuität: ∂t rho + ∂x j = 0.
theorem continuity_schrodinger (x y u v a b : ℝ) :
    (2 * x * (-b / 2) + 2 * y * (a / 2)) + (x * b - y * a) = 0 := by
  ring
