import Mathlib

/-! Kontinuitätsgleichung der freien Schrödinger-Entwicklung als algebraische
Identität der lokalen Ableitungskoeffizienten. Seien a=psi, b=∂x psi, c=∂x^2 psi
komplexe Zahlen mit ∂t psi = (I/2) c (freie zeitabhängige Schrödinger-Gleichung,
hbar=m=1, i ∂t psi = -(1/2) ∂x^2 psi  =>  ∂t psi = (i/2) ∂x^2 psi).
Zu zeigen: ∂t|psi|^2 + ∂x j = 0, mit Dichte rho=|psi|^2 und
Strom j = Im(conj(psi) ∂x psi), also ∂x j = Im(conj(a) c + conj(b) b). -/

-- Hilfslemma: conj(b)*b ist reell, Imaginärteil 0.
theorem im_conj_mul_self_eq_zero (b : ℂ) : (Complex.conj b * b).im = 0 := by
  obtain ⟨u, v⟩ := b
  simp [Complex.ext_iff, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

-- Kontinuitätsidentität: ∂t(rho) + ∂x(j) = 0, wobei ∂t(rho) durch die
-- Schrödinger-Beziehung ∂t psi = I*c/2 ausgedrückt wird.
theorem continuity_identity (a b c : ℂ) :
    let dpsi : ℂ := Complex.I * (c / 2)
    (Complex.conj dpsi * a + Complex.conj a * dpsi).re
      + (Complex.conj a * c + Complex.conj b * b).im = 0 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  obtain ⟨p, q⟩ := c
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.mk_re, Complex.mk_im]
  ring
-/
