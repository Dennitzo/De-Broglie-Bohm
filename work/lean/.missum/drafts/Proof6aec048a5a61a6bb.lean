import Mathlib

/-
Sondierung D: Betragsquadrat-Identitaet mit voller Simp-Menge.
-/

namespace ProbeD

theorem d1 (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * star (y + x)).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp
  ring

theorem d2 (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * (y + x).conj).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp
  ring

theorem d3 (u : Complex) : Complex.normSq u = u.re * u.re + u.im * u.im := by
  obtain ⟨a, b⟩ := u
  simp

end ProbeD
