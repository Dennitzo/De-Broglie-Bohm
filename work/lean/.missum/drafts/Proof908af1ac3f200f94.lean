import Mathlib

/-
Sondierung A: komplexe Betragsquadrate, Realteil- und Stern-Vertauschung mit Summen.
-/

namespace ProbeA

variable {N : Nat}

theorem a1_normSq (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * star (y + x)).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Complex.normSq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem a2_re_sum (f : Fin N -> Complex) :
    (Finset.sum Finset.univ f).re = Finset.sum Finset.univ (fun i => (f i).re) := by
  simpa using (Complex.reAddHom.map_sum f)

theorem a3_star_sum (f : Fin N -> Complex) :
    star (Finset.sum Finset.univ f) = Finset.sum Finset.univ (fun i => star (f i)) := by
  simpa using (starRingEnd Complex).map_sum f

theorem a4_mul_sum (a : Complex) (f : Fin N -> Complex) :
    a * Finset.sum Finset.univ f = Finset.sum Finset.univ (fun i => a * f i) := by
  rw [Finset.mul_sum]

theorem a5_star_im_zero (T : Complex) (hT : T = star T) : T.im = 0 := by
  have hz := congrArg Complex.im hT
  rw [Complex.star_def, Complex.conj_im] at hz
  linarith

end ProbeA
