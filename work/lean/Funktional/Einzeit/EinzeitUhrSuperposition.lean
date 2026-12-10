/-
Beweis: Phasenformel, Vorzeichenwechsel und Erhaltung der Nullmoden-Variablen bei Superpositionen
Kapitel: 24
Baut auf: keine
Aussage: Für zwei komplexe Superpositionsterme ist der Imaginärteil der gewichteten Phase gleich r1 r2 sin(phi1-phi2)(eps1-eps2) geteilt durch r1^2+r2^2+2 r1 r2 cos(phi1-phi2); die konkrete Funktion -sin u/(2+2 cos u) nimmt bei u=pi/2 und u=-pi/2 entgegengesetzte Vorzeichen an; und aus nudot = kappa S'/(4R) und Rdot = -kappa S' folgt, dass u = nu + ln R/4 die Ableitung null hat.
-/

import Mathlib

noncomputable section

namespace EinzeitUhrSuperposition

open Complex

/-- **Phasenformel zweier Superpositionsterme.** Für zwei Terme mit Beträgen r1, r2,
Phasen phi1, phi2 und Gewichten eps1, eps2 ist der Imaginärteil der gewichteten Phase
gleich r1 r2 sin(phi1-phi2)(eps1-eps2), geteilt durch das Betragsquadrat der Summe. -/
theorem phasenformel_zwei_terme (ε₁ ε₂ r₁ r₂ φ₁ φ₂ : ℝ) :
    Complex.im ((ε₁ * r₁ * Complex.exp (φ₁ * Complex.I)
        + ε₂ * r₂ * Complex.exp (φ₂ * Complex.I)) /
      (r₁ * Complex.exp (φ₁ * Complex.I) + r₂ * Complex.exp (φ₂ * Complex.I))) =
    r₁ * r₂ * Real.sin (φ₁ - φ₂) * (ε₁ - ε₂) /
      (r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂)) := by
  set A : ℝ := ε₁ * r₁ * Real.cos φ₁ + ε₂ * r₂ * Real.cos φ₂
  set B : ℝ := ε₁ * r₁ * Real.sin φ₁ + ε₂ * r₂ * Real.sin φ₂
  set C : ℝ := r₁ * Real.cos φ₁ + r₂ * Real.cos φ₂
  set D : ℝ := r₁ * Real.sin φ₁ + r₂ * Real.sin φ₂
  have hz : (r₁ : ℂ) * Complex.exp (φ₁ * Complex.I) + r₂ * Complex.exp (φ₂ * Complex.I)
      = (C : ℂ) + (D : ℂ) * Complex.I := by
    simp [C, D, Complex.exp_mul_I]
    ring
  have hzaehler : ε₁ * r₁ * Complex.exp (φ₁ * Complex.I)
      + ε₂ * r₂ * Complex.exp (φ₂ * Complex.I) = (A : ℂ) + (B : ℂ) * Complex.I := by
    simp [A, B, Complex.exp_mul_I]
    ring
  rw [hz, hzaehler, Complex.div_im]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, add_zero,
    zero_add, sub_zero, mul_one, mul_zero]
  have hden : Complex.normSq ((C : ℂ) + (D : ℂ) * Complex.I) = C ^ 2 + D ^ 2 := by
    simp [Complex.normSq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hden]
  have hnum : B * C - A * D = r₁ * r₂ * Real.sin (φ₁ - φ₂) * (ε₁ - ε₂) := by
    simp only [A, B, C, D]
    rw [Real.sin_sub]
    ring
  have hnenner : C ^ 2 + D ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
    simp only [C, D]
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq φ₁, Real.sin_sq_add_cos_sq φ₂]
  rw [← sub_div, hnum, hnenner]

/-- **Gegenbeispiel zum festen Vorzeichen.** Die Funktion -sin u/(2+2 cos u) ist bei
u = pi/2 negativ und bei u = -pi/2 positiv; die Phase einer echten Superposition
wechselt also das Vorzeichen. -/
theorem vorzeichenwechsel_gegenbeispiel :
    ∃ u₁ u₂ : ℝ,
      (fun u => -Real.sin u / (2 + 2 * Real.cos u)) u₁ < 0 ∧
        (fun u => -Real.sin u / (2 + 2 * Real.cos u)) u₂ > 0 := by
  refine ⟨Real.pi / 2, -Real.pi / 2, ?_, ?_⟩
  · rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · rw [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num

/-- **Erhaltung von u = nu + ln R/4.** Aus Rdot = -kappa S' und nudot = kappa S'/(4R)
folgt, dass u entlang der Bahn die Ableitung null hat. -/
theorem u_erhaltung_superposition (ν R : ℝ → ℝ) (κ S' t : ℝ)
    (hR : HasDerivAt R (-κ * S') t) (hν : HasDerivAt ν (κ * S' / (4 * R t)) t)
    (hRne : R t ≠ 0) :
    HasDerivAt (fun s => ν s + Real.log (R s) / 4) 0 t := by
  have hlog : HasDerivAt (fun s => Real.log (R s)) (-κ * S' / R t) t := by
    have h := hR.log hRne
    convert h using 1
    field_simp
  have h := hν.add (hlog.div_const 4)
  convert h using 1
  field_simp
  ring

end EinzeitUhrSuperposition
