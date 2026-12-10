/-
Beweis: Gowdy-Bianchi-Schliessung erster Ordnung: Defekt mit Lapse-Störung, Schließungsäquivalenz, Translations-Nullmode, periodische Nullmode und Potential-Schließung
Kapitel: 19
Baut auf: Funktional/Gowdy/GowdyIntegrabilitaet; Funktional/Gowdy/GowdyFlaechenLapse; Funktional/Gowdy/GowdyBianchiBilanz
Aussage: Mit den Jets dP, dH aus GowdyIntegrabilitaet, der Bohmschen Gleichung t*qtt+qt-t*qpp=-f und der Lapse-Beziehung ℓ_{tθ}=-(Qθ-Xθ) gilt -ℓ_{tθ}+(dP-dH)-Qθ=-(qp*f+Xθ); dieser Ausdruck ist genau dann null, wenn Xθ=-qp*f. Ist Qf konstant und hat bei 0 die Ableitung L, so ist L=0. Für 2π-periodische stetige y, A mit (y*e^A)'=β*e^A ist das Integral von β*e^A über eine Periode null; damit ist y θ = e^{-Aθ}(c+∫₀^θ β e^A) periodisch. Aus Xθ=-g1*qp und Qθ=g1*qp folgt Xθ=-Qθ.
-/

import Mathlib

noncomputable section

namespace GowdyBianchiSchliessung

/-- Impulsdichte als Jet (wiederholt aus GowdyIntegrabilitaet). -/
def dP (t qt qtt qp qtp : ℝ) : ℝ := (qt + t * qtt) * qp + t * qt * qtp

/-- theta-Ableitung der Energiedichte als Jet (wiederholt aus GowdyIntegrabilitaet). -/
def dH (t qt qp qpp qtp : ℝ) : ℝ := t * (qt * qtp + qp * qpp)

/-- Impulsbilanz (wiederholt aus GowdyIntegrabilitaet). -/
theorem impulsbilanz (t qt qtt qp qpp qtp : ℝ) :
    dP t qt qtt qp qtp - dH t qt qp qpp qtp = qp * (t * qtt + qt - t * qpp) := by
  unfold dP dH
  ring

/-- Defekt mit Lapse-Störung erster Ordnung. -/
theorem defekt_lapse_erste_ordnung (t qt qtt qp qpp qtp f Qθ Xθ ℓtθ : ℝ)
    (hB : t * qtt + qt - t * qpp = -f)
    (hℓ : ℓtθ = -(Qθ - Xθ)) :
    -ℓtθ + (dP t qt qtt qp qtp - dH t qt qp qpp qtp) - Qθ = -(qp * f + Xθ) := by
  have h1 : dP t qt qtt qp qtp - dH t qt qp qpp qtp = -qp * f := by
    rw [impulsbilanz, hB]
    ring
  have h2 : -ℓtθ = Qθ - Xθ := by rw [hℓ]; ring
  rw [h1, h2]
  ring

/-- Die Schließung verschwindet genau für Xθ = -qp*f. -/
theorem schliessung_iff (t qt qtt qp qpp qtp f Qθ Xθ ℓtθ : ℝ)
    (hB : t * qtt + qt - t * qpp = -f)
    (hℓ : ℓtθ = -(Qθ - Xθ)) :
    (-ℓtθ + (dP t qt qtt qp qtp - dH t qt qp qpp qtp) - Qθ = 0 ↔ Xθ = -qp * f) := by
  have h1 : dP t qt qtt qp qtp - dH t qt qp qpp qtp = -qp * f := by
    rw [impulsbilanz, hB]
    ring
  have h2 : -ℓtθ = Qθ - Xθ := by rw [hℓ]; ring
  rw [h1, h2]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Translations-Nullmode: eine konstante Funktion hat Ableitung null. -/
theorem translation_nullmode (Qf : ℝ → ℝ) (L : ℝ)
    (hconst : ∀ ε, Qf ε = Qf 0) (hderiv : HasDerivAt Qf L 0) :
    L = 0 := by
  have hconst' : Qf = fun _ => Qf 0 := funext hconst
  have h0 : HasDerivAt Qf 0 0 := by
    rw [hconst']
    exact hasDerivAt_const 0 (Qf 0)
  exact hderiv.unique h0

/-- Periodische Nullmode: das Integral einer Totalableitung über eine Periode ist null. -/
theorem nullmode_notwendig (y A β : ℝ → ℝ)
    (hβ : Continuous β) (hA : Continuous A)
    (hderiv : ∀ θ, HasDerivAt (fun s => y s * Real.exp (A s)) (β θ * Real.exp (A θ)) θ)
    (hy : y (2 * Real.pi) = y 0) (hAp : A (2 * Real.pi) = A 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, β θ * Real.exp (A θ) = 0 := by
  have hI : IntervalIntegrable (fun θ : ℝ => β θ * Real.exp (A θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hβ.mul (Real.continuous_exp.comp hA)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hI]
  simp [hy, hAp]

/-- Die geführte Nullmode ist periodisch, wenn das Integral über eine Periode null ist. -/
theorem nullmode_periodisch (β A : ℝ → ℝ) (c : ℝ)
    (hAper : A (2 * Real.pi) = A 0)
    (hint : ∫ θ in (0:ℝ)..2 * Real.pi, β θ * Real.exp (A θ) = 0) :
    let y := fun θ => Real.exp (-A θ) * (c + ∫ s in (0:ℝ)..θ, β s * Real.exp (A s))
    y (2 * Real.pi) = y 0 := by
  dsimp only
  simp [hAper, hint]

/-- Potential-Schließung: Xθ = -g1*qp und Qθ = g1*qp geben Xθ = -Qθ. -/
theorem potential_schliessung (Xθ Qθ g1 qp : ℝ)
    (hX : Xθ = -g1 * qp) (hQ : Qθ = g1 * qp) :
    Xθ = -Qθ := by
  rw [hX, hQ]
  ring

end GowdyBianchiSchliessung

end
