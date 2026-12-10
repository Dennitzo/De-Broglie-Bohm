/-
Beweis: Einzeit-Born-Statistik: keine Signalübertragung durch lokale unitäre Operationen, Born-Mittel der Bohmschen Modenenergie mit Quantenpotential und ihre Fluktuation
Kapitel: 23
Baut auf: Funktional/Synthese/KovarianteAequivarianz
Aussage: Für jede Matrix U ∈ Matrix.unitaryGroup (Fin m) ℂ, jede Amplitude ψ : Fin m → Fin n → ℂ und jedes j gilt Summe_i Complex.normSq (Summe_k U i k ψ k j) = Summe_i Complex.normSq (ψ i j) (Bobs Born-Randverteilung ist invariant unter jeder lokalen unitären Operation U ⊗ 1 Alices); für reelle ħ, a, b, t, k mit a > 0, t ≠ 0 und den als Hypothesen eingesetzten Gauß-Momenten Ex2 = 1/(2a), Ep2 = ħ^2 (a^2 + b^2)/(2a) ist das Born-Mittel ħ^2 b^2 Ex2/(2t) + t k^2 Ex2/2 + (ħ^2/(2t))(a - a^2 Ex2) der Bohmschen Energie p_B^2/(2t) + t k^2 x^2/2 + Q mit p_B = -ħ b x und Q = (ħ^2/(2t))(a - a^2 x^2) gleich Ep2/(2t) + t k^2 Ex2/2, das Born-Mittel von Q ist ħ^2 a/(4t), ohne Q ist die Differenz (Ep2/(2t) + t k^2 Ex2/2) - (ħ^2 b^2 Ex2/(2t) + t k^2 Ex2/2) exakt ħ^2 a/(4t), so dass die Gleichung ohne Q genau dann gilt, wenn ħ = 0, und für E(x) = c0 + c2 x^2 mit Ex2 = 1/(2a), Ex4 = 3/(4a^2) ist die Varianz (c0^2 + 2 c0 c2 Ex2 + c2^2 Ex4) - (c0 + c2 Ex2)^2 = c2^2/(2a^2); nicht formalisiert sind die Gaußintegrale, die die Momente Ex2, Ex4 und Ep2 liefern, und die Herkunft von p_B und Q aus dem Gaußzustand.
-/

import Mathlib

/-!
Einzeit-Formulierung (Kapitel 23), Bornsche Seite. `kein_signal` ist endlichdimensional: Alices
Raum hat die Dimension m, Bobs die Dimension n, `ψ i j` ist der Koeffizient zum Basisvektor
|i> ⊗ |j>, und Alice wendet U ⊗ 1 an; der Beweis schreibt die Quadratsumme als
Skalarprodukt star w ⬝ᵥ w und benutzt star U * U = 1. Die übrigen Sätze sind Identitäten
zwischen Born-Momenten einer Gauß-Mode mit Dichte proportional zu exp(-a x^2) (a > 0) und
Phasenparameter b: die Momente Ex2 = E[x^2], Ex4 = E[x^4] und Ep2 = E[p^2] gehen als Hypothesen
ein, ihre Herleitung durch Gaußintegrale ist nicht Gegenstand dieser Datei. Die Masse der
Mode ist t (Hamiltonfunktion p^2/(2t) + t k^2 x^2/2), das Quantenpotential des Profils
exp(-a x^2/2) ist Q = (ħ^2/(2t))(a - a^2 x^2), der Bohmsche Impuls ist p_B = -ħ b x.
-/

noncomputable section

namespace EinzeitBorn

open Matrix

/-- Die Quadratsumme der Beträge ist das Skalarprodukt star w ⬝ᵥ w (als komplexe Zahl). -/
theorem quadratsumme {m : ℕ} (w : Fin m → ℂ) :
    ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) = star w ⬝ᵥ w := by
  rw [Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]

/-- **Kein Signal.** Bobs Born-Randverteilung j -> Summe_i |psi i j|^2 ist invariant unter
jeder lokalen unitären Operation U ⊗ 1 Alices. -/
theorem kein_signal {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (ψ : Fin m → Fin n → ℂ) (j : Fin n) :
    ∑ i, Complex.normSq (∑ k, U i k * ψ k j) = ∑ i, Complex.normSq (ψ i j) := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  change ∑ i, Complex.normSq ((U *ᵥ fun k => ψ k j) i)
    = ∑ i, Complex.normSq ((fun k => ψ k j) i)
  apply Complex.ofReal_injective
  rw [quadratsumme, quadratsumme, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, hUU, vecMul_one]

/-- **Born-Mittel der Bohmschen Energie.** Mit p_B = -ħ b x und
Q = (ħ^2/(2t))(a - a^2 x^2) ist das Born-Mittel von p_B^2/(2t) + t k^2 x^2/2 + Q gleich
dem quantenmechanischen Erwartungswert Ep2/(2t) + t k^2 Ex2/2. -/
theorem mittelwert_gauss (ħ a b t k Ex2 Ep2 : ℝ) (ha : 0 < a) (ht : t ≠ 0)
    (hx : Ex2 = 1 / (2 * a)) (hp : Ep2 = ħ ^ 2 * (a ^ 2 + b ^ 2) / (2 * a)) :
    ħ ^ 2 * b ^ 2 * Ex2 / (2 * t) + t * k ^ 2 * Ex2 / 2 + (ħ ^ 2 / (2 * t)) * (a - a ^ 2 * Ex2)
      = Ep2 / (2 * t) + t * k ^ 2 * Ex2 / 2 := by
  have ha' : a ≠ 0 := ha.ne'
  subst hx hp
  field_simp
  ring

/-- Das Born-Mittel des Quantenpotentials Q = (ħ^2/(2t))(a - a^2 x^2) ist ħ^2 a/(4t). -/
theorem mittelwert_Q (ħ a t Ex2 : ℝ) (ha : 0 < a) (hx : Ex2 = 1 / (2 * a)) :
    (ħ ^ 2 / (2 * t)) * (a - a ^ 2 * Ex2) = ħ ^ 2 * a / (4 * t) := by
  have ha' : a ≠ 0 := ha.ne'
  subst hx
  field_simp
  ring

/-- **Ohne Q falsch.** Ohne das Quantenpotential fehlt dem Born-Mittel exakt
ħ^2 a/(4t) (das Mittel von Q); für a > 0 und t ≠ 0 gilt die Gleichung ohne Q daher genau
dann, wenn ħ = 0. -/
theorem mittelwert_ohne_Q_falsch (ħ a b t k Ex2 Ep2 : ℝ) (ha : 0 < a) (ht : t ≠ 0)
    (hx : Ex2 = 1 / (2 * a)) (hp : Ep2 = ħ ^ 2 * (a ^ 2 + b ^ 2) / (2 * a)) :
    (Ep2 / (2 * t) + t * k ^ 2 * Ex2 / 2) - (ħ ^ 2 * b ^ 2 * Ex2 / (2 * t) + t * k ^ 2 * Ex2 / 2)
        = ħ ^ 2 * a / (4 * t)
      ∧ (ħ ^ 2 * b ^ 2 * Ex2 / (2 * t) + t * k ^ 2 * Ex2 / 2 = Ep2 / (2 * t) + t * k ^ 2 * Ex2 / 2
        ↔ ħ = 0) := by
  have ha' : a ≠ 0 := ha.ne'
  have hd : (Ep2 / (2 * t) + t * k ^ 2 * Ex2 / 2)
      - (ħ ^ 2 * b ^ 2 * Ex2 / (2 * t) + t * k ^ 2 * Ex2 / 2) = ħ ^ 2 * a / (4 * t) := by
    subst hx hp
    field_simp
    ring
  refine ⟨hd, ⟨fun he => ?_, fun hħ => ?_⟩⟩
  · have h0 : ħ ^ 2 * a / (4 * t) = 0 := by rw [← hd, he, sub_self]
    have h4t : 4 * t ≠ 0 := mul_ne_zero four_ne_zero ht
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right h4t) with h1 | h1
    · exact pow_eq_zero_iff two_ne_zero |>.mp h1
    · exact absurd h1 ha'
  · have h0 : ħ ^ 2 * a / (4 * t) = 0 := by
      rw [hħ]
      ring
    linarith

/-- **Fluktuation der Modenenergie.** Für E(x) = c0 + c2 x^2 mit den Gauß-Momenten
Ex2 = 1/(2a), Ex4 = 3/(4a^2) ist die Born-Varianz c2^2/(2a^2). -/
theorem fluktuation_mode (a c0 c2 Ex2 Ex4 : ℝ) (ha : 0 < a) (hx2 : Ex2 = 1 / (2 * a))
    (hx4 : Ex4 = 3 / (4 * a ^ 2)) :
    (c0 ^ 2 + 2 * c0 * c2 * Ex2 + c2 ^ 2 * Ex4) - (c0 + c2 * Ex2) ^ 2 = c2 ^ 2 / (2 * a ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  subst hx2 hx4
  field_simp
  ring

end EinzeitBorn

end
