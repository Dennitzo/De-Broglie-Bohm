/-
Beweis: Oszillatorzeit und globale Existenz der Bohmschen Bahnen im Einzeit-Gowdy-Träger
Kapitel: 24
Baut auf: keine
Aussage: Die Verkettung einer Bahn in der Oszillatorzeit mit der Zeitabbildung hat nach der Kettenregel die mit der Zeitrate multiplizierte Oszillatorgeschwindigkeit; die Chirp-Kürzung der reduzierten Geschwindigkeit ist eine algebraische Identität, sofern die Breite positiv und die Flächenzeit nicht null ist; und aus einer positiven Oszillatorzeit-Rate folgt die strenge Monotonie der Oszillatorzeit auf der positiven Halbachse.
-/

import Mathlib

/-!
Oszillatorzeit der Einzeit-Gowdy-Moden (Kapitel 24). Für eine Mode mit Breite
sigma = (2a)^(-1/2) und Chirp b gilt adot = 2 hbar a b / t. In der reduzierten
Variablen X = sqrt(a) x kürzt sich der Chirp-Term gegen den Breitenterm, und die
Bahn folgt der Gleichung des Standard-Oszillators in der Zeit vartheta mit
thetadot = hbar a / t. Der dritte Satz hält fest, dass eine positive Rate die
Zeitabbildung streng monoton macht; daraus folgt die Umkehrbarkeit zwischen
Flächenzeit und Oszillatorzeit.

Nicht in diesen Sätzen enthalten sind die Hankel-Lösung, die Asymptotik von
vartheta an der Singularität und die Existenz der Oszillatorbahnen selbst; diese
gehen als Voraussetzungen beziehungsweise als Literaturbefund ein.
-/

open Set

noncomputable section

namespace EinzeitExistenz

/-- **Kettenregel der Oszillatorzeit.** Löst die Bahn in der Oszillatorzeit die
Gleichung mit Geschwindigkeit f und hat die Zeitabbildung dort die Ableitung g,
so hat die verkettete Bahn die Ableitung g mal f. -/
theorem oszillatorzeit_kettenregel (X ϑ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ)
    (hX : HasDerivAt X (f (X (ϑ t)) (ϑ t)) (ϑ t))
    (hϑ : HasDerivAt ϑ (g t) t) :
    HasDerivAt (fun s => X (ϑ s)) (g t * f (X (ϑ t)) (ϑ t)) t := by
  have h := hX.comp t hϑ
  simpa [mul_comm] using h

/-- **Chirp-Kürzung.** Für positive Breite und nichtverschwindende Flächenzeit
hebt sich der Chirp-Term der reduzierten Geschwindigkeit gegen den Breitenterm,
sodass nur die mit der Breite gewichtete Oszillatorgeschwindigkeit bleibt. -/
theorem chirp_kuerzung (a b x I ħ t : ℝ) (ha : 0 < a) (ht : t ≠ 0) :
    Real.sqrt a * (-(ħ * b * x / t) + ħ * Real.sqrt a / t * I)
      + (2 * ħ * a * b / t) / (2 * Real.sqrt a) * x = ħ * a / t * I := by
  have hs : Real.sqrt a ≠ 0 := by positivity
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
  have hsq' : Real.sqrt a ^ 2 = a := by rw [sq, hsq]
  field_simp
  rw [hsq']
  ring

/-- **Strenge Monotonie der Oszillatorzeit.** Ist die Rate der Oszillatorzeit auf
der positiven Halbachse positiv, so wächst die Oszillatorzeit dort streng monoton;
die Zeitabbildung ist damit umkehrbar. -/
theorem oszillatorzeit_streng_monoton (ϑ : ℝ → ℝ) (a : ℝ → ℝ) (ħ : ℝ)
    (hħ : 0 < ħ) (ha : ∀ t, 0 < t → 0 < a t)
    (hϑ : ∀ t, 0 < t → HasDerivAt ϑ (ħ * a t / t) t) :
    StrictMonoOn ϑ (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos
  · exact convex_Ioi 0
  · intro t ht
    exact (hϑ t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hϑ t ht).deriv]
    have ht0 : (0 : ℝ) < t := ht
    exact div_pos (mul_pos hħ (ha t ht0)) ht0

end EinzeitExistenz

