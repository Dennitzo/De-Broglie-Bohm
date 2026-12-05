/-
Beweis: Ricci-Skalar des flachen FLRW-Modells in Hubble-Form
Kapitel: 1
Baut auf: keine
Aussage: Für einen positiven, zweimal differenzierbaren Skalenfaktor a mit H = a'/a gilt H' = a''/a - H^2, und der Ricci-Skalar des räumlich flachen FLRW-Modells in der Form R = 6(a''/a + (a'/a)^2) ist gleich 6(H' + 2 H^2); die Koordinatenrechnung von R aus der Metrik selbst ist vorausgesetzt.
-/

import Mathlib

namespace RicciSkalarHubble

/-- Ableitung des Hubble-Parameters. -/
theorem hubble_hasDerivAt (a da : ℝ → ℝ) (t dda : ℝ) (ha : a t ≠ 0)
    (h1 : HasDerivAt a (da t) t) (h2 : HasDerivAt da dda t) :
    HasDerivAt (fun s => da s / a s) (dda / a t - (da t / a t) ^ 2) t := by
  convert h2.div h1 ha using 1
  field_simp

/-- R = 6(a''/a + (a'/a)^2) = 6(H' + 2H^2). -/
theorem ricci_hubble_form (a da dda : ℝ) :
    6 * (dda / a + (da / a) ^ 2) = 6 * ((dda / a - (da / a) ^ 2) + 2 * (da / a) ^ 2) := by
  ring

end RicciSkalarHubble
