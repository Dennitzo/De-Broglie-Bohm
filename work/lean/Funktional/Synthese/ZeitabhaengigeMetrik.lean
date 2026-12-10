/-
Beweis: Zeitabhängige Konfigurationsmetrik: Gowdy-Kontrolle des Terms (d_s G) P, Produktregel der Führung und Kontinuität der Halbdichte
Kapitel: 22
Baut auf: Funktional/Synthese/KovarianteBewegung
Aussage: Für q, P: R -> R und t > 0 mit P(s) = s q'(s) für alle s > 0 und P'(t) = -t k^2 q(t) hat q' bei t die Ableitung -q'(t)/t - k^2 q(t), und dieser Wert ist G^{qq} P' + (d_s G^{qq}) P mit G^{qq} = 1/s, wobei s -> 1/s bei t die Ableitung -1/t^2 hat und (-1/t^2) P(t) = -q'(t)/t ist; in endlicher Dimension n ist mit u^A = G^{AB} P_B der Jet udot^A = Sum_B (G_t^{AB} + Sum_C d_C G^{AB} u^C) P_B + Sum_B G^{AB} Pdot_B gleich Sum_B G^{AB} Pdot_B + Sum_B G_t^{AB} P_B + Sum_B Sum_C d_C G^{AB} u^C P_B, und haben s -> G^{AB}(s) bei t die Ableitungen G_t^{AB} + Sum_C d_C G^{AB} u^C (Kettenregel entlang der Bahn als Hypothese) und s -> P_B(s) die Ableitungen Pdot_B, so hat s -> u^A(s) bei t die Ableitung udot^A; für reelle mu ungleich 0, mu_t, R^2, R^2_t, div(mu J) und N gilt R^2_t + N div(mu J)/mu = -R^2 mu_t/mu genau dann, wenn mu_t R^2 + mu R^2_t + N div(mu J) = 0 (Kontinuität von mu R^2 mit dem Fluss mu N J).
-/

import Mathlib

/-!
Zeitabhängige Konfigurationsmetrik (Kapitel 22). Die eindimensionale Kontrolle ist die
Gowdy-Mode mit G^{qq}(s) = 1/s, für die die Führung q' = G^{qq} P gilt; ihre zweite
Ableitung enthält neben G^{qq} P' den Term (d_s G^{qq}) P. Im Fall endlicher Dimension
wird die Ableitung von G^{AB} entlang der Bahn als Hypothese (Kettenregel
d/ds G^{AB}(s, q(s)) = d_s G^{AB} + u^C d_C G^{AB}) eingesetzt.
-/

noncomputable section

namespace ZeitabhaengigeMetrik

variable {n : ℕ}

/-- **Metrikterm.** Für G^{qq}(s) = 1/s ist d_s G^{qq} = -1/t^2 bei t, und mit
P(t) = t q'(t) ist (d_s G^{qq}) P = -q'(t)/t. -/
theorem metrikterm (q P : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hP : P t = t * deriv q t) :
    HasDerivAt (fun s => 1 / s) (-1 / t ^ 2) t ∧ (-1 / t ^ 2) * P t = -(deriv q t) / t := by
  constructor
  · convert hasDerivAt_inv ht.ne' using 1
    · funext s
      exact one_div s
    · ring
  · rw [hP]
    field_simp

/-- **Gowdy-Kontrolle.** Aus P(s) = s q'(s) (s > 0) und P'(t) = -t k^2 q(t) folgt
q''(t) = -q'(t)/t - k^2 q(t), und dieser Wert ist G^{qq} P' + (d_s G^{qq}) P. -/
theorem gowdy_kontrolle (q P : ℝ → ℝ) (k t : ℝ) (ht : 0 < t)
    (hP : ∀ s, 0 < s → P s = s * deriv q s)
    (hPd : HasDerivAt P (-(t * k ^ 2 * q t)) t) :
    HasDerivAt (deriv q) (-(deriv q t) / t - k ^ 2 * q t) t
      ∧ -(deriv q t) / t - k ^ 2 * q t
        = (1 / t) * (-(t * k ^ 2 * q t)) + (-1 / t ^ 2) * P t := by
  have hev : deriv q =ᶠ[nhds t] fun s => (1 / s) * P s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    rw [hP s hs]
    field_simp
  have heq : -(deriv q t) / t - k ^ 2 * q t
      = (1 / t) * (-(t * k ^ 2 * q t)) + (-1 / t ^ 2) * P t := by
    rw [hP t ht]
    field_simp
    ring
  have hinv := (metrikterm q P t ht (hP t ht)).1
  refine ⟨?_, heq⟩
  rw [heq]
  convert (hinv.fun_mul hPd).congr_of_eventuallyEq hev using 1
  ring

/-- Führungsfeld u^A = G^{AB} P_B. -/
def u (G : Fin n → Fin n → ℝ) (P : Fin n → ℝ) (A : Fin n) : ℝ := ∑ B, G A B * P B

/-- Ableitung des Führungsfeldes entlang der Bahn als Jet. -/
def udot (G Gt : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (P Pdot : Fin n → ℝ)
    (A : Fin n) : ℝ :=
  ∑ B, (Gt A B + ∑ C, dG C A B * u G P C) * P B + ∑ B, G A B * Pdot B

/-- **Zerlegung.** udot^A = G^{AB} Pdot_B + G_t^{AB} P_B + d_C G^{AB} u^C P_B; der zweite
und dritte Summand sind der Term (d_s G^{AB}) P_B. -/
theorem zerlegung (G Gt : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (P Pdot : Fin n → ℝ) (A : Fin n) :
    udot G Gt dG P Pdot A
      = ∑ B, G A B * Pdot B + ∑ B, Gt A B * P B + ∑ B, ∑ C, dG C A B * u G P C * P B := by
  unfold udot
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  ring

/-- **Produktregel.** Haben die Komponenten von G und P entlang der Bahn die
angegebenen Ableitungen, so hat u^A die Ableitung udot^A. -/
theorem geschwindigkeit_ableitung (Gs : ℝ → Fin n → Fin n → ℝ) (Ps : ℝ → Fin n → ℝ) (t : ℝ)
    (Gt : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (Pdot : Fin n → ℝ)
    (hG : ∀ A B, HasDerivAt (fun s => Gs s A B) (Gt A B + ∑ C, dG C A B * u (Gs t) (Ps t) C) t)
    (hP : ∀ B, HasDerivAt (fun s => Ps s B) (Pdot B) t) (A : Fin n) :
    HasDerivAt (fun s => u (Gs s) (Ps s) A) (udot (Gs t) Gt dG (Ps t) Pdot A) t := by
  unfold u udot
  convert HasDerivAt.fun_sum (fun B _ => (hG A B).fun_mul (hP B)) using 1
  rw [Finset.sum_add_distrib]

/-- **Halbdichte.** Für mu ungleich 0 ist die Transportgleichung
R^2_t + N div(mu J)/mu = -R^2 mu_t/mu äquivalent zur Kontinuitätsgleichung
mu_t R^2 + mu R^2_t + N div(mu J) = 0 der Dichte mu R^2 mit dem Fluss mu N J. -/
theorem halbdichte (μ μt R2 R2t divμJ N : ℝ) (hμ : μ ≠ 0) :
    R2t + N * divμJ / μ = -R2 * μt / μ ↔ μt * R2 + μ * R2t + N * divμJ = 0 := by
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

end ZeitabhaengigeMetrik

end
