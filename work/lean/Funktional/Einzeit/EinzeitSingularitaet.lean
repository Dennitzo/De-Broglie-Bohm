/-
Beweis: Einzeit-Singularität: Wronski-Normierung der Gaußbreite, superhorizontale Breitenschranke und logarithmische Ultralokalität
Kapitel: 23
Baut auf: Funktional/Gowdy/GowdyGaussBreite
Aussage: Für komplexe Jets w0, w1 (Werte von w und w' bei t) mit w0 ungleich 0 und reelle t, hbar mit hbar ungleich 0 ist der Realteil der Breite A = -(i t/hbar) w1/w0 gleich t Im(w1 conj w0)/(hbar |w0|^2) und unter der Wronski-Normierung t Im(w1 conj w0) = 2/pi gleich (2/pi)/(hbar |w0|^2); gilt zusätzlich |w0|^2 = 1 + (4/pi^2) L^2 mit hbar > 0 und L ungleich 0, so ist Re A hbar (1 + (4/pi^2) L^2) = 2/pi, Re A hbar L^2 < pi/2 und Re A < pi/(2 hbar L^2); für reelle u, L mit 0 < L und 2 L <= u ist 0 <= (u/(u - L))^2 - 1 <= 8 L/u, und für 0 < L strebt (u/(u - L))^2 für u gegen unendlich gegen 1; nicht formalisiert sind, dass w eine Hankel-Lösung von t w'' + w' + t k^2 w = 0 mit t Im(w' conj w) = 2/pi ist, die Kleinargument-Näherung |w0|^2 = 1 + (4/pi^2)(ln(k t/2) + gamma)^2 und die Deutung u = |ln(t/2) + gamma|, L = ln K, unter der (u/(u - L))^2 das Verhältnis a_K/a_1 der superhorizontalen Breiten pi/(2 hbar L_k^2) ist.
-/

import Mathlib

/-!
Gaußbreite der Gowdy-Mode nahe der Singularität t -> 0 (Kapitel 23). Die Breite
A = -(i t/hbar) w'/w und die Formel für ihren Realteil sind aus GowdyGaussBreite
wiederholt. Die Wronski-Normierung t Im(w' conj w) = 2/pi und die Kleinargument-Form von
|w|^2 gehen als Hypothesen über die Jets w0, w1 an einem Zeitpunkt ein; Bessel- und
Hankel-Funktionen werden nicht konstruiert. Die Sätze über u und L sind eine reelle
Ungleichung und ein Grenzwert für u gegen unendlich.
-/

open Complex ComplexConjugate

noncomputable section

namespace EinzeitSingularitaet

/-- Komplexe Breite A = -(i t/hbar) w1/w0 aus den Jets w0 = w(t), w1 = w'(t)
(wie in GowdyGaussBreite). -/
def A (ħ t : ℝ) (w0 w1 : ℂ) : ℂ := -(I * t / ħ) * w1 / w0

/-- **Realteil der Breite** (wie in GowdyGaussBreite): Re A = t Im(w1 conj w0)/(hbar |w0|^2). -/
theorem re_breite (ħ t : ℝ) (w0 w1 : ℂ) (hħ : ħ ≠ 0) (hw : w0 ≠ 0) :
    (A ħ t w0 w1).re = t * (w1 * conj w0).im / (ħ * normSq w0) := by
  have hn : normSq w0 ≠ 0 := (normSq_pos.mpr hw).ne'
  unfold A
  simp [div_re, div_im, mul_re, mul_im]
  field_simp
  ring

/-- **Wronski-Normierung.** Unter t Im(w1 conj w0) = 2/pi ist der Realteil der Breite
Re A = (2/pi)/(hbar |w0|^2). -/
theorem breite_wronski (ħ t : ℝ) (w0 w1 : ℂ) (hħ : ħ ≠ 0) (hw : w0 ≠ 0)
    (hW : t * (w1 * conj w0).im = 2 / Real.pi) :
    (A ħ t w0 w1).re = t * (w1 * conj w0).im / (ħ * normSq w0)
      ∧ (A ħ t w0 w1).re = (2 / Real.pi) / (ħ * normSq w0) := by
  have h := re_breite ħ t w0 w1 hħ hw
  refine ⟨h, ?_⟩
  rw [h, hW]

/-- **Kleines Argument.** Mit |w0|^2 = 1 + (4/pi^2) L^2 ist
Re A hbar (1 + (4/pi^2) L^2) = 2/pi und Re A hbar L^2 < pi/2; die superhorizontale Breite
ist also durch pi/(2 hbar L^2) beschränkt. -/
theorem breite_kleines_argument (ħ t L : ℝ) (w0 w1 : ℂ) (hħ : 0 < ħ) (hL : L ≠ 0)
    (hw : w0 ≠ 0) (hW : t * (w1 * conj w0).im = 2 / Real.pi)
    (hn : normSq w0 = 1 + (4 / Real.pi ^ 2) * L ^ 2) :
    (A ħ t w0 w1).re * ħ * (1 + (4 / Real.pi ^ 2) * L ^ 2) = 2 / Real.pi
      ∧ (A ħ t w0 w1).re * ħ * L ^ 2 < Real.pi / 2
      ∧ (A ħ t w0 w1).re < Real.pi / (2 * ħ * L ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi' : Real.pi ≠ 0 := hpi.ne'
  have hħ' : ħ ≠ 0 := hħ.ne'
  have hpos : 1 + (4 / Real.pi ^ 2) * L ^ 2 ≠ 0 := by positivity
  have hq : Real.pi ^ 2 + 4 * L ^ 2 ≠ 0 := by positivity
  have ha : (A ħ t w0 w1).re = (2 / Real.pi) / (ħ * (1 + (4 / Real.pi ^ 2) * L ^ 2)) := by
    rw [(breite_wronski ħ t w0 w1 hħ' hw hW).2, hn]
  have h2 : (A ħ t w0 w1).re * ħ * L ^ 2 < Real.pi / 2 := by
    have e : (A ħ t w0 w1).re * ħ * L ^ 2
        = 2 * Real.pi * L ^ 2 / (Real.pi ^ 2 + 4 * L ^ 2) := by
      rw [ha]
      field_simp
    rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_pos hpi 3]
  refine ⟨?_, h2, ?_⟩
  · rw [ha]
    field_simp
  · rw [lt_div_iff₀ (by positivity)]
    linarith

/-- **Breitenverhältnis.** Für 0 < L und 2 L <= u ist
0 <= (u/(u - L))^2 - 1 <= 8 L/u. -/
theorem breiten_verhaeltnis (u L : ℝ) (hL : 0 < L) (hu : 2 * L ≤ u) :
    0 ≤ (u / (u - L)) ^ 2 - 1 ∧ (u / (u - L)) ^ 2 - 1 ≤ 8 * L / u := by
  have hd : 0 < u - L := by linarith
  have hd' : u - L ≠ 0 := hd.ne'
  have hu0 : 0 < u := by linarith
  have e : (u / (u - L)) ^ 2 - 1 = L * (2 * u - L) / (u - L) ^ 2 := by
    field_simp
    ring
  rw [e]
  constructor
  · exact div_nonneg (mul_nonneg hL.le (by linarith)) (sq_nonneg _)
  · rw [div_le_div_iff₀ (pow_pos hd 2) hu0]
    nlinarith [mul_nonneg hL.le (sq_nonneg (u - 2 * L)),
      mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hu), pow_pos hL 3]

/-- **Logarithmische Ultralokalität.** Für 0 < L strebt (u/(u - L))^2 für u gegen
unendlich gegen 1. -/
theorem breiten_grenzwert (L : ℝ) (hL : 0 < L) :
    Filter.Tendsto (fun u : ℝ => (u / (u - L)) ^ 2) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun u : ℝ => 8 * L / u) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hob : Filter.Tendsto (fun u : ℝ => 1 + 8 * L / u) Filter.atTop (nhds 1) := by
    have h1 := h0.const_add 1
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hob ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 * L)] with u hu
    linarith [(breiten_verhaeltnis u L hL hu).1]
  · filter_upwards [Filter.eventually_ge_atTop (2 * L)] with u hu
    linarith [(breiten_verhaeltnis u L hL hu).2]

end EinzeitSingularitaet

end
