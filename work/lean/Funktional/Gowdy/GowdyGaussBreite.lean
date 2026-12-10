/-
Beweis: Gowdy-Mode: Gaußbreite, Linearisierung der Breitengleichung, Bahnskalierung, Abel-Erhaltung, Ermakov-Polarform und Quantenkraft
Kapitel: 19
Baut auf: keine
Aussage: Für komplexe Jets w0, w1, w2 (Werte von w, w', w'' bei t) mit w0 ungleich 0, reelle t ungleich 0, hbar ungleich 0 und k sei A = -(i t/hbar) w1/w0 und Adot = -(i/hbar)(w1/w0 + t w2/w0 - t w1^2/w0^2); dann ist -(i hbar/2) Adot + hbar^2 A^2/(2t) - t k^2/2 = -(t w2 + w1 + t k^2 w0)/(2 w0), die Breitengleichung gilt also genau dann, wenn t w2 + w1 + t k^2 w0 = 0; ist w: R -> C bei t differenzierbar mit w(t) = w0 ungleich 0 und Ableitung w1 und hat w' bei t die Ableitung w2, so hat s -> -(i s/hbar) w'(s)/w(s) bei t die Ableitung Adot; es gilt Re A = t Im(w1 conj w0)/(hbar |w0|^2) und -hbar Im A/t = Re(w1 conj w0)/|w0|^2; unter t w2 + w1 + t k^2 w0 = 0 verschwindet der Jet Im(w1 conj w0) + t Im(w2 conj w0) + t Im(w1 conj w1) der Ableitung von t Im(w' conj w); in Polarform mit reellen Jets rho, rho1, rho2, phi1, phi2 und W0 = rho, W1 = rho1 + i rho phi1, W2 = rho2 + 2 i rho1 phi1 + i rho phi2 - rho phi1^2 ist Re(t W2 + W1 + t k^2 W0) = rho1 + t (rho2 + k^2 rho - rho phi1^2) und rho Im(t W2 + W1 + t k^2 W0) = rho^2 phi1 + 2 t rho rho1 phi1 + t rho^2 phi2, aus t rho^2 phi1 = c folgt für rho ungleich 0 t rho phi1^2 = c^2/(t rho^3) und Re A = c/(hbar rho^2), und aus t W2 + W1 + t k^2 W0 = 0 folgen rho^2 phi1 + 2 t rho rho1 phi1 + t rho^2 phi2 = 0 und die Ermakov-Gleichung rho1 + t (rho2 + k^2 rho) = c^2/(t rho^3); für das Gaußprofil R = e^{-a delta^2/2} ist -(hbar^2/(2t)) R''/R = Qf(delta) = hbar^2 a/(2t) - hbar^2 a^2 delta^2/(2t), Qf hat nach delta die Ableitung -hbar^2 a^2 delta/t, und mit a = c/(hbar rho^2) ist hbar^2 a^2 delta/t = c^2 delta/(t rho^4).
-/

import Mathlib

/-!
Gaußzustand der Gowdy-Mode mit dem Operator -(hbar^2/(2t)) d_q^2 + t k^2 q^2/2
(Kapitel 19). Die komplexe Breite A(t) des Ansatzes exp(-A q^2/2 + i gamma) wird durch
A = -(i t/hbar) w'/w linearisiert; w erfüllt dann t w'' + w' + t k^2 w = 0, die
Bessel-Gleichung nullter Ordnung in k t. Bis auf `breite_ableitung` und
`quantenpotential_gauss`, `quantenkraft` (wirkliche Ableitungen) sind alle Sätze
Jet-Identitäten an einem Zeitpunkt t. Existenz und Nullstellenfreiheit von w auf einem
Intervall sind nicht Gegenstand dieser Datei.
-/

open Complex ComplexConjugate

noncomputable section

namespace GowdyGaussBreite

/-- Komplexe Breite A = -(i t/hbar) w1/w0 aus den Jets w0 = w(t), w1 = w'(t). -/
def A (ħ t : ℝ) (w0 w1 : ℂ) : ℂ := -(I * t / ħ) * w1 / w0

/-- Zeitableitung der Breite als Jet: -(i/hbar)(w1/w0 + t w2/w0 - t w1^2/w0^2). -/
def Adot (ħ t : ℝ) (w0 w1 w2 : ℂ) : ℂ :=
  -(I / ħ) * (w1 / w0 + t * w2 / w0 - t * w1 ^ 2 / w0 ^ 2)

/-- **Linearisierung der Breitengleichung.** -/
theorem breite_linear (ħ t k : ℝ) (w0 w1 w2 : ℂ) (hħ : ħ ≠ 0) (ht : t ≠ 0) (hw : w0 ≠ 0) :
    -(I * ħ / 2) * Adot ħ t w0 w1 w2 + ħ ^ 2 * A ħ t w0 w1 ^ 2 / (2 * t) - t * k ^ 2 / 2
      = -(t * w2 + w1 + t * k ^ 2 * w0) / (2 * w0) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have key : -(I * ħ / 2) * Adot ħ t w0 w1 w2 + ħ ^ 2 * A ħ t w0 w1 ^ 2 / (2 * t) - t * k ^ 2 / 2
      - (-(t * w2 + w1 + t * k ^ 2 * w0) / (2 * w0)) = (I ^ 2 + 1) * ((w1 + t * w2) / (2 * w0)) := by
    unfold A Adot
    field_simp
    ring
  rw [I_sq] at key
  have h0 : (-1 + 1 : ℂ) = 0 := by norm_num
  rw [h0, zero_mul, sub_eq_zero] at key
  exact key

/-- Die Breitengleichung -(i hbar/2) Adot + hbar^2 A^2/(2t) - t k^2/2 = 0 gilt genau dann,
wenn der Jet die lineare Gleichung t w2 + w1 + t k^2 w0 = 0 erfüllt. -/
theorem breite_aequivalent (ħ t k : ℝ) (w0 w1 w2 : ℂ) (hħ : ħ ≠ 0) (ht : t ≠ 0)
    (hw : w0 ≠ 0) :
    -(I * ħ / 2) * Adot ħ t w0 w1 w2 + ħ ^ 2 * A ħ t w0 w1 ^ 2 / (2 * t) - t * k ^ 2 / 2 = 0
      ↔ t * w2 + w1 + t * k ^ 2 * w0 = 0 := by
  have h2 : (2 * w0) ≠ 0 := mul_ne_zero two_ne_zero hw
  rw [breite_linear ħ t k w0 w1 w2 hħ ht hw, neg_div, neg_eq_zero, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right h2, fun h => Or.inl h⟩

/-- **Ableitung der Breite.** Ist w bei t differenzierbar mit w(t) = w0 ungleich 0 und
Ableitung w1 und hat w' bei t die Ableitung w2, so hat
s -> A(s) = -(i s/hbar) w'(s)/w(s) bei t die Ableitung Adot. -/
theorem breite_ableitung (ħ t : ℝ) (w : ℝ → ℂ) (w0 w1 w2 : ℂ) (hw0 : w t = w0) (h0 : w0 ≠ 0)
    (hw : HasDerivAt w w1 t) (hw' : HasDerivAt (deriv w) w2 t) :
    HasDerivAt (fun s => A ħ s (w s) (deriv w s)) (Adot ħ t w0 w1 w2) t := by
  have hd : deriv w t = w1 := hw.deriv
  have hs : HasDerivAt (fun s : ℝ => -(I * (s : ℂ) / (ħ : ℂ))) (-(I / ħ)) t := by
    have h1 := ((hasDerivAt_id' t).ofReal_comp).const_mul (-(I / (ħ : ℂ)))
    convert h1 using 1
    · funext s; ring
    · simp
  have hq := (hs.fun_mul hw').fun_div hw (by rw [hw0]; exact h0)
  unfold A Adot
  convert hq using 1
  rw [hd, hw0]
  field_simp
  ring

/-- **Realteil der Breite.** Re A = t Im(w1 conj w0)/(hbar |w0|^2). -/
theorem re_breite (ħ t : ℝ) (w0 w1 : ℂ) (hħ : ħ ≠ 0) (hw : w0 ≠ 0) :
    (A ħ t w0 w1).re = t * (w1 * conj w0).im / (ħ * normSq w0) := by
  have hn : normSq w0 ≠ 0 := (normSq_pos.mpr hw).ne'
  unfold A
  simp [div_re, div_im, mul_re, mul_im]
  field_simp
  ring

/-- **Bahnskalierung.** Die Führung dq/dt = -hbar Im(A) q/t hat den Faktor
-hbar Im A/t = Re(w1 conj w0)/|w0|^2, die logarithmische Ableitung von |w|. -/
theorem bahnskalierung (ħ t : ℝ) (w0 w1 : ℂ) (hħ : ħ ≠ 0) (ht : t ≠ 0) (hw : w0 ≠ 0) :
    -ħ * (A ħ t w0 w1).im / t = (w1 * conj w0).re / normSq w0 := by
  have hn : normSq w0 ≠ 0 := (normSq_pos.mpr hw).ne'
  unfold A
  simp [div_re, div_im, mul_re, mul_im]
  field_simp
  ring

/-- **Abel-Erhaltung.** Der Jet der Ableitung von t Im(w' conj w) verschwindet unter
t w2 + w1 + t k^2 w0 = 0. -/
theorem abel_konstant (t k : ℝ) (w0 w1 w2 : ℂ) (h : t * w2 + w1 + t * k ^ 2 * w0 = 0) :
    (w1 * conj w0).im + t * (w2 * conj w0).im + t * (w1 * conj w1).im = 0 := by
  have hr := congrArg re h
  have hi := congrArg im h
  simp [sq, mul_re, mul_im] at hr hi
  simp [mul_im]
  linear_combination w0.re * hi - w0.im * hr

/-- Polarjet nullter Ordnung: w = rho (Phase abgespalten). -/
def W0 (ρ : ℝ) : ℂ := ρ

/-- Polarjet erster Ordnung: w' e^{-i phi} = rho1 + i rho phi1. -/
def W1 (ρ ρ1 φ1 : ℝ) : ℂ := ρ1 + I * ρ * φ1

/-- Polarjet zweiter Ordnung: w'' e^{-i phi} = rho2 + 2 i rho1 phi1 + i rho phi2 - rho phi1^2. -/
def W2 (ρ ρ1 ρ2 φ1 φ2 : ℝ) : ℂ := ρ2 + 2 * I * ρ1 * φ1 + I * ρ * φ2 - ρ * φ1 ^ 2

/-- **Ermakov, Realteil.** -/
theorem ermakov_re (t k ρ ρ1 ρ2 φ1 φ2 : ℝ) :
    (t * W2 ρ ρ1 ρ2 φ1 φ2 + W1 ρ ρ1 φ1 + t * k ^ 2 * W0 ρ).re
      = ρ1 + t * (ρ2 + k ^ 2 * ρ - ρ * φ1 ^ 2) := by
  simp [W0, W1, W2, sq, mul_re, mul_im]
  ring

/-- **Ermakov, Imaginärteil.** Die rechte Seite ist der Jet von d/dt(t rho^2 phi'). -/
theorem ermakov_im (t k ρ ρ1 ρ2 φ1 φ2 : ℝ) :
    ρ * (t * W2 ρ ρ1 ρ2 φ1 φ2 + W1 ρ ρ1 φ1 + t * k ^ 2 * W0 ρ).im
      = ρ ^ 2 * φ1 + 2 * t * ρ * ρ1 * φ1 + t * ρ ^ 2 * φ2 := by
  simp [W0, W1, W2, sq, mul_re, mul_im]
  ring

/-- **Ermakov-Konstante.** Aus t rho^2 phi1 = c folgt t rho phi1^2 = c^2/(t rho^3). -/
theorem ermakov_konstante (t ρ φ1 c : ℝ) (ht : t ≠ 0) (hρ : ρ ≠ 0) (hc : t * ρ ^ 2 * φ1 = c) :
    t * ρ * φ1 ^ 2 = c ^ 2 / (t * ρ ^ 3) := by
  rw [← hc]
  field_simp

/-- **Ermakov-Gleichung.** Erfüllt der Polarjet die lineare Gleichung
t W2 + W1 + t k^2 W0 = 0, so verschwindet der Jet von d/dt(t rho^2 phi'), und mit
t rho^2 phi1 = c gilt rho1 + t (rho2 + k^2 rho) = c^2/(t rho^3). -/
theorem ermakov_gleichung (t k ρ ρ1 ρ2 φ1 φ2 c : ℝ) (ht : t ≠ 0) (hρ : ρ ≠ 0)
    (hc : t * ρ ^ 2 * φ1 = c)
    (h : t * W2 ρ ρ1 ρ2 φ1 φ2 + W1 ρ ρ1 φ1 + t * k ^ 2 * W0 ρ = 0) :
    ρ ^ 2 * φ1 + 2 * t * ρ * ρ1 * φ1 + t * ρ ^ 2 * φ2 = 0
      ∧ ρ1 + t * (ρ2 + k ^ 2 * ρ) = c ^ 2 / (t * ρ ^ 3) := by
  have hre := ermakov_re t k ρ ρ1 ρ2 φ1 φ2
  have him := ermakov_im t k ρ ρ1 ρ2 φ1 φ2
  rw [h, zero_re] at hre
  rw [h, zero_im, mul_zero] at him
  refine ⟨him.symm, ?_⟩
  rw [← ermakov_konstante t ρ φ1 c ht hρ hc]
  linarith

/-- **Realteil der Breite in Polarform.** Mit W0 = rho, W1 = rho1 + i rho phi1 und
t rho^2 phi1 = c ist Re A = c/(hbar rho^2). -/
theorem re_breite_polar (ħ t ρ ρ1 φ1 c : ℝ) (hħ : ħ ≠ 0) (hρ : ρ ≠ 0)
    (hc : t * ρ ^ 2 * φ1 = c) :
    (A ħ t (W0 ρ) (W1 ρ ρ1 φ1)).re = c / (ħ * ρ ^ 2) := by
  have hW : W0 ρ ≠ 0 := by simp [W0, hρ]
  rw [re_breite ħ t _ _ hħ hW, ← hc]
  simp [W0, W1, normSq_apply, mul_im, mul_re]
  field_simp

/-- Quantenpotential des Gaußprofils (vom Paketzentrum gemessen). -/
def Qf (ħ t a δ : ℝ) : ℝ := ħ ^ 2 * a / (2 * t) - ħ ^ 2 * a ^ 2 * δ ^ 2 / (2 * t)

/-- **Quantenpotential des Gaußprofils.** Für R = e^{-a delta^2/2} ist
R' = -a delta R, R'' = (a^2 delta^2 - a) R und -(hbar^2/(2t)) R''/R = Qf. -/
theorem quantenpotential_gauss (ħ t a δ : ℝ) :
    HasDerivAt (fun x => Real.exp (-a * x ^ 2 / 2)) (-a * δ * Real.exp (-a * δ ^ 2 / 2)) δ
      ∧ HasDerivAt (fun x => -a * x * Real.exp (-a * x ^ 2 / 2))
          ((a ^ 2 * δ ^ 2 - a) * Real.exp (-a * δ ^ 2 / 2)) δ
      ∧ -(ħ ^ 2 / (2 * t)) * (a ^ 2 * δ ^ 2 - a) = Qf ħ t a δ := by
  have h1 : HasDerivAt (fun x => -a * x ^ 2 / 2) (-a * δ) δ := by
    convert ((hasDerivAt_pow 2 δ).const_mul (-a)).div_const 2 using 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · convert h1.exp using 1
    ring
  · convert ((hasDerivAt_id' δ).const_mul (-a)).fun_mul h1.exp using 1
    ring
  · unfold Qf
    ring

/-- **Quantenkraft.** Qf hat nach delta die Ableitung -hbar^2 a^2 delta/t, und mit
a = c/(hbar rho^2) ist hbar^2 a^2 delta/t = c^2 delta/(t rho^4). -/
theorem quantenkraft (ħ t a δ c ρ : ℝ) (hħ : ħ ≠ 0) (ha : a = c / (ħ * ρ ^ 2)) :
    HasDerivAt (fun x => Qf ħ t a x) (-(ħ ^ 2 * a ^ 2 * δ / t)) δ
      ∧ ħ ^ 2 * a ^ 2 * δ / t = c ^ 2 * δ / (t * ρ ^ 4) := by
  constructor
  · unfold Qf
    convert (((hasDerivAt_pow 2 δ).const_mul (ħ ^ 2 * a ^ 2)).div_const (2 * t)).const_sub
      (ħ ^ 2 * a / (2 * t)) using 1
    ring
  · rw [ha]
    field_simp

end GowdyGaussBreite

end
