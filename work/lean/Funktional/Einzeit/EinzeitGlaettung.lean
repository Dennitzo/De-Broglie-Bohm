/-
Beweis: Einzeit-Glättung: Produktformeln, Differenzfrequenz-Koeffizient bei adiabatischer Breite, Summierbarkeitsschwellen und Quadratsumme
Kapitel: 23
Baut auf: Funktional/Gowdy/GowdyGaussBreite
Aussage: Für reelle k, l, theta gelten cos(k theta) cos(l theta) = (cos((k-l) theta) + cos((k+l) theta))/2, sin(k theta) sin(l theta) = (cos((k-l) theta) - cos((k+l) theta))/2 und cos(k theta) sin(l theta) = (sin((k+l) theta) - sin((k-l) theta))/2; mit der als Definition eingesetzten adiabatischen Breite a_k = t k/hbar + 1/(8 hbar k t), a_l ebenso, und b = 1/(2 hbar) ist für hbar, t, k, l ungleich 0 der Differenzfrequenz-Koeffizient (hbar^2/(2t))(b b - a_k a_l) + (t/2) k l = -(k-l)^2/(16 t k l) - 1/(128 k l t^3), ohne den Quantenpotentialterm -a_k a_l dagegen (für hbar ungleich 0) (hbar^2/(2t)) b b + (t/2) k l = 1/(8t) + t k l/2; aus |c_n| <= C/(n+1)^3 für alle n folgt die Summierbarkeit von (n+1)^3 c_n^2 und aus |c_n| <= C/(n+1)^4 die von (n+1)^5 c_n^2, jeweils ohne Vorzeichenvoraussetzung an C; schließlich ist 6 Sum_{k<K} k^2 = (K-1) K (2K-1); nicht formalisiert sind die Herleitung der adiabatischen Breite aus der Breitengleichung, die Herkunft des Koeffizienten aus der Bohmschen Energiedichte zweier Moden und die Abklingabschätzung der Koeffizienten c_n eines konkreten Zustands.
-/

import Mathlib

/-!
Glättung in der Einzeit-Formulierung des Gowdy-Modells (Kapitel 23). Die Produktformeln
zerlegen das Produkt zweier Fourier-Moden in Differenz- und Summenfrequenz. Der
Differenzfrequenz-Koeffizient ist eine Identität in den reellen Zahlen hbar, t, k, l; die
adiabatische Breite a_k = t k/hbar + 1/(8 hbar k t) und b = 1/(2 hbar) gehen als
Definitionen ein, ihre Herleitung aus der Breitengleichung (vgl. GowdyGaussBreite) ist nicht
Gegenstand dieser Datei. Die Summierbarkeitsschwellen setzen nur die Abklingrate der
Koeffizienten c_n voraus. Die Quadratsumme ist der Diagonalbeitrag ohne Quantenpotential,
der wie K^3 wächst.
-/

noncomputable section

namespace EinzeitGlaettung

/-- **Kosinus mal Kosinus.** cos(k theta) cos(l theta) = (cos((k-l) theta) + cos((k+l) theta))/2. -/
theorem produkt_cos_cos (k l θ : ℝ) :
    Real.cos (k * θ) * Real.cos (l * θ)
      = (Real.cos ((k - l) * θ) + Real.cos ((k + l) * θ)) / 2 := by
  rw [show (k - l) * θ = k * θ - l * θ by ring, show (k + l) * θ = k * θ + l * θ by ring,
    Real.cos_sub, Real.cos_add]
  ring

/-- **Sinus mal Sinus.** sin(k theta) sin(l theta) = (cos((k-l) theta) - cos((k+l) theta))/2. -/
theorem produkt_sin_sin (k l θ : ℝ) :
    Real.sin (k * θ) * Real.sin (l * θ)
      = (Real.cos ((k - l) * θ) - Real.cos ((k + l) * θ)) / 2 := by
  rw [show (k - l) * θ = k * θ - l * θ by ring, show (k + l) * θ = k * θ + l * θ by ring,
    Real.cos_sub, Real.cos_add]
  ring

/-- **Kosinus mal Sinus.** cos(k theta) sin(l theta) = (sin((k+l) theta) - sin((k-l) theta))/2. -/
theorem produkt_cos_sin (k l θ : ℝ) :
    Real.cos (k * θ) * Real.sin (l * θ)
      = (Real.sin ((k + l) * θ) - Real.sin ((k - l) * θ)) / 2 := by
  rw [show (k + l) * θ = k * θ + l * θ by ring, show (k - l) * θ = k * θ - l * θ by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- Adiabatische Breite der Mode k: a_k = t k/hbar + 1/(8 hbar k t). -/
def breite (ħ t k : ℝ) : ℝ := t * k / ħ + 1 / (8 * ħ * k * t)

/-- Phasenkoeffizient b = 1/(2 hbar). -/
def phase (ħ : ℝ) : ℝ := 1 / (2 * ħ)

/-- **Differenzfrequenz-Koeffizient mit Quantenpotential.** Bei adiabatischer Breite kürzt
sich der Anteil t k l/2 gegen den Quantenpotentialterm; übrig bleiben
-(k-l)^2/(16 t k l) - 1/(128 k l t^3). -/
theorem differenz_koeffizient (ħ t k l : ℝ) (hħ : ħ ≠ 0) (ht : t ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    ħ ^ 2 / (2 * t) * (phase ħ * phase ħ - breite ħ t k * breite ħ t l) + t / 2 * k * l
      = -(k - l) ^ 2 / (16 * t * k * l) - 1 / (128 * k * l * t ^ 3) := by
  unfold phase breite
  field_simp
  ring

/-- **Differenzfrequenz-Koeffizient ohne Quantenpotential.** Ohne den Term -a_k a_l bleibt
1/(8t) + t k l/2; es tritt keine Kürzung ein. -/
theorem differenz_koeffizient_ohne_Q (ħ t k l : ℝ) (hħ : ħ ≠ 0) :
    ħ ^ 2 / (2 * t) * (phase ħ * phase ħ) + t / 2 * k * l = 1 / (8 * t) + t * k * l / 2 := by
  have h : ħ ^ 2 * (phase ħ * phase ħ) = 1 / 4 := by
    unfold phase
    field_simp
    ring
  calc ħ ^ 2 / (2 * t) * (phase ħ * phase ħ) + t / 2 * k * l
      = ħ ^ 2 * (phase ħ * phase ħ) / (2 * t) + t / 2 * k * l := by ring
    _ = 1 / (8 * t) + t * k * l / 2 := by
      rw [h]
      ring

/-- Hilfslemma: n -> C^2/(n+1)^3 ist summierbar. -/
theorem summierbar_kubisch (C : ℝ) : Summable (fun n : ℕ => C ^ 2 / ((n : ℝ) + 1) ^ 3) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
    (summable_nat_add_iff 1).mpr hbase
  have heq : (fun n : ℕ => C ^ 2 / ((n : ℝ) + 1) ^ 3)
      = (fun n : ℕ => C ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    funext n
    push_cast
    ring
  rw [heq]
  exact hshift.mul_left (C ^ 2)

/-- **Schwelle der Energie.** Aus |c_n| <= C/(n+1)^3 folgt die Summierbarkeit von
(n+1)^3 c_n^2. -/
theorem schwelle_energie (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C / ((n : ℝ) + 1) ^ 3) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * c n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summierbar_kubisch C)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp (hc n)
  calc ((n : ℝ) + 1) ^ 3 * c n ^ 2 ≤ ((n : ℝ) + 1) ^ 3 * (C / ((n : ℝ) + 1) ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' h1 h2) (by positivity)
    _ = C ^ 2 / ((n : ℝ) + 1) ^ 3 := by
        field_simp

/-- **Schwelle des Defekts.** Aus |c_n| <= C/(n+1)^4 folgt die Summierbarkeit von
(n+1)^5 c_n^2. -/
theorem schwelle_defekt (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C / ((n : ℝ) + 1) ^ 4) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 5 * c n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summierbar_kubisch C)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp (hc n)
  calc ((n : ℝ) + 1) ^ 5 * c n ^ 2 ≤ ((n : ℝ) + 1) ^ 5 * (C / ((n : ℝ) + 1) ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' h1 h2) (by positivity)
    _ = C ^ 2 / ((n : ℝ) + 1) ^ 3 := by
        field_simp

/-- **Quadratsumme.** 6 Sum_{k<K} k^2 = (K-1) K (2K-1): der Diagonalbeitrag ohne
Quantenpotential wächst wie K^3. -/
theorem quadratsumme (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k : ℝ)) ^ 2) * 6 = ((K : ℝ) - 1) * K * (2 * K - 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

end EinzeitGlaettung

end
