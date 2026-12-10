/-
Beweis: Gowdy-Glaettung, Summenfrequenz-Kuerzung adiabatischer Breiten und Summierbarkeit geglaetteter UV-Groessen
Kapitel: 19
Baut auf: Funktional/Gowdy/GowdyGaussBreite
Aussage: Sei hbar*a = t*k und hbar*b = t*l mit t ungleich 0. Dann faellt der Differenzfrequenz-Anteil zweier Mode-Produkte weg: das Kosinus-Kosinus-Produkt wird -t*k*l*x*y*cos((k+l)*theta), das Sinus-Sinus-Produkt +t*k*l*x*y*cos((k+l)*theta), das gemischte Produkt -t*k*l*x*y*sin((k+l)*theta). Fuer allgemeine Breiten a,b ist dasselbe Kosinus-Kosinus-Produkt gleich (x*y/2)*((t*k*l - hbar^2*a*b/t)*cos((k-l)*theta) - (t*k*l + hbar^2*a*b/t)*cos((k+l)*theta)); der Differenzfrequenz-Koeffizient ist also t*k*l - hbar^2*a*b/t. Ausserdem: aus |c_n| <= C/(n+1)^3 mit C >= 0 folgt, dass (n+1)^3 * c_n^2 summabel ist, und aus |c_n| <= C/(n+1)^4 folgt, dass (n+1)^5 * c_n^2 summabel ist.
-/

import Mathlib

noncomputable section

namespace GowdyGlaettung

/-- Der Quotient hbar^2*a*b/t unter den adiabatischen Breiten. -/
theorem key_adiabat (ħ t k l a b : ℝ) (ht : t ≠ 0) (ha : ħ * a = t * k) (hb : ħ * b = t * l) :
    ħ ^ 2 * a * b / t = t * k * l := by
  have h1 : ħ ^ 2 * a * b = (ħ * a) * (ħ * b) := by ring
  rw [h1, ha, hb]
  field_simp

/-- Kosinus-Kosinus-Produkt: nur Summenfrequenz. -/
theorem summenfrequenz_cos (ħ t k l x y θ a b : ℝ) (ht : t ≠ 0)
    (ha : ħ * a = t * k) (hb : ħ * b = t * l) :
    t * (k * x * Real.sin (k * θ)) * (l * y * Real.sin (l * θ))
      - ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.cos (l * θ))
      = -t * k * l * x * y * Real.cos ((k + l) * θ) := by
  have hk := key_adiabat ħ t k l a b ht ha hb
  have hcos : Real.cos ((k + l) * θ)
      = Real.cos (k * θ) * Real.cos (l * θ) - Real.sin (k * θ) * Real.sin (l * θ) := by
    rw [show (k + l) * θ = k * θ + l * θ by ring]
    exact Real.cos_add (k * θ) (l * θ)
  have h2 : ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.cos (l * θ))
      = t * k * l * x * y * Real.cos (k * θ) * Real.cos (l * θ) := by
    calc ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.cos (l * θ))
        = (ħ ^ 2 * a * b / t) * (x * y * Real.cos (k * θ) * Real.cos (l * θ)) := by field_simp
      _ = (t * k * l) * (x * y * Real.cos (k * θ) * Real.cos (l * θ)) := by rw [hk]
      _ = t * k * l * x * y * Real.cos (k * θ) * Real.cos (l * θ) := by ring
  rw [hcos, h2]
  ring

/-- Sinus-Sinus-Produkt: nur Summenfrequenz, anderes Vorzeichen. -/
theorem summenfrequenz_sin (ħ t k l x y θ a b : ℝ) (ht : t ≠ 0)
    (ha : ħ * a = t * k) (hb : ħ * b = t * l) :
    t * (k * x * Real.cos (k * θ)) * (l * y * Real.cos (l * θ))
      - ħ ^ 2 / t * (a * x * Real.sin (k * θ)) * (b * y * Real.sin (l * θ))
      = t * k * l * x * y * Real.cos ((k + l) * θ) := by
  have hk := key_adiabat ħ t k l a b ht ha hb
  have hcos : Real.cos ((k + l) * θ)
      = Real.cos (k * θ) * Real.cos (l * θ) - Real.sin (k * θ) * Real.sin (l * θ) := by
    rw [show (k + l) * θ = k * θ + l * θ by ring]
    exact Real.cos_add (k * θ) (l * θ)
  have h2 : ħ ^ 2 / t * (a * x * Real.sin (k * θ)) * (b * y * Real.sin (l * θ))
      = t * k * l * x * y * Real.sin (k * θ) * Real.sin (l * θ) := by
    calc ħ ^ 2 / t * (a * x * Real.sin (k * θ)) * (b * y * Real.sin (l * θ))
        = (ħ ^ 2 * a * b / t) * (x * y * Real.sin (k * θ) * Real.sin (l * θ)) := by field_simp
      _ = (t * k * l) * (x * y * Real.sin (k * θ) * Real.sin (l * θ)) := by rw [hk]
      _ = t * k * l * x * y * Real.sin (k * θ) * Real.sin (l * θ) := by ring
  rw [hcos, h2]
  ring

/-- Gemischtes Produkt (eine Kosinus-, eine Sinusmode): nur Summenfrequenz. -/
theorem summenfrequenz_gemischt (ħ t k l x y θ a b : ℝ) (ht : t ≠ 0)
    (ha : ħ * a = t * k) (hb : ħ * b = t * l) :
    -t * (k * x * Real.sin (k * θ)) * (l * y * Real.cos (l * θ))
      - ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.sin (l * θ))
      = -t * k * l * x * y * Real.sin ((k + l) * θ) := by
  have hk := key_adiabat ħ t k l a b ht ha hb
  have hsin : Real.sin ((k + l) * θ)
      = Real.sin (k * θ) * Real.cos (l * θ) + Real.cos (k * θ) * Real.sin (l * θ) := by
    rw [show (k + l) * θ = k * θ + l * θ by ring]
    exact Real.sin_add (k * θ) (l * θ)
  have h2 : ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.sin (l * θ))
      = t * k * l * x * y * Real.cos (k * θ) * Real.sin (l * θ) := by
    calc ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.sin (l * θ))
        = (ħ ^ 2 * a * b / t) * (x * y * Real.cos (k * θ) * Real.sin (l * θ)) := by field_simp
      _ = (t * k * l) * (x * y * Real.cos (k * θ) * Real.sin (l * θ)) := by rw [hk]
      _ = t * k * l * x * y * Real.cos (k * θ) * Real.sin (l * θ) := by ring
  rw [hsin, h2]
  ring

/-- Allgemeine Breiten: Produkt-Zerlegung mit Differenz- und Summenfrequenz. -/
theorem differenzfrequenz_rest (ħ t k l x y θ a b : ℝ) (ht : t ≠ 0) :
    t * (k * x * Real.sin (k * θ)) * (l * y * Real.sin (l * θ))
      - ħ ^ 2 / t * (a * x * Real.cos (k * θ)) * (b * y * Real.cos (l * θ))
      = (x * y / 2) * ((t * k * l - ħ ^ 2 * a * b / t) * Real.cos ((k - l) * θ)
        - (t * k * l + ħ ^ 2 * a * b / t) * Real.cos ((k + l) * θ)) := by
  have hsub : Real.cos ((k - l) * θ)
      = Real.cos (k * θ) * Real.cos (l * θ) + Real.sin (k * θ) * Real.sin (l * θ) := by
    rw [show (k - l) * θ = k * θ - l * θ by ring]
    exact Real.cos_sub (k * θ) (l * θ)
  have hadd : Real.cos ((k + l) * θ)
      = Real.cos (k * θ) * Real.cos (l * θ) - Real.sin (k * θ) * Real.sin (l * θ) := by
    rw [show (k + l) * θ = k * θ + l * θ by ring]
    exact Real.cos_add (k * θ) (l * θ)
  rw [hsub, hadd]
  field_simp
  ring

/-- Vergleichsreihe C^2/(n+1)^3 ist summabel. -/
theorem vergleichsreihe (C : ℝ) : Summable (fun n : ℕ => C ^ 2 / ((n : ℝ) + 1) ^ 3) := by
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  have h2 : (fun n : ℕ => C ^ 2 / ((n : ℝ) + 1) ^ 3)
      = (fun n : ℕ => (C ^ 2 : ℝ) • (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    funext n
    rw [smul_eq_mul]
    push_cast
    field_simp
  rw [h2]
  exact h1.const_smul (C ^ 2)

/-- Summierbarkeit der gewichteten Quadrate fuer die Energie, Dämpfung n^-3. -/
theorem glaettung_energie_summierbar (c : ℕ → ℝ) (C : ℝ)
    (h : ∀ n : ℕ, |c n| ≤ C / ((n : ℝ) + 1) ^ 3) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * c n ^ 2) := by
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * c n ^ 2 ≤ C ^ 2 / ((n : ℝ) + 1) ^ 3 := by
    intro n
    have h1 : |c n| ≤ C / ((n : ℝ) + 1) ^ 3 := h n
    calc ((n : ℝ) + 1) ^ 3 * c n ^ 2
        = ((n : ℝ) + 1) ^ 3 * |c n| ^ 2 := by rw [sq_abs]
      _ ≤ ((n : ℝ) + 1) ^ 3 * (C / ((n : ℝ) + 1) ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
      _ = C ^ 2 / ((n : ℝ) + 1) ^ 3 := by field_simp
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ 3 * c n ^ 2 := by
    intro n
    positivity
  exact Summable.of_nonneg_of_le hnn hle (vergleichsreihe C)

/-- Summierbarkeit der gewichteten Quadrate fuer den Defekt, Dämpfung n^-4. -/
theorem glaettung_defekt_summierbar (c : ℕ → ℝ) (C : ℝ)
    (h : ∀ n : ℕ, |c n| ≤ C / ((n : ℝ) + 1) ^ 4) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 5 * c n ^ 2) := by
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ 5 * c n ^ 2 ≤ C ^ 2 / ((n : ℝ) + 1) ^ 3 := by
    intro n
    have h1 : |c n| ≤ C / ((n : ℝ) + 1) ^ 4 := h n
    calc ((n : ℝ) + 1) ^ 5 * c n ^ 2
        = ((n : ℝ) + 1) ^ 5 * |c n| ^ 2 := by rw [sq_abs]
      _ ≤ ((n : ℝ) + 1) ^ 5 * (C / ((n : ℝ) + 1) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
      _ = C ^ 2 / ((n : ℝ) + 1) ^ 3 := by field_simp
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ 5 * c n ^ 2 := by
    intro n
    positivity
  exact Summable.of_nonneg_of_le hnn hle (vergleichsreihe C)

end GowdyGlaettung

end
