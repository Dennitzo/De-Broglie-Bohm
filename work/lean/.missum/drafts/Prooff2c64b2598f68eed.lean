/-- Formale Überprüfung der Energie-Impuls-Erhaltung für ein massives Skalarfeld.

Satz: ∇^μ T_μν = (□Φ − m_Φ²Φ) ∇_ν Φ

Diese Datei verifiziert die Identität auf ℝ⁴ mit der Minkowski-Metrik
η = diag(-1, 1, 1, 1) für Φ(x) = x₀² + x₁² − x₂² − x₃².
Kovariante Ableitungen fallen auf partielle Ableitungen zusammen.
-/

-- Das Skalarfeld Φ : ℝ⁴ → ℝ
def Phi (x : ℝ⁴) : ℝ := x.1 ^ 2 + x.2 ^ 2 - x.3 ^ 2 - x.4 ^ 2

-- Partielle Ableitungen ∂_μΦ
def dPhi (x : ℝ⁴) (μ : Fin 4) : ℝ :=
  match μ with
  | 0 => 2 * x.1
  | 1 => 2 * x.2
  | 2 => -2 * x.3
  | 3 => -2 * x.4
  | _ => 0

-- Zweite partielle Ableitungen ∂_μ∂_νΦ
def d2Phi (μ ν : Fin 4) : ℝ :=
  match μ, ν with
  | 0, 0 => 2
  | 1, 1 => 2
  | 2, 2 => -2
  | 3, 3 => -2
  | _, _ => 0

-- Die Minkowski-Metrik η_μν = diag(-1, 1, 1, 1)
def eta (μ ν : Fin 4) : ℝ :=
  if μ = ν then
    match μ with
    | 0 => -1
    | _ => 1
  else 0

-- Der kombinierte Ausdruck 𝒦_Φ = (∂Φ)² + m²Φ²
def K_Phi (x : ℝ⁴) (m : ℝ) : ℝ :=
  let gradSq : ℝ :=
    (-1 : ℝ) * (dPhi x 0) ^ 2 + 1 * (dPhi x 1) ^ 2 +
      1 * (dPhi x 2) ^ 2 + 1 * (dPhi x 3) ^ 2
  gradSq + m ^ 2 * (Phi x) ^ 2

-- Der Energie-Impuls-Tensor T_μν = ∂_μΦ ∂_νΦ − ½ η_μν 𝒦_Φ
def T_mn (x : ℝ⁴) (m : ℝ) (μ ν : Fin 4) : ℝ :=
  dPhi x μ * dPhi x ν - (1 / 2 : ℝ) * eta μ ν * K_Phi x m

-- Der D'Alembert-Operator □Φ = η^{μν} ∂_μ∂_νΦ
def boxPhi : ℝ :=
  (-1 : ℝ) * (d2Phi 0 0) + 1 * (d2Phi 1 1) +
    1 * (d2Phi 2 2) + 1 * (d2Phi 3 3)

-- Die Kovariantendivergenz ∇^μ T_μν = η^{μμ} ∂_μ T_μν
-- Wir berechnen ∂_μ T_μν explizit für jedes μ und ν
def dT_mu (x : ℝ⁴) (m : ℝ) (μ ν : Fin 4) : ℝ :=
  -- ∂_μ(∂_μΦ ∂_νΦ) = (∂_μ∂_μΦ)(∂_νΦ) + (∂_μΦ)(∂_μ∂_νΦ)
  let term1 : ℝ := (d2Phi μ μ) * (dPhi x ν) + (dPhi x μ) * (d2Phi μ ν)
  -- ∂_μ(½ η_μν 𝒦) = ½ η_μν ∂_μ𝒦
  -- ∂_μ𝒦 = 2 η^{αβ} (∂_αΦ)(∂_μ∂_βΦ) + 2 m² Φ (∂_μΦ)
  let dK : ℝ :=
    2 * ((-1 : ℝ) * (dPhi x 0) * (d2Phi μ 0) +
      1 * (dPhi x 1) * (d2Phi μ 1) +
      1 * (dPhi x 2) * (d2Phi μ 2) +
      1 * (dPhi x 3) * (d2Phi μ 3)) +
      2 * m ^ 2 * (Phi x) * (dPhi x μ)
  let term2 : ℝ := (1 / 2 : ℝ) * eta μ ν * dK
  term1 - term2

-- ∇^μ T_μν = Σ_μ η^{μμ} ∂_μ T_μν
def divT (x : ℝ⁴) (m : ℝ) (ν : Fin 4) : ℝ :=
  let sum : ℝ :=
    (eta 0 0) * (dT_mu x m 0 ν) +
    (eta 1 1) * (dT_mu x m 1 ν) +
    (eta 2 2) * (dT_mu x m 2 ν) +
    (eta 3 3) * (dT_mu x m 3 ν)
  sum

-- Die rechte Seite (□Φ − m²Φ) ∂_νΦ
def rhs (x : ℝ⁴) (m : ℝ) (ν : Fin 4) : ℝ :=
  (boxPhi - m ^ 2 * Phi x) * dPhi x ν

-- Hauptsatz: ∇^μ T_μν = (□Φ − m²Φ) ∇_ν Φ für alle x, m, ν
theorem energy_momentum_conservation (x : ℝ⁴) (m : ℝ) (ν : Fin 4) :
    divT x m ν = rhs x m ν := by
  have h_boxPhi : boxPhi = 4 := by
    norm_num [boxPhi, d2Phi]
    <;>
    rfl
  have h_main : divT x m ν = rhs x m ν := by
    -- Fallunterscheidung über ν
    fin_cases ν <;>
    simp only [divT, rhs, dT_mu, T_mn, K_Phi, Phi, dPhi, eta, boxPhi, h_boxPhi]
    <;>
    norm_num
    <;>
    ring_nf
    <;>
    norm_num
    <;>
    linarith
  exact h_main
