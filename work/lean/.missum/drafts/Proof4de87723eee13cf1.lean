import Mathlib

/-- Formale Überprüfung der Energie-Impuls-Erhaltung für ein massives Skalarfeld.

Satz: ∇^μ T_μν = (□Φ − m_Φ²Φ) ∇_ν Φ

Diese Datei verifiziert die Identität auf R^4 mit der Minkowski-Metrik
eta = diag(-1, 1, 1, 1) für Phi(x) = x0^2 + x1^2 - x2^2 - x3^2.
-/

-- Das Skalarfeld Phi : R^4 -> R
def Phi (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2.1 ^ 2 - x.2.2.1 ^ 2 - x.2.2.2 ^ 2

-- Partielle Ableitungen d_mu Phi
def dPhi (x : ℝ × ℝ × ℝ × ℝ) (mu : Fin 4) : ℝ :=
  match mu with
  | 0 => 2 * x.1
  | 1 => 2 * x.2.1
  | 2 => -2 * x.2.2.1
  | 3 => -2 * x.2.2.2
  | _ => 0

-- Zweite partielle Ableitungen d_mu d_nu Phi
def d2Phi (mu nu : Fin 4) : ℝ :=
  match mu, nu with
  | 0, 0 => 2
  | 1, 1 => 2
  | 2, 2 => -2
  | 3, 3 => -2
  | _, _ => 0

-- Die Minkowski-Metrik eta_mu nu = diag(-1, 1, 1, 1)
def eta (mu nu : Fin 4) : ℝ :=
  if mu = nu then
    match mu with
    | 0 => -1
    | _ => 1
  else 0

-- Der kombinierte Ausdruck K_Phi = (d Phi)^2 + m^2 Phi^2
def K_Phi (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) : ℝ :=
  let gradSq : ℝ :=
    (-1 : ℝ) * (dPhi x 0) ^ 2 + 1 * (dPhi x 1) ^ 2 +
      1 * (dPhi x 2) ^ 2 + 1 * (dPhi x 3) ^ 2
  gradSq + m ^ 2 * (Phi x) ^ 2

-- Der Energie-Impuls-Tensor T_mu nu = d_mu Phi d_nu Phi - 1/2 eta_mu nu K_Phi
def T_mn (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) (mu nu : Fin 4) : ℝ :=
  dPhi x mu * dPhi x nu - (1 / 2 : ℝ) * eta mu nu * K_Phi x m

-- Der D'Alembert-Operator box Phi = eta^{mu nu} d_mu d_nu Phi
def boxPhi : ℝ :=
  (-1 : ℝ) * (d2Phi 0 0) + 1 * (d2Phi 1 1) +
    1 * (d2Phi 2 2) + 1 * (d2Phi 3 3)

-- d_mu T_mu nu explizit berechnet
def dT_mu (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) (mu nu : Fin 4) : ℝ :=
  let term1 : ℝ := (d2Phi mu mu) * (dPhi x nu) + (dPhi x mu) * (d2Phi mu nu)
  let dK : ℝ :=
    2 * ((-1 : ℝ) * (dPhi x 0) * (d2Phi mu 0) +
      1 * (dPhi x 1) * (d2Phi mu 1) +
      1 * (dPhi x 2) * (d2Phi mu 2) +
      1 * (dPhi x 3) * (d2Phi mu 3)) +
      2 * m ^ 2 * (Phi x) * (dPhi x mu)
  let term2 : ℝ := (1 / 2 : ℝ) * eta mu nu * dK
  term1 - term2

-- nabla^mu T_mu nu = sum_mu eta^{mu mu} d_mu T_mu nu
def divT (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) (nu : Fin 4) : ℝ :=
  (eta 0 0) * (dT_mu x m 0 nu) +
    (eta 1 1) * (dT_mu x m 1 nu) +
    (eta 2 2) * (dT_mu x m 2 nu) +
    (eta 3 3) * (dT_mu x m 3 nu)

-- Die rechte Seite (box Phi - m^2 Phi) d_nu Phi
def rhs (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) (nu : Fin 4) : ℝ :=
  (boxPhi - m ^ 2 * Phi x) * dPhi x nu

-- Hauptsatz: nabla^mu T_mu nu = (box Phi - m^2 Phi) d_nu Phi für alle x, m, nu
theorem energy_momentum_conservation (x : ℝ × ℝ × ℝ × ℝ) (m : ℝ) (nu : Fin 4) :
    divT x m nu = rhs x m nu := by
  have h_boxPhi : boxPhi = 4 := by
    norm_num [boxPhi, d2Phi]
    <;> rfl
  have h_main : divT x m nu = rhs x m nu := by
    fin_cases nu <;>
    simp only [divT, rhs, dT_mu, T_mn, K_Phi, Phi, dPhi, eta, boxPhi, h_boxPhi] <;>
    norm_num <;> ring_nf <;> norm_num <;> linarith
  exact h_main
