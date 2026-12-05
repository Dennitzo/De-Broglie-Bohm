import Lean
import Mathlib
/-
Beweis: Kanonische Kette, Materienormierung und Lapse-Krümmungsidentität des konformen Ansatzes
Kapitel: 19
Baut auf: Funktional/Konform/KonformeImpulsconstraint; GeometrieFeld/ADM/ADMConstraintLegendre
Aussage: Für h_ij = e^{2 alpha} delta_ij ist alpha-Punkt = e^{-2 alpha} delta^ij h-Punkt_ij / 6; aus L_kin = -6c e^{3 alpha} alpha-Punkt^2/N mit c, N ungleich 0 folgen P = -12c e^{3 alpha} alpha-Punkt/N und die kinetische Hamilton-Dichte -N P^2 e^{-3 alpha}/(24c), bei c = 1/(12 beta) also -(beta/2) N e^{-3 alpha} P^2 und P = -e^{3 alpha} alpha-Punkt/(beta N); für pi^ij = (P/6) e^{-2 alpha} delta^ij ist die Spur h_ij pi^ij = P/2 und pi^ij delta h_ij = P delta alpha; mit Phi = phi/sqrt beta und Pi_Phi = sqrt beta p (beta > 0) gilt Pi_Phi d Phi = p d phi = p_phi d phi / beta für p_phi = beta p, der Gradientanteil ist e^alpha |d phi|^2/(2 beta) mit Abweichung (1-beta) e^alpha |d phi|^2/(2 beta) gegenüber dem Faktor 1/2, das Potential m^2 e^{3 alpha} phi^2/(2 beta), das Modenmittel von e^{alpha_0}(q cos)^2/(2 beta) ist e^{alpha_0} q^2/(4 beta), der Kontrollpunkt ist bei beta = 1 eine Nullstelle und liefert bei beta = 2 den Wert -1/24; und mit R = -e^{-2 alpha}(4 Laplace alpha + 2|d alpha|^2) gilt N(-sqrt h R/(2 kappa)) = -N e^alpha |d alpha|^2/kappa - (2/kappa) e^alpha dN.d alpha + d_i(4 N e^alpha d^i alpha/(2 kappa)), wobei der gemischte Term für räumlich konstante Lapse wegfällt und -e^alpha/kappa bei kappa = 6 beta gleich -e^alpha/(6 beta) ist.
-/



noncomputable section

open Real

namespace KonformKanonik

/-! Kette fuer alpha-Punkt -/

/-- Aus `h_ii = e^{2 alpha}` folgt `d/dt h_ii = 2 alpha' e^{2 alpha}`, und die Spur
`e^{-2 alpha} delta^ij h-Punkt_ij / 6` (drei gleiche Diagonalglieder) ist alpha-Punkt. -/
theorem alpha_punkt (α : ℝ → ℝ) (α' t : ℝ) (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s => exp (2 * α s)) (2 * α' * exp (2 * α t)) t ∧
      exp (-2 * α t) * (3 * (2 * α' * exp (2 * α t))) / 6 = α' := by
  constructor
  · have h := (hα.const_mul 2).exp
    convert h using 1
    ring
  · have h : exp (-2 * α t) * exp (2 * α t) = 1 := by rw [← exp_add]; simp
    linear_combination α' * h

/-! Legendre-Kette des Geometriesektors -/

theorem impuls_aus_lagrange (c E3 N v : ℝ) :
    HasDerivAt (fun w => -6 * c * E3 * w ^ 2 / N) (-12 * c * E3 * v / N) v := by
  have h := ((hasDerivAt_pow 2 v).const_mul (-6 * c * E3)).div_const N
  convert h using 1
  push_cast
  ring

theorem legendre_kinetik (c E3 N v : ℝ) (hc : c ≠ 0) (hE : E3 ≠ 0) (hN : N ≠ 0) :
    (-12 * c * E3 * v / N) * v - (-6 * c * E3 * v ^ 2 / N)
      = -N * (-12 * c * E3 * v / N) ^ 2 / (24 * c * E3) := by
  field_simp
  ring

/-- Modellnormierung `c = 1/(12 beta)`: kinetische Dichte `-(beta/2) N e^{-3 alpha} P^2` und
homogener Impuls `P = -e^{3 alpha} alpha-Punkt/(beta N) = p_alpha`. -/
theorem modellnormierung (β E3 N P v : ℝ) (hβ : β ≠ 0) (hE : E3 ≠ 0) :
    -N * P ^ 2 / (24 * (1 / (12 * β)) * E3) = -(β / 2) * N * E3⁻¹ * P ^ 2 ∧
      -12 * (1 / (12 * β)) * E3 * v / N = -(E3 * v) / (β * N) := by
  constructor
  · field_simp
    ring
  · field_simp

/-- Spuridentitaet `h_ij pi^ij = P/2`, also `P = 2 tr pi`, und die Einsform
`pi^ij delta h_ij = P delta alpha` fuer `delta h_ij = 2 delta alpha h_ij`. -/
theorem spur_und_einsform (E P δα : ℝ) (hE : E ≠ 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, (if i = j then E else 0) *
        (P / 6 * E⁻¹ * (if i = j then 1 else 0))) = P / 2 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, (P / 6 * E⁻¹ * (if i = j then 1 else 0)) *
        (2 * δα * (if i = j then E else 0))) = P * δα := by
  constructor
  · simp [Fin.sum_univ_three]
    field_simp
    ring
  · simp [Fin.sum_univ_three]
    field_simp
    ring

/-! Materienormierung -/

theorem materie_impulsterm (β p dφ : ℝ) (hβ : 0 < β) :
    (sqrt β * p) * (dφ / sqrt β) = p * dφ ∧ (sqrt β * p) * (dφ / sqrt β) = (β * p) * dφ / β := by
  have hs : sqrt β ≠ 0 := (sqrt_pos.mpr hβ).ne'
  constructor
  · field_simp
  · field_simp

/-- Gradientanteil `sqrt h h^ij d_i Phi d_j Phi / 2 = e^alpha |d phi|^2/(2 beta)` mit
`sqrt h = e^{3 alpha}`, `h^ij = e^{-2 alpha} delta^ij`. -/
theorem materie_gradient (β E1 E3 Em2 : ℝ) (hβ : 0 < β) (hE : E3 * Em2 = E1)
    (dφ : Fin 3 → ℝ) :
    E3 / 2 * (Em2 * ∑ i, (dφ i / sqrt β) ^ 2) = E1 / (2 * β) * ∑ i, dφ i ^ 2 ∧
      E1 / (2 * β) * ∑ i, dφ i ^ 2 - E1 / 2 * ∑ i, dφ i ^ 2
        = (1 - β) * E1 * ∑ i, dφ i ^ 2 / (2 * β) := by
  have hs : sqrt β ^ 2 = β := sq_sqrt hβ.le
  have hs0 : sqrt β ≠ 0 := (sqrt_pos.mpr hβ).ne'
  constructor
  · simp only [div_pow, Fin.sum_univ_three]
    rw [hs, ← hE]
    field_simp
  · field_simp
    ring

theorem materie_potential (β m E3 φ : ℝ) (hβ : 0 < β) :
    E3 * (m ^ 2 / 2 * (φ / sqrt β) ^ 2) = m ^ 2 / (2 * β) * E3 * φ ^ 2 := by
  have hs : sqrt β ^ 2 = β := sq_sqrt hβ.le
  rw [div_pow, hs]
  field_simp

/-- Modenmittel des Gradientanteils fuer `phi = q sin theta`, `alpha = alpha_0`. -/
theorem moden_gradient (β α0 q : ℝ) (hβ : β ≠ 0) :
    (∫ θ in (0:ℝ)..2 * π, exp α0 * (q * cos θ) ^ 2 / (2 * β)) / (2 * π)
      = exp α0 * q ^ 2 / (4 * β) := by
  have h : (fun θ => exp α0 * (q * cos θ) ^ 2 / (2 * β))
      = fun θ => (exp α0 * q ^ 2 / (2 * β)) * cos θ ^ 2 := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  field_simp
  ring

theorem moden_gradient_beta_zwei (α0 q : ℝ) :
    exp α0 * q ^ 2 / (4 * 2) = exp α0 * q ^ 2 / 8 := by
  ring

/-- Kontrollpunkt (alpha_1 = 0, also I_0 = 1, I_2 = 0, Mittel von cos^2 gleich 1/2):
`P_0^2 = 5/9`, `P_1 = 1/2`, `p_0 = 1`, `q = 1/3`, uebrige Moden null. Kinetischer Block
`(beta/2)(-(P_0^2 + 2 P_1^2) + p_0^2)`, Materiegradient `q^2/(4 beta)`. -/
def kontrollwert (β : ℝ) : ℝ :=
  β / 2 * (-(5 / 9 + 2 * (1 / 2) ^ 2) + 1 ^ 2) + (1 / 3) ^ 2 / (4 * β)

theorem kontrollwert_eins : kontrollwert 1 = 0 := by
  unfold kontrollwert
  norm_num

theorem kontrollwert_zwei : kontrollwert 2 = -1 / 24 := by
  unfold kontrollwert
  norm_num

/-! Krümmungsterm und Lapse -/

/-- Punktweise Identitaet mit Jets: `a` Gradient, `H` Hesse-Matrix von alpha, `dN`
Gradient der Lapse, `E1 = e^alpha`, `E3 = e^{3 alpha}`, `Em2 = e^{-2 alpha}`. Die
Divergenz `d_i(4 N e^alpha a_i/(2 kappa))` ist nach der Produktregel ausgeschrieben. -/
theorem lapse_kruemmung (κ N E1 E3 Em2 : ℝ) (hκ : κ ≠ 0) (hE : E3 * Em2 = E1)
    (a dN : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    N * (-(E3 / (2 * κ)) * (-Em2 * (4 * ∑ i, H i i + 2 * ∑ i, a i ^ 2)))
      = -(N * E1 / κ) * ∑ i, a i ^ 2 - 2 / κ * E1 * ∑ i, dN i * a i
        + ∑ i, 4 / (2 * κ) * (dN i * E1 * a i + N * E1 * a i * a i + N * E1 * H i i) := by
  simp only [Fin.sum_univ_three]
  rw [← hE]
  field_simp
  ring

/-- Der Divergenzjet ist die tatsaechliche Ableitung entlang einer Koordinatenlinie. -/
theorem divergenz_ableitung (κ : ℝ) (N α α' : ℝ → ℝ) (N' a a' x : ℝ)
    (hN : HasDerivAt N N' x) (hα : HasDerivAt α a x) (hα' : HasDerivAt α' a' x)
    (ha : α' x = a) :
    HasDerivAt (fun y => 4 / (2 * κ) * (N y * exp (α y) * α' y))
      (4 / (2 * κ) * (N' * exp (α x) * a + N x * exp (α x) * a * a + N x * exp (α x) * a')) x := by
  have h := ((hN.mul hα.exp).mul hα').const_mul (4 / (2 * κ))
  convert h using 1
  rw [ha]
  ring

/-- Fuer raeumlich konstante Lapse faellt der gemischte Beitrag exakt weg, und bei
`kappa = 6 beta` ist die verbleibende Dichte `-e^alpha |d alpha|^2/(6 beta)`. -/
theorem lapse_konstant (κ β N E1 : ℝ) (a : Fin 3 → ℝ) (hκ : κ = 6 * β) :
    -(N * E1 / κ) * ∑ i, a i ^ 2 - 2 / κ * E1 * ∑ i, (0 : ℝ) * a i
      = -(N * E1 / (6 * β)) * ∑ i, a i ^ 2 := by
  subst hκ
  simp

end KonformKanonik


run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.foldStage2 (fun names name ci =>
    match ci with
    | .thmInfo _ => names.push name
    | _ => names) (#[] : Array Lean.Name)
  let mut proofs : Array Lean.Json := #[]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let some info := env.find? name | continue
    let statement ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr info.type).pretty
    proofs := proofs.push (Lean.Json.mkObj [("declaration", Lean.toJson name.toString), ("statement", Lean.toJson statement), ("axioms", Lean.toJson (axioms.map Lean.Name.toString))])
  Lean.logInfo ("MISSUM_AXIOM_AUDIT:" ++ (Lean.Json.mkObj [("proofs", Lean.toJson proofs)]).compress)
