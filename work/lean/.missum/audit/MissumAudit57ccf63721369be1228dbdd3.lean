import Lean
import Mathlib
/-
Beweis: Der nichtquadratische Hamiltonian der Geometrieuhr tau = a-bar: implizite Ableitung, Vorzeichen, Zeitabhängigkeit und Wurzelauflösung
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/ZweiModenDynamik
Aussage: Ist C(-h(y), y) = 0 für alle y, C bei (-h(y0), y0) differenzierbar mit Ableitung L und h bei y0 differenzierbar, so gilt L(0,1) = L(1,0) h'(y0), bei nichtverschwindendem Uhrgradienten also h' = (Ableitung von C nach y)/(Ableitung von C nach dem Uhrimpuls), und mit Multiplikator u ungleich 0 ist (u a)/(u b) = a/b; am freien Kontrollpunkt ist P_0 = sqrt(7/18) = sqrt 14/6, dA/dtau = (-14/9)/(-P_0) = 2 sqrt 14/3 mit 2,4944382578 < 2 sqrt 14/3 < 2,4944382579, und h_phys = -P_0 < 0 für lambda >= 0; für C(tau) = e^(-3 tau) T + e^tau D + e^(3 tau) U ist die Ableitung -3 e^(-3 tau) T + e^tau D + 3 e^(3 tau) U, auf C = 0 also 4 e^tau D + 6 e^(3 tau) U; das Periodenmittel von (cos/3)^2/2 ist 1/36, 4D + 6U = 1/9 + m^2/6 + lambda/864 mit dem Wert 241/864 bei m = lambda = 1, und die Zeitableitung (4D+6U)/(-P_0) ist -sqrt 14/21 im freien Fall (Betrag zwischen 0,1781741612 und 0,1781741613) und liegt bei m = lambda = 1 zwischen -0,4182213 und -0,4182212; im freien Fall ist e^(-3 tau)(-pi^2/2 + 1/6) + e^tau/36 = 0 genau dann, wenn pi^2 = 1/3 + e^(4 tau)/18, und h(tau) = -sqrt(1/3 + e^(4 tau)/18) hat bei tau = 0 die Ableitung -(1/9)/sqrt(7/18); ist C(pi) = C_* - (pi^2 - pi_*^2) E/2 mit E > 0, so ist die Ableitung nach pi gleich -pi E, und eine positive Nullstelle ist pi = sqrt(pi_*^2 + 2C_*/E) mit Uhrgradient -pi E = -sqrt(E(pi_*^2 E + 2C_*)).
-/



namespace GeometrieuhrSymbol

open Real

/-! Implizite Ableitung: Geschwindigkeit als Verhältnis der Constraint-Ableitungen -/

/-- Implizites Differenzieren von C(-h(y), y) = 0 nach y. -/
theorem implizit (c : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (h : ℝ → ℝ) (h' y0 : ℝ)
    (hc : HasFDerivAt c L (-h y0, y0)) (hh : HasDerivAt h h' y0)
    (hnull : ∀ y, c (-h y, y) = 0) : L (0, 1) = L (1, 0) * h' := by
  have hg : HasDerivAt (fun y => c (-h y, y)) (L (-h', 1)) y0 :=
    hc.comp_hasDerivAt y0 (hh.neg.prodMk (hasDerivAt_id y0))
  have h0 : HasDerivAt (fun y => c (-h y, y)) 0 y0 := by
    have e : (fun y => c (-h y, y)) = fun _ => (0:ℝ) := funext hnull
    rw [e]
    exact hasDerivAt_const _ _
  have e := hg.unique h0
  have lin : L (-h', 1) = -h' * L (1, 0) + L (0, 1) := by
    have v : ((-h', 1) : ℝ × ℝ) = (-h') • ((1:ℝ), (0:ℝ)) + ((0:ℝ), (1:ℝ)) := by
      ext <;> simp
    rw [v, map_add, map_smul, smul_eq_mul]
  linarith

/-- Bei nichtverschwindendem Uhrgradienten ist die Geschwindigkeit das Verhältnis
der Constraint-Ableitungen. -/
theorem geschwindigkeit (c : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (h : ℝ → ℝ) (h' y0 : ℝ)
    (hc : HasFDerivAt c L (-h y0, y0)) (hh : HasDerivAt h h' y0)
    (hnull : ∀ y, c (-h y, y) = 0) (hL : L (1, 0) ≠ 0) : h' = L (0, 1) / L (1, 0) := by
  rw [implizit c L h h' y0 hc hh hnull]
  field_simp

/-- Der Multiplikator kürzt sich aus dx/dtau = (u dC/dp)/(u dC/dpi). -/
theorem multiplikator (u a b : ℝ) (hu : u ≠ 0) : (u * a) / (u * b) = a / b :=
  mul_div_mul_left a b hu

/-! Kontrollwerte -/

theorem sqrt14_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)

theorem P0_frei : Real.sqrt (7 / 18) = Real.sqrt 14 / 6 := by
  have hpos : 0 ≤ Real.sqrt 14 / 6 := by positivity
  rw [show (7:ℝ) / 18 = (Real.sqrt 14 / 6) ^ 2 by rw [div_pow, sqrt14_sq]; norm_num]
  exact Real.sqrt_sq hpos

theorem lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul hc hc hb (le_trans hb hc)]

/-- Relationale Anfangsgeschwindigkeit der Geometrieamplitude. -/
theorem geschwindigkeit_A :
    (-(14 / 9)) / (-(Real.sqrt (7 / 18))) = 2 * Real.sqrt 14 / 3 ∧
    2.4944382578 < 2 * Real.sqrt 14 / 3 ∧ 2 * Real.sqrt 14 / 3 < 2.4944382579 := by
  have hs := sqrt14_sq
  have hpos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [P0_frei]
    field_simp
    linear_combination (-6) * hs
  · exact lt_of_sq_lt (by positivity) (by rw [div_pow, mul_pow, hs]; norm_num)
  · exact lt_of_sq_lt (by norm_num) (by rw [div_pow, mul_pow, hs]; norm_num)

/-- Der Hamiltonwert am Kontrollpunkt ist -P_0 < 0. -/
theorem hamiltonwert_negativ (m lam : ℝ) (hl : 0 ≤ lam) :
    -Real.sqrt (7 / 18 + m ^ 2 / 18 + lam / 2592) < 0 := by
  have : 0 < Real.sqrt (7 / 18 + m ^ 2 / 18 + lam / 2592) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-! tau-Zerlegung des reduzierten Constraints -/

theorem tau_ableitung (T D U τ : ℝ) :
    HasDerivAt (fun t => Real.exp (-3 * t) * T + Real.exp t * D + Real.exp (3 * t) * U)
      (-3 * Real.exp (-3 * τ) * T + Real.exp τ * D + 3 * Real.exp (3 * τ) * U) τ := by
  have h1 := (((hasDerivAt_id τ).const_mul (-3)).exp).mul_const T
  have h2 := (Real.hasDerivAt_exp τ).mul_const D
  have h3 := (((hasDerivAt_id τ).const_mul 3).exp).mul_const U
  convert (h1.add h2).add h3 using 1
  simp only [id]
  ring

/-- Auf C = 0 ist die tau-Ableitung 4 e^tau D + 6 e^(3 tau) U. -/
theorem tau_ableitung_auf_null (T D U τ : ℝ)
    (h : Real.exp (-3 * τ) * T + Real.exp τ * D + Real.exp (3 * τ) * U = 0) :
    -3 * Real.exp (-3 * τ) * T + Real.exp τ * D + 3 * Real.exp (3 * τ) * U
      = 4 * Real.exp τ * D + 6 * Real.exp (3 * τ) * U := by
  linear_combination (-3) * h

/-- Gradiententerm am Kontrollpunkt: das Periodenmittel von (phi')^2/2 mit phi' = cos/3. -/
theorem D_wert : (∫ θ in (0:ℝ)..2 * π, (Real.cos θ / 3) ^ 2 / 2) / (2 * π) = 1 / 36 := by
  have e : ∫ θ in (0:ℝ)..2 * π, (Real.cos θ / 3) ^ 2 / 2
      = (1 / 18) * ∫ θ in (0:ℝ)..2 * π, Real.cos θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    ring
  rw [e, integral_cos_sq]
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  field_simp
  ring

theorem tau_wert (m lam : ℝ) :
    4 * (1 / 36 : ℝ) + 6 * (m ^ 2 / 36 + lam / 5184) = 1 / 9 + m ^ 2 / 6 + lam / 864 ∧
    4 * (1 / 36 : ℝ) + 6 * ((1:ℝ) ^ 2 / 36 + 1 / 5184) = 241 / 864 := by
  constructor
  · ring
  · norm_num

/-- Zeitableitung des Symbols im freien Fall: (1/9)/(-P_0) = -sqrt 14/21. -/
theorem dtau_h_frei :
    (1 / 9) / (-(Real.sqrt (7 / 18))) = -(Real.sqrt 14 / 21) ∧
    0.1781741612 < Real.sqrt 14 / 21 ∧ Real.sqrt 14 / 21 < 0.1781741613 := by
  have hs := sqrt14_sq
  have hpos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [P0_frei]
    field_simp
    linear_combination (-1) * hs
  · exact lt_of_sq_lt (by positivity) (by rw [div_pow, hs]; norm_num)
  · exact lt_of_sq_lt (by norm_num) (by rw [div_pow, hs]; norm_num)

/-- Zeitableitung des Symbols bei m = lambda = 1. -/
theorem dtau_h_wechselwirkend :
    -0.4182213 < (241 / 864) / (-(Real.sqrt (1153 / 2592))) ∧
    (241 / 864) / (-(Real.sqrt (1153 / 2592))) < -0.4182212 := by
  have hs : Real.sqrt (1153 / 2592) ^ 2 = 1153 / 2592 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (1153 / 2592) := Real.sqrt_pos.mpr (by norm_num)
  have e : (241 / 864) / (-(Real.sqrt (1153 / 2592))) = -((241 / 864) / Real.sqrt (1153 / 2592)) := by
    rw [div_neg]
  rw [e]
  have h1 : (241 / 864 : ℝ) < 0.4182213 * Real.sqrt (1153 / 2592) :=
    lt_of_sq_lt (by positivity) (by rw [mul_pow, hs]; norm_num)
  have h2 : 0.4182212 * Real.sqrt (1153 / 2592) < (241 / 864 : ℝ) :=
    lt_of_sq_lt (by norm_num) (by rw [mul_pow, hs]; norm_num)
  constructor
  · rw [neg_lt_neg_iff, div_lt_iff₀ hpos]
    linarith
  · rw [neg_lt_neg_iff, lt_div_iff₀ hpos]
    linarith

/-! Freier Fall in geschlossener Form -/

theorem frei_constraint (τ π2 : ℝ) :
    Real.exp (-3 * τ) * (-(π2 / 2) + 1 / 6) + Real.exp τ * (1 / 36) = 0
      ↔ π2 = 1 / 3 + Real.exp (4 * τ) / 18 := by
  have e1 : Real.exp (3 * τ) * Real.exp (-3 * τ) = 1 := by
    rw [← Real.exp_add]
    simp
  have e2 : Real.exp (3 * τ) * Real.exp τ = Real.exp (4 * τ) := by
    rw [← Real.exp_add]
    ring_nf
  have hp : 0 < Real.exp (3 * τ) := Real.exp_pos _
  constructor
  · intro h
    have := congrArg (fun x => 2 * Real.exp (3 * τ) * x) h
    simp only [mul_zero] at this
    linear_combination (-1) * this + (1 / 3 - π2) * e1 + (1 / 18) * e2
  · intro h
    have hq : Real.exp (-3 * τ) * (-(π2 / 2) + 1 / 6) + Real.exp τ * (1 / 36)
        = Real.exp (-3 * τ) * (1 / 2) * (Real.exp (3 * τ) * Real.exp τ / 18 - Real.exp (4 * τ) / 18) := by
      rw [h]
      have e3 : Real.exp (-3 * τ) * Real.exp (3 * τ) = 1 := by rw [mul_comm]; exact e1
      linear_combination (1 / 36) * Real.exp τ * e3
    rw [hq, e2]
    ring

theorem frei_ableitung :
    HasDerivAt (fun τ => -Real.sqrt (1 / 3 + Real.exp (4 * τ) / 18))
      (-((1 / 9) / Real.sqrt (7 / 18))) 0 := by
  have hf : HasDerivAt (fun τ => 1 / 3 + Real.exp (4 * τ) / 18) (Real.exp (4 * 0) * 4 / 18) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 4).exp).div_const 18
    convert this.const_add (1 / 3) using 1
    simp
  have hne : (1 / 3 + Real.exp (4 * 0) / 18 : ℝ) ≠ 0 := by
    simp
    norm_num
  have h := (hf.sqrt hne).neg
  convert h using 1
  simp only [mul_zero, Real.exp_zero]
  norm_num
  field_simp
  ring

/-! Quadratische Struktur in pi und Wurzelauflösung -/

theorem constraint_ableitung (Cs E πs π : ℝ) :
    HasDerivAt (fun x => Cs - (x ^ 2 - πs ^ 2) / 2 * E) (-π * E) π := by
  have h := ((((hasDerivAt_pow 2 π).sub_const (πs ^ 2)).div_const 2).mul_const E).const_sub Cs
  convert h using 1
  simp
  ring

theorem wurzel (Cs E πs π : ℝ) (hE : 0 < E) (hπ : 0 < π)
    (hC : Cs - (π ^ 2 - πs ^ 2) / 2 * E = 0) :
    π = Real.sqrt (πs ^ 2 + 2 * Cs / E) ∧
    -π * E = -Real.sqrt (E * (πs ^ 2 * E + 2 * Cs)) := by
  have hq : π ^ 2 = πs ^ 2 + 2 * Cs / E := by
    field_simp
    linear_combination (-2) * hC
  constructor
  · rw [← hq]
    exact (Real.sqrt_sq hπ.le).symm
  · have hq2 : E * (πs ^ 2 * E + 2 * Cs) = (E * π) ^ 2 := by
      have : π ^ 2 * E = πs ^ 2 * E + 2 * Cs := by
        rw [hq]
        field_simp
      linear_combination (-E) * this
    rw [hq2, Real.sqrt_sq (by positivity)]
    ring

end GeometrieuhrSymbol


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
