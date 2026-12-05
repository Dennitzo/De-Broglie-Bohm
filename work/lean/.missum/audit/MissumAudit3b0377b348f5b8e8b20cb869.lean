import Lean
import Mathlib
/-
Beweis: Fortpflanzung der punktweisen Impulsconstraint im periodischen konformen Ausgangssystem bei konstanter Lapse
Kapitel: 19
Baut auf: Funktional/Konform/KonformeImpulsconstraint; Funktional/Konform/KonformeKanonik
Aussage: Für H = (beta/2) e^(-3 alpha)(-P^2 + p^2) + (e^alpha/beta)(-(alpha')^2/6 + (phi')^2/2) + (e^(3 alpha)/beta) V(phi) mit beta ungleich 0, N = 1 und verschwindendem Shift sind P-Punkt = -dH/dalpha, p-Punkt = -dH/dphi (Euler-Lagrange), alpha-Punkt = -beta e^(-3 alpha) P und phi-Punkt = beta e^(-3 alpha) p, und für r = P'/3 - P alpha' - p phi' gilt punktweise d_s r = (1/3)(P-Punkt)' - P-Punkt alpha' - P (alpha-Punkt)' - p-Punkt phi' - p (phi-Punkt)' = -d_theta[e^alpha (6 (phi')^2 - (alpha')^2 + alpha'')/(9 beta)], unabhängig von P und p; am homogenen Punkt alpha = 0 ist d_s r = -(4/(3 beta)) phi' phi'', für phi = sin/3 also (2/(27 beta)) sin 2theta, nur mit der sin 2theta-Komponente; ein Shift xi ändert r um xi r' + 2 xi' r, also nicht auf r = 0; die Sekundärbedingung d_theta(6 (phi')^2) = 0 bei alpha = 0 erzwingt für periodisches phi mit stetiger Ableitung phi' = 0; die zurückgezogene Metrik e^(2 alpha(f)) f'^2 dtheta^2 + e^(2 alpha(f))(dx^2 + dy^2) ist nur für f'^2 = 1 konform flach.
-/



namespace ImpulsconstraintFortpflanzung

/-! Homogener Punkt -/

/-- Am homogenen Punkt (alpha identisch 0) ist d_s r = -(4/(3 beta)) phi' phi''. -/
theorem homogen (β : ℝ) (hβ : β ≠ 0) (P p φ F V : ℝ → ℝ) (P1 p1 F2 V1 θ : ℝ)
    (hP : HasDerivAt P P1 θ) (hp : HasDerivAt p p1 θ) (hφ : HasDerivAt φ (F θ) θ)
    (hF : HasDerivAt F F2 θ) (hV : HasDerivAt V V1 (φ θ)) :
    HasDerivAt (fun t => -(3 * β / 2) * (P t ^ 2 - p t ^ 2) - F t ^ 2 / (2 * β) - 3 * V (φ t) / β)
      (-(3 * β / 2) * (2 * P θ * P1 - 2 * p θ * p1) - F θ * F2 / β - 3 * (V1 * F θ) / β) θ ∧
    1 / 3 * (-(3 * β / 2) * (2 * P θ * P1 - 2 * p θ * p1) - F θ * F2 / β - 3 * (V1 * F θ) / β)
      - P θ * (-β * P1) - (F2 - V1) / β * F θ - p θ * (β * p1)
      = -(4 / (3 * β)) * F θ * F2 := by
  constructor
  · have hVφ := hV.comp θ hφ
    have h := ((((hP.pow 2).sub (hp.pow 2)).const_mul (-(3 * β / 2))).sub
      ((hF.pow 2).div_const (2 * β))).sub ((hVφ.const_mul 3).div_const β)
    convert h using 1
    simp only [Nat.cast_ofNat]
    ring
  · field_simp
    ring

theorem homogen_konkret (β θ : ℝ) (hβ : β ≠ 0) :
    -(4 / (3 * β)) * (Real.cos θ / 3) * (-(Real.sin θ) / 3) = 2 / (27 * β) * Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]
  field_simp
  ring

/-! Allgemeiner Fall -/

/-- Zeitableitung von P als Funktion von theta und ihre theta-Ableitung. -/
theorem allgemein (β : ℝ) (hβ : β ≠ 0) (al A1 A2 P p φ F V : ℝ → ℝ) (a3 P1 p1 f2 V1 θ : ℝ)
    (hal : HasDerivAt al (A1 θ) θ) (hA1 : HasDerivAt A1 (A2 θ) θ) (hA2 : HasDerivAt A2 a3 θ)
    (hP : HasDerivAt P P1 θ) (hp : HasDerivAt p p1 θ) (hφ : HasDerivAt φ (F θ) θ)
    (hF : HasDerivAt F f2 θ) (hV : HasDerivAt V V1 (φ θ)) :
    let E := Real.exp (al θ)
    let Pd := 3 * β / 2 * (Real.exp (-3 * al θ) * (-3 * A1 θ) * (-P θ ^ 2 + p θ ^ 2)
        + Real.exp (-3 * al θ) * (-(2 * P θ * P1) + 2 * p θ * p1))
      - (E * A1 θ / β * (-A1 θ ^ 2 / 6 + F θ ^ 2 / 2) + E / β * (-(2 * A1 θ * A2 θ) / 6 + 2 * F θ * f2 / 2))
      - 3 * (Real.exp (3 * al θ) * (3 * A1 θ) / β * V (φ θ) + Real.exp (3 * al θ) / β * (V1 * F θ))
      - (E * A1 θ / (3 * β) * (A1 θ ^ 2 + A2 θ) + E / (3 * β) * (2 * A1 θ * A2 θ + a3))
    let Pdot := 3 * β / 2 * Real.exp (-3 * al θ) * (-P θ ^ 2 + p θ ^ 2)
      - E / β * (-A1 θ ^ 2 / 6 + F θ ^ 2 / 2) - 3 * (Real.exp (3 * al θ) / β) * V (φ θ)
      - E / (3 * β) * (A1 θ ^ 2 + A2 θ)
    let ad := -β * (Real.exp (-3 * al θ) * (-3 * A1 θ) * P θ + Real.exp (-3 * al θ) * P1)
    let fd := β * (Real.exp (-3 * al θ) * (-3 * A1 θ) * p θ + Real.exp (-3 * al θ) * p1)
    let pdot := -(Real.exp (3 * al θ) / β) * V1 + E / β * (A1 θ * F θ + f2)
    HasDerivAt (fun t => 3 * β / 2 * Real.exp (-3 * al t) * (-P t ^ 2 + p t ^ 2)
      - Real.exp (al t) / β * (-A1 t ^ 2 / 6 + F t ^ 2 / 2) - 3 * (Real.exp (3 * al t) / β) * V (φ t)
      - Real.exp (al t) / (3 * β) * (A1 t ^ 2 + A2 t)) Pd θ ∧
    HasDerivAt (fun t => -β * Real.exp (-3 * al t) * P t) ad θ ∧
    HasDerivAt (fun t => β * Real.exp (-3 * al t) * p t) fd θ ∧
    1 / 3 * Pd - Pdot * A1 θ - P θ * ad - pdot * F θ - p θ * fd
      = -(E / (9 * β) * (A1 θ * (6 * F θ ^ 2 - A1 θ ^ 2 + A2 θ) + 12 * F θ * f2
          - 2 * A1 θ * A2 θ + a3)) := by
  intro E Pd Pdot ad fd pdot
  have e1 := (hal.const_mul (-3)).exp
  have e2 := hal.exp
  have e3 := (hal.const_mul 3).exp
  have hVφ := hV.comp θ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have T1 := (e1.const_mul (3 * β / 2)).mul ((hP.pow 2).neg.add (hp.pow 2))
    have T2 := (e2.div_const β).mul (((hA1.pow 2).neg.div_const 6).add ((hF.pow 2).div_const 2))
    have T3 := ((e3.div_const β).const_mul 3).mul hVφ
    have T4 := (e2.div_const (3 * β)).mul ((hA1.pow 2).add hA2)
    convert ((T1.sub T2).sub T3).sub T4 using 1
    simp only [Pd, E, Nat.cast_ofNat, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, Function.comp_apply,
      show (2:ℕ) - 1 = 1 from rfl, pow_one]
    ring
  · convert (e1.const_mul (-β)).mul hP using 1
    simp only [ad]
    ring
  · convert (e1.const_mul β).mul hp using 1
    simp only [fd]
    ring
  · have hE : 0 < E := Real.exp_pos _
    have k1 : Real.exp (-3 * al θ) = 1 / E ^ 3 := by
      simp only [E]
      rw [← Real.exp_nat_mul, ← Real.exp_neg, one_div, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have k3 : Real.exp (3 * al θ) = E ^ 3 := by
      simp only [E]
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    simp only [Pd, Pdot, ad, fd, pdot]
    rw [k1, k3]
    field_simp
    ring

/-! Shift-Transformation -/

/-- Jet-Identität: delta r = xi r' + 2 xi' r für delta P = (xi P)', delta alpha = xi alpha' + xi'/3,
delta p = (xi p)', delta phi = xi phi'. -/
theorem shift (ξ0 ξ1 ξ2 P0 P1 P2 a1 a2 p0 p1 f1 f2 : ℝ) :
    let r := P1 / 3 - P0 * a1 - p0 * f1
    let r' := P2 / 3 - P1 * a1 - P0 * a2 - p1 * f1 - p0 * f2
    1 / 3 * (ξ2 * P0 + 2 * ξ1 * P1 + ξ0 * P2) - (ξ1 * P0 + ξ0 * P1) * a1
      - P0 * (ξ1 * a1 + ξ0 * a2 + ξ2 / 3) - (ξ1 * p0 + ξ0 * p1) * f1 - p0 * (ξ1 * f1 + ξ0 * f2)
      = ξ0 * r' + 2 * ξ1 * r := by
  intro r r'
  simp only [r, r']
  ring

/-! Sekundärbedingung -/

theorem sekundaer (φ F : ℝ → ℝ) (hφ : ∀ θ, HasDerivAt φ (F θ) θ) (hF : Continuous F)
    (hc : ∀ θ, HasDerivAt (fun t => F t ^ 2) 0 θ) (hper : φ (2 * Real.pi) = φ 0) :
    ∀ θ, F θ = 0 := by
  have hconst : ∀ θ, F θ ^ 2 = F 0 ^ 2 := by
    intro θ
    exact is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) θ 0
  have hall : ∀ θ, F θ = F 0 := by
    intro θ
    by_contra hne
    have hneg : F θ = -F 0 := by
      have := hconst θ
      have h2 : (F θ - F 0) * (F θ + F 0) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (by linarith) hne
      · linarith
    have h0 : (0:ℝ) ∈ Set.uIcc (F θ) (F 0) := by
      rw [hneg, Set.mem_uIcc]
      rcases le_total 0 (F 0) with h | h
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith
    obtain ⟨c, _, hc0⟩ := intermediate_value_uIcc hF.continuousOn h0
    have : F 0 ^ 2 = 0 := by
      rw [← hconst c, hc0]
      ring
    have hz : F 0 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      exact this
    apply hne
    rw [hneg, hz]
    ring
  have hlin : ∀ θ, φ θ - F 0 * θ = φ 0 - F 0 * 0 := by
    intro θ
    have hd : ∀ t, HasDerivAt (fun t => φ t - F 0 * t) 0 t := by
      intro t
      have := (hφ t).sub ((hasDerivAt_id t).const_mul (F 0))
      convert this using 1
      rw [hall t]
      simp
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) θ 0
  have h2pi := hlin (2 * Real.pi)
  rw [hper] at h2pi
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have hk : F 0 = 0 := by
    have : F 0 * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  intro θ
  rw [hall θ, hk]

/-! Bruch der konformen Form -/

theorem konform_bruch (a f1 : ℝ) (h : Real.exp (2 * a) * f1 ^ 2 = Real.exp (2 * a)) :
    f1 ^ 2 = 1 := by
  have hp : Real.exp (2 * a) ≠ 0 := (Real.exp_pos _).ne'
  have := mul_left_cancel₀ hp (h.trans (mul_one _).symm)
  exact this

end ImpulsconstraintFortpflanzung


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
