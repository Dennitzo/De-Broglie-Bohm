import Lean
import Mathlib
/-
Beweis: Lokale Auflösbarkeit der konformen Impulsconstraint auf dem Kreis
Kapitel: 19
Baut auf: Funktional/Konform/KonformeImpulsconstraint
Aussage: Für H_theta = -P'/3 + P alpha' + p phi' gilt (P e^{-3 alpha})' = e^{-3 alpha}(P' - 3 alpha' P) und -3 e^{-3 alpha} H_theta = (P e^{-3 alpha})' - 3 e^{-3 alpha} p phi'; für alpha = alpha_0 + alpha_1 sin, p = p_0, phi = q sin und alpha_1 ungleich 0 löst P = P_0 e^{3 alpha_1 sin} + (p_0 q/alpha_1)(e^{3 alpha_1 sin} - 1) die Constraint exakt und periodisch, ist für P_0 = -p_0 q/alpha_1 konstant und strebt für alpha_1 gegen 0 gegen P_0 + 3 p_0 q sin; jede periodische stetig differenzierbare Lösung erzwingt das Verschwinden des Integrals von e^{-3 alpha} p phi', das für phi = q sin automatisch null ist, für phi = q cos mit p_0 q alpha_1 ungleich 0 aber nicht, sodass dort keine periodische Lösung existiert; bei räumlich konstantem alpha löst P = P_0 + 3 p_0 q sin(k theta) die Constraint für phi = q sin(k theta) und jedes reelle k.
-/



noncomputable section

open Real Filter Topology

namespace KonformAufloesung

/-- Konforme Impulsconstraint in einer Raumrichtung. -/
def Hθ (P' P α' p φ' : ℝ) : ℝ := -(1 / 3) * P' + P * α' + p * φ'

theorem integrierender_faktor (P α : ℝ → ℝ) (P' α' θ : ℝ) (hP : HasDerivAt P P' θ)
    (hα : HasDerivAt α α' θ) :
    HasDerivAt (fun t => P t * exp (-3 * α t)) (exp (-3 * α θ) * (P' - 3 * α' * P θ)) θ := by
  have h := hP.mul (hα.const_mul (-3)).exp
  convert h using 1
  ring

theorem constraint_faktor (P' P α' p φ' E : ℝ) :
    -3 * E * Hθ P' P α' p φ' = E * (P' - 3 * α' * P) - 3 * E * p * φ' := by
  unfold Hθ
  ring

/-! Explizite periodische Loesung -/

def Pexp (P0 p0 q α1 θ : ℝ) : ℝ :=
  P0 * exp (3 * α1 * sin θ) + p0 * q / α1 * (exp (3 * α1 * sin θ) - 1)

theorem Pexp_ableitung (P0 p0 q α1 θ : ℝ) :
    HasDerivAt (Pexp P0 p0 q α1)
      (3 * α1 * cos θ * exp (3 * α1 * sin θ) * (P0 + p0 * q / α1)) θ := by
  have he : HasDerivAt (fun t => exp (3 * α1 * sin t)) (exp (3 * α1 * sin θ) * (3 * α1 * cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (3 * α1)).exp
  have h := (he.const_mul P0).add ((he.sub_const 1).const_mul (p0 * q / α1))
  unfold Pexp
  convert h using 1
  ring

theorem Pexp_loest (P0 p0 q α1 θ : ℝ) (hα : α1 ≠ 0) :
    Hθ (3 * α1 * cos θ * exp (3 * α1 * sin θ) * (P0 + p0 * q / α1)) (Pexp P0 p0 q α1 θ)
      (α1 * cos θ) p0 (q * cos θ) = 0 := by
  unfold Hθ Pexp
  field_simp
  ring

theorem Pexp_periodisch (P0 p0 q α1 θ : ℝ) :
    Pexp P0 p0 q α1 (θ + 2 * π) = Pexp P0 p0 q α1 θ := by
  unfold Pexp
  rw [sin_add_two_pi]

/-- Fuer `P_0 = -p_0 q/alpha_1` ist die Loesung konstant und liegt im Trimmraum. -/
theorem Pexp_konstant (p0 q α1 θ : ℝ) :
    Pexp (-(p0 * q / α1)) p0 q α1 θ = -(p0 * q / α1) := by
  unfold Pexp
  ring

/-- Grenzfall alpha_1 gegen 0: die Loesung geht in `P_0 + 3 p_0 q sin theta` ueber, den
Anschluss an die fruehere Fassung mit raeumlich konstantem alpha. -/
theorem Pexp_grenzwert (P0 p0 q θ : ℝ) :
    Tendsto (fun α1 => Pexp P0 p0 q α1 θ) (𝓝[≠] 0) (𝓝 (P0 + 3 * p0 * q * sin θ)) := by
  have hd : HasDerivAt (fun a => exp (3 * a * sin θ)) (3 * sin θ) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (3 * sin θ)).exp
    convert h using 1
    · funext a
      simp only [id]
      ring_nf
    · simp
  have hs := hd.tendsto_slope_zero
  simp only [zero_add, mul_zero, zero_mul, exp_zero, smul_eq_mul] at hs
  have hc : Tendsto (fun a : ℝ => exp (3 * a * sin θ)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun a : ℝ => exp (3 * a * sin θ) := by fun_prop
    have h0 := this.tendsto 0
    simp only [mul_zero, zero_mul, exp_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsum := (hc.const_mul P0).add (hs.const_mul (p0 * q))
  rw [mul_one] at hsum
  convert hsum using 2 with a
  · unfold Pexp
    ring
  · ring

/-! Loesbarkeitsbedingung der Periodizitaet -/

theorem loesbarkeit (P α P' α' p φ' : ℝ → ℝ) (hP : ∀ θ, HasDerivAt P (P' θ) θ)
    (hα : ∀ θ, HasDerivAt α (α' θ) θ)
    (cα : Continuous α) (cp : Continuous p) (cφ : Continuous φ')
    (hH : ∀ θ, Hθ (P' θ) (P θ) (α' θ) (p θ) (φ' θ) = 0)
    (hperP : P (2 * π) = P 0) (hperα : α (2 * π) = α 0) :
    ∫ θ in (0:ℝ)..2 * π, exp (-3 * α θ) * p θ * φ' θ = 0 := by
  have hd : ∀ θ, HasDerivAt (fun t => P t * exp (-3 * α t))
      (3 * (exp (-3 * α θ) * p θ * φ' θ)) θ := by
    intro θ
    have h := integrierender_faktor P α (P' θ) (α' θ) θ (hP θ) (hα θ)
    have hz := constraint_faktor (P' θ) (P θ) (α' θ) (p θ) (φ' θ) (exp (-3 * α θ))
    rw [hH θ] at hz
    convert h using 1
    linear_combination hz
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ => 3 * (exp (-3 * α θ) * p θ * φ' θ)).intervalIntegrable 0 (2 * π))
  rw [intervalIntegral.integral_const_mul, hperP, hperα, sub_self] at hint
  linarith

/-- Fuer `phi = q sin theta` ist die Bedingung automatisch erfuellt (Paritaet). -/
theorem bedingung_sin (α0 α1 p0 q : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, exp (-3 * (α0 + α1 * sin θ)) * p0 * (q * cos θ) = 0 := by
  have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * π) (f := sin) (f' := cos)
    (g := fun u => exp (-3 * (α0 + α1 * u)) * p0 * q) (fun x _ => Real.hasDerivAt_sin x)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp, sin_two_pi, sin_zero, intervalIntegral.integral_same] at this
  calc ∫ θ in (0:ℝ)..2 * π, exp (-3 * (α0 + α1 * sin θ)) * p0 * (q * cos θ)
      = ∫ x in (0:ℝ)..2 * π, exp (-3 * (α0 + α1 * sin x)) * p0 * q * cos x := by
        congr 1
        funext θ
        ring
    _ = 0 := this

/-- Elementare Vorzeichenaussage `x (e^x - 1) > 0` fuer `x ungleich 0`. -/
theorem vorzeichen (x : ℝ) (hx : x ≠ 0) : 0 < x * (exp x - 1) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have : exp x < 1 := by simpa using Real.exp_lt_exp.mpr h
    nlinarith
  · have : 1 < exp x := by simpa using Real.exp_lt_exp.mpr h
    nlinarith

theorem sin_neg_zweite (θ : ℝ) (h1 : π < θ) (h2 : θ < 2 * π) : sin θ < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (x := θ - π) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h
  linarith

/-- Fuer `z ungleich 0` ist `z` mal dem Mittel von `e^{z sin} sin` positiv; insbesondere
verschwindet das Mittel nicht. -/
theorem mittel_exp_sin (z : ℝ) (hz : z ≠ 0) :
    0 < z * ∫ θ in (0:ℝ)..2 * π, exp (z * sin θ) * sin θ := by
  have hpos : ∀ a b : ℝ, a < b → (∀ θ ∈ Set.Ioo a b, sin θ ≠ 0) →
      0 < ∫ θ in a..b, (z * sin θ) * (exp (z * sin θ) - 1) := by
    intro a b hab hs
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun θ => (z * sin θ) * (exp (z * sin θ) - 1)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      _ hab
    intro θ hθ
    exact vorzeichen _ (mul_ne_zero hz (hs θ hθ))
  have h1 := hpos 0 π pi_pos (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
  have h2 := hpos π (2 * π) (by linarith [pi_pos])
    (fun θ hθ => (sin_neg_zweite θ hθ.1 hθ.2).ne)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous fun θ => (z * sin θ) * (exp (z * sin θ) - 1)).intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    ((by fun_prop : Continuous fun θ => (z * sin θ) * (exp (z * sin θ) - 1)).intervalIntegrable (μ := MeasureTheory.volume) π (2 * π))
  have htot : 0 < ∫ θ in (0:ℝ)..2 * π, (z * sin θ) * (exp (z * sin θ) - 1) := by
    rw [← hsum]
    linarith
  have hrew : (fun θ => (z * sin θ) * (exp (z * sin θ) - 1))
      = fun θ => z * (exp (z * sin θ) * sin θ) - z * sin θ := by
    funext θ
    ring
  have hT : ∫ θ in (0:ℝ)..2 * π, (z * sin θ) * (exp (z * sin θ) - 1)
      = z * ∫ θ in (0:ℝ)..2 * π, exp (z * sin θ) * sin θ := by
    rw [hrew, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => z * (exp (z * sin θ) * sin θ)).intervalIntegrable
        (μ := MeasureTheory.volume) _ _)
      ((by fun_prop : Continuous fun θ => z * sin θ).intervalIntegrable
        (μ := MeasureTheory.volume) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
    simp
  rw [← hT]
  exact htot

/-- Fuer `phi = q cos theta`, `alpha = alpha_0 + alpha_1 sin theta`, `p = p_0` und
`p_0 q alpha_1 ungleich 0` verschwindet das Loesbarkeitsintegral nicht. -/
theorem bedingung_cos (α0 α1 p0 q : ℝ) (h : p0 * q * α1 ≠ 0) :
    ∫ θ in (0:ℝ)..2 * π, exp (-3 * (α0 + α1 * sin θ)) * p0 * (-(q * sin θ)) ≠ 0 := by
  have hα : α1 ≠ 0 := right_ne_zero_of_mul h
  have hpq : p0 * q ≠ 0 := left_ne_zero_of_mul h
  have hm := mittel_exp_sin (-3 * α1) (by simpa using hα)
  have hrew : (fun θ => exp (-3 * (α0 + α1 * sin θ)) * p0 * (-(q * sin θ)))
      = fun θ => (-(p0 * q) * exp (-3 * α0)) * (exp (-3 * α1 * sin θ) * sin θ) := by
    funext θ
    rw [show -3 * (α0 + α1 * sin θ) = -3 * α0 + -3 * α1 * sin θ by ring, exp_add]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpq) (exp_pos _).ne') ?_
  intro h0
  rw [h0, mul_zero] at hm
  exact lt_irrefl _ hm

/-- Folgerung: fuer `phi = q cos theta` gibt es keine periodische, stetig differenzierbare
Loesung der lokalen Impulsconstraint im konformen Sektor. -/
theorem keine_loesung_cos (α0 α1 p0 q : ℝ) (h : p0 * q * α1 ≠ 0) :
    ¬ ∃ P P' : ℝ → ℝ, (∀ θ, HasDerivAt P (P' θ) θ) ∧ P (2 * π) = P 0 ∧
      ∀ θ, Hθ (P' θ) (P θ) (α1 * cos θ) p0 (-(q * sin θ)) = 0 := by
  rintro ⟨P, P', hP, hper, hH⟩
  have hα : ∀ θ, HasDerivAt (fun t => α0 + α1 * sin t) (α1 * cos θ) θ := by
    intro θ
    have h := (hasDerivAt_const θ α0).add ((Real.hasDerivAt_sin θ).const_mul α1)
    convert h using 1
    ring
  have hl := loesbarkeit P (fun t => α0 + α1 * sin t) P' (fun θ => α1 * cos θ) (fun _ => p0)
    (fun θ => -(q * sin θ)) hP hα (by fun_prop) (by fun_prop) (by fun_prop)
    hH hper (by simp)
  exact bedingung_cos α0 α1 p0 q h hl

/-! Anschluss an Abschnitt 19.5: raeumlich konstantes alpha -/

theorem konstant_alpha (P0 p0 q k θ : ℝ) :
    HasDerivAt (fun t => P0 + 3 * p0 * q * sin (k * t)) (3 * p0 * q * (cos (k * θ) * k)) θ ∧
      Hθ (3 * p0 * q * (cos (k * θ) * k)) (P0 + 3 * p0 * q * sin (k * θ)) 0 p0
        (q * (cos (k * θ) * k)) = 0 := by
  constructor
  · have h := (((hasDerivAt_id θ).const_mul k).sin).const_mul (3 * p0 * q)
    have h2 := h.const_add P0
    convert h2 using 1
    simp
  · unfold Hθ
    ring

end KonformAufloesung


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
