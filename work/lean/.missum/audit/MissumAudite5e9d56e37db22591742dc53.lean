import Lean
import Mathlib
/-
Beweis: Rückwirkungs-Wirkung, Euler-Lagrange-Gleichungen und Friedmann-Form für n Felder
Kapitel: 10
Baut auf: GeometrieFeld/FLRW/PotentialRueckwirkung; NFelder/NFieldConstraintPropagation
Aussage: Für n homogene Felder, β ≠ 0 und L_Q = (e^{3α}/(2βN))(-α̇^2 + Σ_I(φ̇^I)^2) - Ne^{3α}𝒰 - NQ_M gilt die Legendre-Identität p_Aq̇^A - N(𝒞 + Q_M) = L_Q; bei N = 1 ist ∂L_Q/∂N = 0 äquivalent zu E = H^2 - K_v - 2β𝒰 - 2βe^{-3α}Q_M = 0, d/dt(∂L_Q/∂α̇) = -(e^{3α}/β)(Ḣ + 3H^2), ∂L_Q/∂α = (3e^{3α}/(2β))(-H^2 + K_v) - 3e^{3α}𝒰 - Q_{M,α}, die α-Gleichung ist äquivalent zu 2Ḣ = -3H^2 - 3K_v + 6β𝒰 + 2βe^{-3α}Q_{M,α}, ∂L_Q/∂φ̇^I = (e^{3α}/β)v_I mit Zeitableitung (e^{3α}/β)(v̇_I + 3Hv_I), ∂L_Q/∂φ^I = -e^{3α}𝒰_{,I} - Q_{M,φ^I} (partielle Ableitungen als Werte der Fréchet-Ableitungen auf den Basisvektoren), und die φ^I-Gleichung ist äquivalent zu v̇_I = -3Hv_I - β𝒰_{,I} - βe^{-3α}Q_{M,φ^I}; mit ρ_F = K_v/(2β) + 𝒰, p_F = K_v/(2β) - 𝒰, ρ_Q = e^{-3α}Q_M, p_Q = -(e^{-3α}/3)Q_{M,α} ist E = 0 äquivalent zu H^2 = 2β(ρ_F + ρ_Q), es gilt ρ_tot + p_tot = K_v/β + e^{-3α}Q_M - (e^{-3α}/3)Q_{M,α}, aus E = 0 und der α-Gleichung folgt Ḣ = -3β(ρ_tot + p_tot), und ohne E = 0 gilt diese Form im Allgemeinen nicht.
-/



/-!
Rückwirkungs-Wirkung des endlichen homogenen Modells mit n Feldern (Abschnitte 10.1 und 10.2)

`H` steht für `α̇`, `v : Fin n → ℝ` für die Feldgeschwindigkeiten `φ̇^I`, `kin v` für
`K_v = Σ_I v_I^2`. `Uc` ist der Wert von `𝒰`, `Q` der Wert von `Q_M`. Partielle
Ableitungen nach `φ^I` werden durch Variation der `I`-ten Komponente
(`Function.update`) gebildet; das Potential `𝒰` und das Quantenpotential `Q_M` sind
fest vorgegebene, an der betrachteten Stelle Fréchet-differenzierbare Funktionen
auf `ℝ^n` bzw. `ℝ × ℝ^n`, ihre partiellen Ableitungen die Werte der Ableitung auf den
Basisvektoren `Pi.single I 1`.

Abgrenzung: Formalisiert sind die Legendre-Identität, die partiellen Ableitungen der
Lagrange-Funktion und die Äquivalenz der Euler-Lagrange-Gleichungen mit den in 10.1
angegebenen Gleichungen, sowie die Friedmann- und Raychaudhuri-Form von 10.2.
Nicht formalisiert ist die Aussage, dass die Bahnen des fixierten Zustands genau die
Lösungen mit Anfangsimpuls auf dem Graphen `p_A = ∂_A S` sind, und die Hamilton-Form
der Impulsentwicklung (Kapitel 9).
-/

namespace RueckwirkungsWirkungN

open Finset

noncomputable section

variable {n : ℕ}

lemma exp_neg3 (α : ℝ) : Real.exp (-3 * α) = (Real.exp (3 * α))⁻¹ := by
  rw [← Real.exp_neg]
  ring_nf

/-- Kinetisches Aggregat `K_v = Σ_I v_I^2`. -/
def kin (w : Fin n → ℝ) : ℝ := ∑ I, w I ^ 2

theorem kin_smul (c : ℝ) (p : Fin n → ℝ) : kin (fun I => c * p I) = c ^ 2 * kin p := by
  unfold kin
  rw [mul_sum]
  exact sum_congr rfl (fun I _ => by ring)

/-- Die quantenkorrigierte Lagrange-Funktion `L_Q = L_cl - NQ_M` für `n` Felder. -/
def lagQ (β N α dα : ℝ) (dφ : Fin n → ℝ) (Uc Q : ℝ) : ℝ :=
  Real.exp (3 * α) / (2 * β * N) * (-dα ^ 2 + kin dφ) - N * Real.exp (3 * α) * Uc - N * Q

/-- Die klassische Zwangsfunktion `𝒞_n = (βe^{-3α}/2)(-p_α^2 + Σ p_I^2) + e^{3α}𝒰`. -/
def constraintC (β α pα : ℝ) (p : Fin n → ℝ) (Uc : ℝ) : ℝ :=
  β * Real.exp (-3 * α) / 2 * (-pα ^ 2 + kin p) + Real.exp (3 * α) * Uc

/-- Der Hamilton-Zwang in Friedmannschreibweise `E = H^2 - K_v - 2β𝒰 - 2βe^{-3α}Q_M`. -/
def zwangE (β α H : ℝ) (v : Fin n → ℝ) (Uc Q : ℝ) : ℝ :=
  H ^ 2 - kin v - 2 * β * Uc - 2 * β * (Real.exp (-3 * α) * Q)

/-- **Legendre-Identität.** Mit den Legendre-Geschwindigkeiten
`α̇ = -βNe^{-3α}p_α`, `φ̇^I = βNe^{-3α}p_I` ist `p_αα̇ + Σ_I p_Iφ̇^I - N(𝒞_n + Q_M) = L_Q`. -/
theorem legendre_quantum (β N α pα : ℝ) (p : Fin n → ℝ) (Uc Q : ℝ) (hN : N ≠ 0) :
    pα * (-β * N * Real.exp (-3 * α) * pα)
        + ∑ I, p I * (β * N * Real.exp (-3 * α) * p I)
        - N * (constraintC β α pα p Uc + Q)
      = lagQ β N α (-β * N * Real.exp (-3 * α) * pα)
          (fun I => β * N * Real.exp (-3 * α) * p I) Uc Q := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  have hs : ∑ I, p I * (β * N * Real.exp (-3 * α) * p I)
      = β * N * Real.exp (-3 * α) * kin p := by
    unfold kin
    rw [mul_sum]
    exact sum_congr rfl (fun I _ => by ring)
  unfold lagQ constraintC
  rw [hs, kin_smul, exp_neg3]
  field_simp
  ring

/-- **Lapse-Ableitung.** `∂L_Q/∂N = -(e^{3α}/(2βN^2))(-α̇^2 + K_v) - e^{3α}𝒰 - Q_M`. -/
theorem lapse_derivative (β N α dα : ℝ) (dφ : Fin n → ℝ) (Uc Q : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun m => lagQ β m α dα dφ Uc Q)
      (-(Real.exp (3 * α) / (2 * β * N ^ 2)) * (-dα ^ 2 + kin dφ)
        - Real.exp (3 * α) * Uc - Q) N := by
  have hinv : HasDerivAt (fun m : ℝ => 1 / m) (-1 / N ^ 2) N := by
    convert (hasDerivAt_const N (1:ℝ)).div (hasDerivAt_id N) hN using 1
    simp
  have h := ((hinv.const_mul (Real.exp (3 * α) / (2 * β) * (-dα ^ 2 + kin dφ))).sub
    ((hasDerivAt_id N).mul_const (Real.exp (3 * α) * Uc))).sub ((hasDerivAt_id N).mul_const Q)
  unfold lagQ
  convert h using 1
  · funext m
    simp only [id, Pi.sub_apply]
    ring
  · ring

/-- **Constraint aus der Lapse-Variation.** Bei `N = 1` ist `∂L_Q/∂N = 0` äquivalent zu
`E = H^2 - K_v - 2β𝒰 - 2βe^{-3α}Q_M = 0`. -/
theorem constraint_from_lapse (β α H : ℝ) (v : Fin n → ℝ) (Uc Q : ℝ) (hβ : β ≠ 0) :
    (-(Real.exp (3 * α) / (2 * β * 1 ^ 2)) * (-H ^ 2 + kin v) - Real.exp (3 * α) * Uc - Q = 0)
      ↔ zwangE β α H v Uc Q = 0 := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  have key : -(Real.exp (3 * α) / (2 * β * 1 ^ 2)) * (-H ^ 2 + kin v)
        - Real.exp (3 * α) * Uc - Q
      = (Real.exp (3 * α) / (2 * β)) * zwangE β α H v Uc Q := by
    unfold zwangE
    rw [exp_neg3]
    field_simp
    ring
  have hne : Real.exp (3 * α) / (2 * β) ≠ 0 := by positivity
  rw [key]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hne
  · intro h
    rw [h, mul_zero]

/-- `∂L_Q/∂α̇ = -(e^{3α}/β)H` bei `N = 1`. -/
theorem momentum_alpha (β α H : ℝ) (v : Fin n → ℝ) (Uc Q : ℝ) :
    HasDerivAt (fun d => lagQ β 1 α d v Uc Q) (-(Real.exp (3 * α) / β) * H) H := by
  have h := ((((hasDerivAt_id H).pow 2).neg.add_const (kin v)).const_mul
    (Real.exp (3 * α) / (2 * β * 1))).sub_const (1 * Real.exp (3 * α) * Uc)
  convert h.sub_const (1 * Q) using 1
  simp only [id]
  push_cast
  ring

/-- **Zeitableitung des α-Impulses bei `N = 1`:** `-(e^{3α}/β)(Ḣ + 3H^2)`. -/
theorem momentum_alpha_time (β : ℝ) (α H : ℝ → ℝ) (t dH : ℝ)
    (hα : HasDerivAt α (H t) t) (hH : HasDerivAt H dH t) :
    HasDerivAt (fun s => -(Real.exp (3 * α s) / β) * H s)
      (-(Real.exp (3 * α t) / β) * (dH + 3 * H t ^ 2)) t := by
  have he := ((hα.const_mul 3).exp.div_const β).neg.mul hH
  convert he using 1
  simp only [Pi.neg_apply]
  ring

/-- `∂L_Q/∂α = (3e^{3α}/(2β))(-H^2 + K_v) - 3e^{3α}𝒰 - Q_{M,α}` bei `N = 1`; `Qf` ist
`α ↦ Q_M(α, φ)` bei festen Feldwerten. -/
theorem dL_dalpha (β α H : ℝ) (v : Fin n → ℝ) (Uc Qa : ℝ) (Qf : ℝ → ℝ)
    (hQ : HasDerivAt Qf Qa α) :
    HasDerivAt (fun y => lagQ β 1 y H v Uc (Qf y))
      (3 * Real.exp (3 * α) / (2 * β) * (-H ^ 2 + kin v) - 3 * Real.exp (3 * α) * Uc - Qa) α := by
  have he : HasDerivAt (fun y => Real.exp (3 * y)) (Real.exp (3 * α) * 3) α :=
    ((hasDerivAt_id α).const_mul 3).exp.congr_deriv (by simp)
  have h := (((he.div_const (2 * β * 1)).mul_const (-H ^ 2 + kin v)).sub
    ((he.const_mul 1).mul_const Uc)).sub (hQ.const_mul 1)
  unfold lagQ
  convert h using 1
  ring

/-- **Geometrische Gleichung.** Die Euler-Lagrange-Gleichung in `α` ist äquivalent zu
`2Ḣ = -3H^2 - 3K_v + 6β𝒰 + 2βe^{-3α}Q_{M,α}`. -/
theorem geometric_equation (β α H : ℝ) (v : Fin n → ℝ) (Uc Qa dH : ℝ) (hβ : β ≠ 0) :
    (-(Real.exp (3 * α) / β) * (dH + 3 * H ^ 2)
        = 3 * Real.exp (3 * α) / (2 * β) * (-H ^ 2 + kin v) - 3 * Real.exp (3 * α) * Uc - Qa)
      ↔ 2 * dH = -3 * H ^ 2 - 3 * kin v + 6 * β * Uc
          + 2 * β * (Real.exp (-3 * α) * Qa) := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  rw [exp_neg3]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination -h
  · intro h
    field_simp
    field_simp at h
    linear_combination -h

/-- Partielle Ableitung von `K_v` nach `v_I`: `∂K_v/∂v_I = 2v_I`. -/
theorem kin_update_hasDerivAt (v : Fin n → ℝ) (I : Fin n) :
    HasDerivAt (fun d => kin (Function.update v I d)) (2 * v I) (v I) := by
  have h : ∀ J ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun d => Function.update v I d J ^ 2) (if J = I then 2 * v I else 0) (v I) := by
    intro J _
    by_cases hJ : J = I
    · subst hJ
      simp only [Function.update_self, if_true]
      convert (hasDerivAt_id (v J)).pow 2 using 1
      simp
    · simp only [Function.update_of_ne hJ, hJ, if_false]
      exact hasDerivAt_const _ _
  have hs := HasDerivAt.sum h
  rw [Finset.sum_ite_eq'] at hs
  simp only [mem_univ, if_true] at hs
  convert hs using 1
  funext d
  simp [kin, Finset.sum_apply]

/-- `∂L_Q/∂φ̇^I = (e^{3α}/β)v_I` bei `N = 1`. -/
theorem momentum_phi (β α H : ℝ) (v : Fin n → ℝ) (Uc Q : ℝ) (I : Fin n) :
    HasDerivAt (fun d => lagQ β 1 α H (Function.update v I d) Uc Q)
      (Real.exp (3 * α) / β * v I) (v I) := by
  have h := ((((kin_update_hasDerivAt v I).const_add (-H ^ 2)).const_mul
    (Real.exp (3 * α) / (2 * β * 1))).sub_const (1 * Real.exp (3 * α) * Uc)).sub_const (1 * Q)
  unfold lagQ
  convert h using 1
  field_simp

/-- Zeitableitung des `φ^I`-Impulses `(e^{3α}/β)v_I` bei `N = 1`. -/
theorem momentum_phi_time (β : ℝ) (α : ℝ → ℝ) (v : ℝ → Fin n → ℝ) (I : Fin n) (t H dv : ℝ)
    (hα : HasDerivAt α H t) (hv : HasDerivAt (fun s => v s I) dv t) :
    HasDerivAt (fun s => Real.exp (3 * α s) / β * v s I)
      (Real.exp (3 * α t) / β * (dv + 3 * H * v t I)) t := by
  have he := ((hα.const_mul 3).exp.div_const β).mul hv
  convert he using 1
  ring

/-- `∂L_Q/∂φ^I = -e^{3α}𝒰_{,I} - Q_{M,φ^I}` bei `N = 1`, mit
`𝒰_{,I} = U'(e_I)` und `Q_{M,φ^I} = L(0, e_I)`. -/
theorem dL_dphi (β α H : ℝ) (w φ : Fin n → ℝ) (I : Fin n)
    (U : (Fin n → ℝ) → ℝ) (U' : (Fin n → ℝ) →L[ℝ] ℝ)
    (Q : ℝ × (Fin n → ℝ) → ℝ) (L : ℝ × (Fin n → ℝ) →L[ℝ] ℝ)
    (hU : HasFDerivAt U U' φ) (hQ : HasFDerivAt Q L (α, φ)) :
    HasDerivAt (fun d => lagQ β 1 α H w (U (Function.update φ I d)) (Q (α, Function.update φ I d)))
      (-Real.exp (3 * α) * U' (Pi.single I 1) - L (0, Pi.single I 1)) (φ I) := by
  have hupd := hasDerivAt_update φ I (φ I)
  have hU' : HasFDerivAt U U' (Function.update φ I (φ I)) := by
    rwa [Function.update_eq_self]
  have hQ' : HasFDerivAt Q L ((fun d => (α, Function.update φ I d)) (φ I)) := by
    simpa [Function.update_eq_self] using hQ
  have hUc := hU'.comp_hasDerivAt (φ I) hupd
  have hQc := hQ'.comp_hasDerivAt (φ I) ((hasDerivAt_const (φ I) α).prodMk hupd)
  have h := ((hUc.const_mul (1 * Real.exp (3 * α))).const_sub
    (Real.exp (3 * α) / (2 * β * 1) * (-H ^ 2 + kin w))).sub (hQc.const_mul 1)
  unfold lagQ
  convert h using 1
  ring

/-- **Feldgleichungen.** Die Euler-Lagrange-Gleichung in `φ^I` ist äquivalent zu
`v̇_I = -3Hv_I - β𝒰_{,I} - βe^{-3α}Q_{M,φ^I}`. -/
theorem field_equation (β α H vI dv Up Qp : ℝ) (hβ : β ≠ 0) :
    (Real.exp (3 * α) / β * (dv + 3 * H * vI) = -Real.exp (3 * α) * Up - Qp)
      ↔ dv = -3 * H * vI - β * Up - β * (Real.exp (-3 * α) * Qp) := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  rw [exp_neg3]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination h
  · intro h
    field_simp
    field_simp at h
    linear_combination h

/-! Dichten, Drücke und Friedmann-Form (Abschnitt 10.2) -/

/-- Feldenergiedichte `ρ_F = K_v/(2β) + 𝒰`. -/
def rhoF (β : ℝ) (v : Fin n → ℝ) (Uc : ℝ) : ℝ := kin v / (2 * β) + Uc
/-- Felddruck `p_F = K_v/(2β) - 𝒰`. -/
def pF (β : ℝ) (v : Fin n → ℝ) (Uc : ℝ) : ℝ := kin v / (2 * β) - Uc
/-- Quantendichte `ρ_Q = Q_c = e^{-3α}Q_M`. -/
def rhoQ (α Q : ℝ) : ℝ := Real.exp (-3 * α) * Q
/-- Quantendruck `p_Q = -(e^{-3α}/3)Q_{M,α}`. -/
def pQ (α Qa : ℝ) : ℝ := -(Real.exp (-3 * α) / 3) * Qa

/-- **Kontrolle des Constraint.** `2β(ρ_F + ρ_Q) = K_v + 2β𝒰 + 2βQ_c`, also ist `E = 0`
äquivalent zur Friedmann-Gleichung `H^2 = 2βρ_tot`. -/
theorem friedmann (β α H : ℝ) (v : Fin n → ℝ) (Uc Q : ℝ) (hβ : β ≠ 0) :
    2 * β * (rhoF β v Uc + rhoQ α Q)
        = kin v + 2 * β * Uc + 2 * β * (Real.exp (-3 * α) * Q) ∧
    (zwangE β α H v Uc Q = 0 ↔ H ^ 2 = 2 * β * (rhoF β v Uc + rhoQ α Q)) := by
  have e : 2 * β * (rhoF β v Uc + rhoQ α Q)
      = kin v + 2 * β * Uc + 2 * β * (Real.exp (-3 * α) * Q) := by
    unfold rhoF rhoQ
    field_simp
  refine ⟨e, ?_⟩
  rw [e]
  unfold zwangE
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- `ρ_tot + p_tot = K_v/β + Q_c - (e^{-3α}/3)Q_{M,α}`. -/
theorem rho_plus_p (β α : ℝ) (v : Fin n → ℝ) (Uc Q Qa : ℝ) (hβ : β ≠ 0) :
    rhoF β v Uc + rhoQ α Q + pF β v Uc + pQ α Qa
      = kin v / β + Real.exp (-3 * α) * Q - Real.exp (-3 * α) / 3 * Qa := by
  unfold rhoF rhoQ pF pQ
  field_simp
  ring

/-- **Reduzierte Raychaudhuri-Gleichung.** Aus `E = 0` und der geometrischen Gleichung
folgt `Ḣ = -3β(ρ_tot + p_tot)`; die Potentialbeiträge `±3β𝒰` heben sich weg. -/
theorem raychaudhuri (β α H : ℝ) (v : Fin n → ℝ) (Uc Q Qa dH : ℝ) (hβ : β ≠ 0)
    (hc : zwangE β α H v Uc Q = 0)
    (hg : 2 * dH = -3 * H ^ 2 - 3 * kin v + 6 * β * Uc + 2 * β * (Real.exp (-3 * α) * Qa)) :
    dH = -3 * β * (rhoF β v Uc + rhoQ α Q + pF β v Uc + pQ α Qa) := by
  rw [rho_plus_p β α v Uc Q Qa hβ]
  unfold zwangE at hc
  have hb : β * (kin v / β) = kin v := mul_div_cancel₀ _ hβ
  linear_combination hg / 2 - 3 / 2 * hc + 3 * hb

/-- Ohne Constraint gilt die Raychaudhuri-Form nicht: für `n = 1`, `β = 1`, `H = 1` und
alle übrigen Größen null erfüllt `Ḣ = -3/2` die geometrische Gleichung, aber
`-3β(ρ_tot + p_tot) = 0`, und `E = 1 ≠ 0`. -/
theorem raychaudhuri_needs_constraint :
    2 * (-3 / 2 : ℝ) = -3 * 1 ^ 2 - 3 * kin (0 : Fin 1 → ℝ) + 6 * 1 * 0
        + 2 * 1 * (Real.exp (-3 * 0) * 0) ∧
    (-3 / 2 : ℝ) ≠ -3 * 1 * (rhoF 1 (0 : Fin 1 → ℝ) 0 + rhoQ 0 0 + pF 1 (0 : Fin 1 → ℝ) 0 + pQ 0 0) ∧
    zwangE 1 0 1 (0 : Fin 1 → ℝ) 0 0 = 1 := by
  simp [kin, rhoF, rhoQ, pF, pQ, zwangE]
  norm_num

end

end RueckwirkungsWirkungN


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
