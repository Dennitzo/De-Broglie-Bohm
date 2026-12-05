import Lean
import Mathlib
/-
Beweis: Rückwirkungs-Wirkung, Friedmann-Gleichungen mit Quantenquelle und Austauschbilanz im Potentialmodell
Kapitel: 8
Baut auf: GeometrieFeld/FLRW/PotentialConstraint; GeometrieFeld/FLRW/UnifiedWard
Aussage: Für L_Q = (e^{3α}/(2βN))(-α̇^2 + φ̇^2) - Ne^{3α}𝒰 - NQ_M mit β ≠ 0 gilt die Legendre-Identität p_Aq̇^A - N(𝒞 + Q_M) = L_Q; bei N = 1 ist ∂L_Q/∂N = 0 äquivalent zu H^2 = v^2 + 2β𝒰 + 2βe^{-3α}Q_M, es gilt d/dt(∂L_Q/∂α̇) = -(e^{3α}/β)(Ḣ + 3H^2) und ∂L_Q/∂α = (3e^{3α}/(2β))(-H^2 + v^2) - 3e^{3α}𝒰 - ∂_αQ_M, die α-Gleichung ist äquivalent zu Ḣ + 3H^2 = (3/2)(H^2 - v^2) + 3β𝒰 + βe^{-3α}∂_αQ_M und die φ-Gleichung zu v̇ + 3Hv = -β∂_φ𝒰 - βe^{-3α}∂_φQ_M; für Q_M = 0, v = 0, konstantes 𝒰 = Λ/κ > 0 und κ = 6β > 0 ist H = √(2β𝒰) = √(Λ/3) mit Ḣ = 0 eine Lösung von Constraint und α-Gleichung; mit ρ_F = v^2/(2β) + 𝒰, p_F = v^2/(2β) - 𝒰, ρ_Q = e^{-3α}Q_M, p_Q = -(e^{-3α}/3)∂_αQ_M ist der Constraint H^2 = 2βρ_tot, aus Constraint und α-Gleichung folgt Ḣ = -3β(ρ_tot + p_tot), und entlang einer Lösung der φ-Gleichung gelten ρ̇_F + 3H(ρ_F + p_F) = -e^{-3α}φ̇∂_φQ_M, ρ̇_Q + 3H(ρ_Q + p_Q) = +e^{-3α}φ̇∂_φQ_M und die exakte Erhaltung der Summe.
-/



/-!
Rückwirkung und Austauschbilanz im Potentialmodell (Abschnitt 8.3)

`H` bezeichnet hier `α̇`, `v` bezeichnet `φ̇`; `Uc` ist der Wert von `𝒰`, `Q` der Wert
von `Q_M`. Das Quantenpotential ist eine fest vorgegebene Funktion `Q_M(α, φ)` mit
Fréchet-Ableitung `L`; seine partiellen Ableitungen sind `L(1,0)` und `L(0,1)`.
-/

namespace PotentialRueckwirkung

noncomputable section

lemma exp_neg3 (α : ℝ) : Real.exp (-3 * α) = (Real.exp (3 * α))⁻¹ := by
  rw [← Real.exp_neg]
  ring_nf

/-- Die quantenkorrigierte Lagrange-Funktion `L_Q = L_cl - NQ_M`. -/
def lagQ (β N α dα dφ Uc Q : ℝ) : ℝ :=
  Real.exp (3 * α) / (2 * β * N) * (-dα ^ 2 + dφ ^ 2) - N * Real.exp (3 * α) * Uc - N * Q

/-- Die klassische Zwangsfunktion `𝒞` (wie in Kapitel 7). -/
def constraintC (β α pα pφ Uc : ℝ) : ℝ :=
  β * Real.exp (-3 * α) / 2 * (-pα ^ 2 + pφ ^ 2) + Real.exp (3 * α) * Uc

/-- **Legendre-Identität.** Mit den Legendre-Geschwindigkeiten ist
`p_αα̇ + p_φφ̇ - N(𝒞 + Q_M) = L_Q`. -/
theorem legendre_quantum (β N α pα pφ Uc Q : ℝ) (hN : N ≠ 0) :
    pα * (-β * N * Real.exp (-3 * α) * pα) + pφ * (β * N * Real.exp (-3 * α) * pφ)
        - N * (constraintC β α pα pφ Uc + Q)
      = lagQ β N α (-β * N * Real.exp (-3 * α) * pα) (β * N * Real.exp (-3 * α) * pφ) Uc Q := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  unfold lagQ constraintC
  rw [exp_neg3]
  field_simp
  ring

/-- **Lapse-Ableitung.** `∂L_Q/∂N = -(e^{3α}/(2βN^2))(-α̇^2 + φ̇^2) - e^{3α}𝒰 - Q_M`. -/
theorem lapse_derivative (β N α dα dφ Uc Q : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => lagQ β n α dα dφ Uc Q)
      (-(Real.exp (3 * α) / (2 * β * N ^ 2)) * (-dα ^ 2 + dφ ^ 2) - Real.exp (3 * α) * Uc - Q) N := by
  have hinv : HasDerivAt (fun n : ℝ => 1 / n) (-1 / N ^ 2) N := by
    convert (hasDerivAt_const N (1:ℝ)).div (hasDerivAt_id N) hN using 1
    simp
  have h := ((hinv.const_mul (Real.exp (3 * α) / (2 * β) * (-dα ^ 2 + dφ ^ 2))).sub
    ((hasDerivAt_id N).mul_const (Real.exp (3 * α) * Uc))).sub ((hasDerivAt_id N).mul_const Q)
  unfold lagQ
  convert h using 1
  · funext n
    simp only [id, Pi.sub_apply]
    ring
  · ring

/-- **Constraint aus der Lapse-Variation.** Bei `N = 1` ist `∂L_Q/∂N = 0` äquivalent zu
`H^2 = v^2 + 2β𝒰 + 2βe^{-3α}Q_M`. -/
theorem constraint_from_lapse (β α H v Uc Q : ℝ) (hβ : β ≠ 0) :
    (-(Real.exp (3 * α) / (2 * β * 1 ^ 2)) * (-H ^ 2 + v ^ 2) - Real.exp (3 * α) * Uc - Q = 0)
      ↔ H ^ 2 = v ^ 2 + 2 * β * Uc + 2 * β * Real.exp (-3 * α) * Q := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  have key : -(Real.exp (3 * α) / (2 * β * 1 ^ 2)) * (-H ^ 2 + v ^ 2) - Real.exp (3 * α) * Uc - Q
      = -(Real.exp (3 * α) / (2 * β))
        * (v ^ 2 + 2 * β * Uc + 2 * β * Real.exp (-3 * α) * Q - H ^ 2) := by
    rw [exp_neg3]
    field_simp
    ring
  have hne : -(Real.exp (3 * α) / (2 * β)) ≠ 0 := by
    have : Real.exp (3 * α) / (2 * β) ≠ 0 := by positivity
    exact neg_ne_zero.mpr this
  rw [key]
  constructor
  · intro h
    have h' := (mul_eq_zero.mp h).resolve_left hne
    linarith
  · intro h
    rw [h]
    ring

/-- **Zeitableitung des α-Impulses bei `N = 1`.** `∂L_Q/∂α̇ = -(e^{3α}/β)H` hat die
Zeitableitung `-(e^{3α}/β)(Ḣ + 3H^2)`. -/
theorem momentum_alpha_time (β : ℝ) (α H : ℝ → ℝ) (t dH : ℝ)
    (hα : HasDerivAt α (H t) t) (hH : HasDerivAt H dH t) :
    HasDerivAt (fun s => -(Real.exp (3 * α s) / β) * H s)
      (-(Real.exp (3 * α t) / β) * (dH + 3 * H t ^ 2)) t := by
  have he := ((hα.const_mul 3).exp.div_const β).neg.mul hH
  convert he using 1
  simp only [Pi.neg_apply]
  ring

/-- `∂L_Q/∂α̇` bei `N = 1`. -/
theorem momentum_alpha (β α H v Uc Q : ℝ) :
    HasDerivAt (fun d => lagQ β 1 α d v Uc Q) (-(Real.exp (3 * α) / β) * H) H := by
  have h := ((((hasDerivAt_id H).pow 2).neg.add_const (v ^ 2)).const_mul
    (Real.exp (3 * α) / (2 * β * 1))).sub_const (1 * Real.exp (3 * α) * Uc)
  convert h.sub_const (1 * Q) using 1
  simp only [id]
  push_cast
  ring

/-- `∂L_Q/∂α = (3e^{3α}/(2β))(-H^2 + v^2) - 3e^{3α}𝒰 - ∂_αQ_M` bei `N = 1`, wobei `Qf` die
Funktion `α ↦ Q_M(α, φ)` bei festem `φ` ist. -/
theorem dL_dalpha (β α H v Uc Qa : ℝ) (Qf : ℝ → ℝ) (hQ : HasDerivAt Qf Qa α) :
    HasDerivAt (fun y => lagQ β 1 y H v Uc (Qf y))
      (3 * Real.exp (3 * α) / (2 * β) * (-H ^ 2 + v ^ 2) - 3 * Real.exp (3 * α) * Uc - Qa) α := by
  have he : HasDerivAt (fun y => Real.exp (3 * y)) (Real.exp (3 * α) * 3) α :=
    ((hasDerivAt_id α).const_mul 3).exp.congr_deriv (by simp)
  have h := (((he.div_const (2 * β * 1)).mul_const (-H ^ 2 + v ^ 2)).sub
    ((he.const_mul 1).mul_const Uc)).sub (hQ.const_mul 1)
  unfold lagQ
  convert h using 1
  ring

/-- **Geometrische Gleichung.** Die Euler-Lagrange-Gleichung in α ist äquivalent zu
`Ḣ + 3H^2 = (3/2)(H^2 - v^2) + 3β𝒰 + βe^{-3α}∂_αQ_M`. -/
theorem geometric_equation (β α H v Uc Qa dH : ℝ) (hβ : β ≠ 0) :
    (-(Real.exp (3 * α) / β) * (dH + 3 * H ^ 2)
        = 3 * Real.exp (3 * α) / (2 * β) * (-H ^ 2 + v ^ 2) - 3 * Real.exp (3 * α) * Uc - Qa)
      ↔ dH + 3 * H ^ 2 = 3 / 2 * (H ^ 2 - v ^ 2) + 3 * β * Uc + β * Real.exp (-3 * α) * Qa := by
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

/-- Zeitableitung des φ-Impulses `(e^{3α}/β)v` bei `N = 1`. -/
theorem momentum_phi_time (β : ℝ) (α v : ℝ → ℝ) (t dv : ℝ)
    (hα : HasDerivAt α (H) t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => Real.exp (3 * α s) / β * v s)
      (Real.exp (3 * α t) / β * (dv + 3 * H * v t)) t := by
  have he := ((hα.const_mul 3).exp.div_const β).mul hv
  convert he using 1
  ring

/-- `∂L_Q/∂φ = -e^{3α}∂_φ𝒰 - ∂_φQ_M` bei `N = 1`. -/
theorem dL_dphi (β α H v Up Qp φ : ℝ) (Uf Qf : ℝ → ℝ)
    (hU : HasDerivAt Uf Up φ) (hQ : HasDerivAt Qf Qp φ) :
    HasDerivAt (fun y => lagQ β 1 α H v (Uf y) (Qf y))
      (-Real.exp (3 * α) * Up - Qp) φ := by
  have h := ((hU.const_mul (1 * Real.exp (3 * α))).const_sub
    (Real.exp (3 * α) / (2 * β * 1) * (-H ^ 2 + v ^ 2))).sub (hQ.const_mul 1)
  unfold lagQ
  convert h using 1
  ring

/-- **Feldgleichung.** Die Euler-Lagrange-Gleichung in φ ist äquivalent zu
`v̇ + 3Hv = -β∂_φ𝒰 - βe^{-3α}∂_φQ_M`. -/
theorem field_equation (β α H v dv Up Qp : ℝ) (hβ : β ≠ 0) :
    (Real.exp (3 * α) / β * (dv + 3 * H * v) = -Real.exp (3 * α) * Up - Qp)
      ↔ dv + 3 * H * v = -β * Up - β * Real.exp (-3 * α) * Qp := by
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

/-- **De-Sitter-Anschluss.** Für `Q_M = 0`, `v = 0`, `𝒰 = Λ/κ` mit `κ = 6β`, `β > 0`,
`Λ > 0` ist `H = √(2β𝒰) = √(Λ/3)`, und mit `Ḣ = 0` sind Constraint und geometrische
Gleichung gleichzeitig erfüllt. -/
theorem de_sitter (β Λ κ α : ℝ) (hβ : 0 < β) (hκ : κ = 6 * β) (hΛ : 0 < Λ) :
    Real.sqrt (2 * β * (Λ / κ)) = Real.sqrt (Λ / 3) ∧
    Real.sqrt (2 * β * (Λ / κ)) ^ 2
        = 0 ^ 2 + 2 * β * (Λ / κ) + 2 * β * Real.exp (-3 * α) * 0 ∧
    0 + 3 * Real.sqrt (2 * β * (Λ / κ)) ^ 2
        = 3 / 2 * (Real.sqrt (2 * β * (Λ / κ)) ^ 2 - 0 ^ 2) + 3 * β * (Λ / κ)
          + β * Real.exp (-3 * α) * 0 := by
  have hpos : 0 ≤ 2 * β * (Λ / κ) := by
    rw [hκ]
    positivity
  have hsq := Real.sq_sqrt hpos
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    rw [hκ]
    field_simp
    ring
  · rw [hsq]
    ring
  · rw [hsq]
    ring

/-- Feldenergiedichte `ρ_F = v^2/(2β) + 𝒰`. -/
def rhoF (β v Uc : ℝ) : ℝ := v ^ 2 / (2 * β) + Uc
/-- Felddruck `p_F = v^2/(2β) - 𝒰`. -/
def pF (β v Uc : ℝ) : ℝ := v ^ 2 / (2 * β) - Uc
/-- Quantendichte `ρ_Q = e^{-3α}Q_M`. -/
def rhoQ (α Q : ℝ) : ℝ := Real.exp (-3 * α) * Q
/-- Quantendruck `p_Q = -(e^{-3α}/3)∂_αQ_M`. -/
def pQ (α Qa : ℝ) : ℝ := -(Real.exp (-3 * α) / 3) * Qa

/-- **Friedmann-Gleichung.** Der Constraint ist `H^2 = 2βρ_tot`. -/
theorem friedmann (β α H v Uc Q : ℝ) (hβ : β ≠ 0) :
    H ^ 2 = v ^ 2 + 2 * β * Uc + 2 * β * Real.exp (-3 * α) * Q
      ↔ H ^ 2 = 2 * β * (rhoF β v Uc + rhoQ α Q) := by
  have e : 2 * β * (rhoF β v Uc + rhoQ α Q)
      = v ^ 2 + 2 * β * Uc + 2 * β * Real.exp (-3 * α) * Q := by
    unfold rhoF rhoQ
    field_simp
  rw [e]

/-- **Raychaudhuri-Gleichung.** Aus Constraint und geometrischer Gleichung folgt
`Ḣ = -3β(ρ_tot + p_tot)`. -/
theorem raychaudhuri (β α H v Uc Q Qa dH : ℝ) (hβ : β ≠ 0)
    (hc : H ^ 2 = v ^ 2 + 2 * β * Uc + 2 * β * Real.exp (-3 * α) * Q)
    (hg : dH + 3 * H ^ 2 = 3 / 2 * (H ^ 2 - v ^ 2) + 3 * β * Uc + β * Real.exp (-3 * α) * Qa) :
    dH = -3 * β * (rhoF β v Uc + rhoQ α Q + pF β v Uc + pQ α Qa) := by
  have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  unfold rhoF rhoQ pF pQ
  rw [div_eq_mul_inv (v ^ 2) (2 * β), mul_inv]
  linear_combination hg - 3 / 2 * hc + 3 * v ^ 2 * hb

/-- Ohne Constraint gilt die Raychaudhuri-Form nicht: Für `β = 1`, `H = 1`, alle übrigen
Größen null erfüllt `Ḣ = -3/2` die geometrische Gleichung, aber `-3β(ρ + p) = 0`. -/
theorem raychaudhuri_needs_constraint :
    (-3 / 2 : ℝ) + 3 * 1 ^ 2 = 3 / 2 * (1 ^ 2 - 0 ^ 2) + 3 * 1 * 0 + 1 * Real.exp (-3 * 0) * 0 ∧
    (-3 / 2 : ℝ) ≠ -3 * 1 * (rhoF 1 0 0 + rhoQ 0 0 + pF 1 0 0 + pQ 0 0) := by
  unfold rhoF rhoQ pF pQ
  norm_num

/-- Kettenregel für `Q_M(α(t), φ(t))`. -/
theorem quantum_chain (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (a p : ℝ → ℝ) (t H v : ℝ)
    (ha : HasDerivAt a H t) (hp : HasDerivAt p v t) (hQ : HasFDerivAt Q L (a t, p t)) :
    HasDerivAt (fun s => Q (a s, p s)) (H * L (1, 0) + v * L (0, 1)) t := by
  have h := hQ.comp_hasDerivAt t (ha.prodMk hp)
  convert h using 1
  have : ((H, v) : ℝ × ℝ) = H • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Feldbilanz.** Entlang einer Lösung der Feldgleichung ist
`ρ̇_F + 3H(ρ_F + p_F) = -e^{-3α}φ̇∂_φQ_M`. -/
theorem field_balance (β : ℝ) (hβ : β ≠ 0) (U : ℝ → ℝ) (α φ v : ℝ → ℝ) (t H dv Up Qp : ℝ)
    (hφ : HasDerivAt φ (v t) t) (hv : HasDerivAt v dv t) (hU : HasDerivAt U Up (φ t))
    (hfe : dv + 3 * H * v t = -β * Up - β * Real.exp (-3 * α t) * Qp) :
    HasDerivAt (fun s => rhoF β (v s) (U (φ s)))
      (-3 * H * (rhoF β (v t) (U (φ t)) + pF β (v t) (U (φ t)))
        - Real.exp (-3 * α t) * v t * Qp) t := by
  have h := ((hv.pow 2).div_const (2 * β)).add (hU.comp t hφ)
  unfold rhoF pF
  convert h using 1
  have hdv : dv = -3 * H * v t - β * Up - β * Real.exp (-3 * α t) * Qp := by linarith
  rw [hdv]
  field_simp
  ring

/-- **Quantenbilanz.** Mit `α̇ = H` und der Kettenregel für `Q_M` ist
`ρ̇_Q + 3H(ρ_Q + p_Q) = +e^{-3α}φ̇∂_φQ_M`. -/
theorem quantum_balance (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (α φ v : ℝ → ℝ) (t H : ℝ)
    (hα : HasDerivAt α H t) (hφ : HasDerivAt φ (v t) t) (hQ : HasFDerivAt Q L (α t, φ t)) :
    HasDerivAt (fun s => rhoQ (α s) (Q (α s, φ s)))
      (-3 * H * (rhoQ (α t) (Q (α t, φ t)) + pQ (α t) (L (1, 0)))
        + Real.exp (-3 * α t) * v t * L (0, 1)) t := by
  have he : HasDerivAt (fun s => Real.exp (-3 * α s)) (Real.exp (-3 * α t) * (-3 * H)) t :=
    (hα.const_mul (-3)).exp
  have h := he.mul (quantum_chain Q L α φ t H (v t) hα hφ hQ)
  unfold rhoQ pQ
  convert h using 1
  ring

/-- **Austauschbilanz.** Die Austauschterme heben sich: die Summe `ρ_tot` erfüllt
`ρ̇_tot + 3H(ρ_tot + p_tot) = 0`. -/
theorem total_balance (β : ℝ) (hβ : β ≠ 0) (U : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (α φ v : ℝ → ℝ) (t H dv Up : ℝ)
    (hα : HasDerivAt α H t) (hφ : HasDerivAt φ (v t) t) (hv : HasDerivAt v dv t)
    (hU : HasDerivAt U Up (φ t)) (hQ : HasFDerivAt Q L (α t, φ t))
    (hfe : dv + 3 * H * v t = -β * Up - β * Real.exp (-3 * α t) * L (0, 1)) :
    HasDerivAt (fun s => rhoF β (v s) (U (φ s)) + rhoQ (α s) (Q (α s, φ s)))
      (-3 * H * (rhoF β (v t) (U (φ t)) + rhoQ (α t) (Q (α t, φ t))
        + pF β (v t) (U (φ t)) + pQ (α t) (L (1, 0)))) t := by
  have h := (field_balance β hβ U α φ v t H dv Up (L (0, 1)) hφ hv hU hfe).add
    (quantum_balance Q L α φ v t H hα hφ hQ)
  convert h using 1
  ring

end

end PotentialRueckwirkung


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
