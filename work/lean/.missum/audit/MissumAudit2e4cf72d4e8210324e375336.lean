import Lean
import Mathlib
/-
Beweis: Austauschbilanz und Divergenzfreiheit der Einzelkonfigurationsquelle für n Felder entlang einer Trajektorie
Kapitel: 10
Baut auf: NFelder/ExchangeBalanceCore; NFelder/Rueckwirkung/RueckwirkungsWirkungN; GeometrieFeld/FLRW/PotentialRueckwirkung
Aussage: Sind α(t) und φ^I(t) (I = 1,…,n) differenzierbar mit α̇ = H, φ̇^I = v_I, sind die v_I differenzierbar, ist 𝒰 an φ(t) und Q_M an (α(t), φ(t)) Fréchet-differenzierbar und gelten die n Feldgleichungen v̇_I = -3Hv_I - β𝒰_{,I} - βe^{-3α}Q_{M,φ^I} mit β ≠ 0, so gelten die Kettenregeln d𝒰/dt = Σ_I𝒰_{,I}v_I und dQ_c/dt = -3HQ_c + e^{-3α}(Q_{M,α}H + Σ_IQ_{M,φ^I}v_I) für Q_c = e^{-3α}Q_M, die aggregierte Feldgleichung K̇_v = -6HK_v - 2βΣ_I𝒰_{,I}v_I - 2βe^{-3α}Σ_IQ_{M,φ^I}v_I, die Bilanzen ρ̇_F + 3H(ρ_F + p_F) = -e^{-3α}Σ_Iv_IQ_{M,φ^I} und ρ̇_Q + 3H(ρ_Q + p_Q) = +e^{-3α}Σ_Iv_IQ_{M,φ^I} und die Divergenzfreiheit d/dt(ρ_F + ρ_Q) + 3H(ρ_F + p_F + ρ_Q + p_Q) = 0 für jedes n; für n = 1 reduziert sich der Austauschterm auf e^{-3α}vQ_{M,φ} und K_v auf v^2.
-/



/-!
Verallgemeinerte Austauschbilanz entlang einer Trajektorie (Abschnitte 10.3 und 10.4)

Anders als der rein algebraische Kern in `NFelder/ExchangeBalanceCore` werden hier die
Totalableitungen selbst bewiesen: die mehrdimensionale Kettenregel für `𝒰(φ(t))` und
`e^{-3α(t)}Q_M(α(t), φ(t))` (Fréchet-Ableitung, Zerlegung nach den Basisvektoren
`Pi.single I 1`) und die Summenregel für `K_v = Σ_I v_I^2`. Die partiellen Ableitungen
sind `𝒰_{,I} = U'(e_I)`, `Q_{M,α} = L(1, 0)` und `Q_{M,φ^I} = L(0, e_I)`.

Abgrenzung: Der Satz gilt punktweise entlang einer gegebenen, hinreichend glatten
Trajektorie, die die Feldgleichungen erfüllt; Existenz, Eindeutigkeit und Regularität
bei `a → 0` sind nicht Gegenstand. Die geometrische Gleichung wird für die Bilanz nicht
benötigt. Es handelt sich um die reduzierte Minisuperspace-Bilanz, keinen kovarianten
Vierer-Stress-Tensor.
-/

namespace AustauschbilanzN

open Finset

noncomputable section

variable {n : ℕ}

/-- Kinetisches Aggregat `K_v = Σ_I v_I^2`. -/
def kin (w : Fin n → ℝ) : ℝ := ∑ I, w I ^ 2

/-- Feldenergiedichte `ρ_F = K_v/(2β) + 𝒰`. -/
def rhoF (β : ℝ) (v : Fin n → ℝ) (Uc : ℝ) : ℝ := kin v / (2 * β) + Uc
/-- Felddruck `p_F = K_v/(2β) - 𝒰`. -/
def pF (β : ℝ) (v : Fin n → ℝ) (Uc : ℝ) : ℝ := kin v / (2 * β) - Uc
/-- Quantendichte `ρ_Q = Q_c = e^{-3α}Q_M`. -/
def rhoQ (α Q : ℝ) : ℝ := Real.exp (-3 * α) * Q
/-- Quantendruck `p_Q = -(e^{-3α}/3)Q_{M,α}`. -/
def pQ (α Qa : ℝ) : ℝ := -(Real.exp (-3 * α) / 3) * Qa

/-- Zerlegung einer linearen Abbildung auf `ℝ^n` nach den Basisvektoren:
`L(w) = Σ_I w_I L(e_I)`. -/
theorem clm_expand (L : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    L w = ∑ I, w I * L (Pi.single I 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [show (Pi.single I (w I) : Fin n → ℝ) = w I • Pi.single I 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- **Kettenregel für das Potential.** `d/dt 𝒰(φ(t)) = Σ_I 𝒰_{,I} v_I`. -/
theorem potential_chain (U : (Fin n → ℝ) → ℝ) (U' : (Fin n → ℝ) →L[ℝ] ℝ)
    (φ : ℝ → Fin n → ℝ) (w : Fin n → ℝ) (t : ℝ)
    (hφ : ∀ I, HasDerivAt (fun s => φ s I) (w I) t) (hU : HasFDerivAt U U' (φ t)) :
    HasDerivAt (fun s => U (φ s)) (∑ I, U' (Pi.single I 1) * w I) t := by
  have h := hU.comp_hasDerivAt t (hasDerivAt_pi.mpr hφ)
  rw [clm_expand] at h
  convert h using 1
  exact sum_congr rfl (fun I _ => by ring)

/-- **Kettenregel für das Quantenpotential.**
`d/dt Q_M(α(t), φ(t)) = Q_{M,α}H + Σ_I Q_{M,φ^I}v_I`. -/
theorem quantum_chain (Q : ℝ × (Fin n → ℝ) → ℝ) (L : ℝ × (Fin n → ℝ) →L[ℝ] ℝ)
    (α : ℝ → ℝ) (φ : ℝ → Fin n → ℝ) (H : ℝ) (w : Fin n → ℝ) (t : ℝ)
    (hα : HasDerivAt α H t) (hφ : ∀ I, HasDerivAt (fun s => φ s I) (w I) t)
    (hQ : HasFDerivAt Q L (α t, φ t)) :
    HasDerivAt (fun s => Q (α s, φ s)) (L (1, 0) * H + ∑ I, L (0, Pi.single I 1) * w I) t := by
  have h := hQ.comp_hasDerivAt t (hα.prodMk (hasDerivAt_pi.mpr hφ))
  convert h using 1
  have hsplit : ((H, w) : ℝ × (Fin n → ℝ)) = H • ((1 : ℝ), (0 : Fin n → ℝ)) + (0, w) := by
    ext <;> simp
  have hw : L (0, w) = ∑ I, L (0, Pi.single I 1) * w I := by
    have := clm_expand (L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
    rw [this]
    exact sum_congr rfl (fun I _ => by ring)
  rw [hsplit, map_add, map_smul, smul_eq_mul, hw]
  ring

/-- **Totalableitung des gewichteten Quantenterms.**
`dQ_c/dt = -3HQ_c + e^{-3α}(Q_{M,α}H + Σ_I Q_{M,φ^I}v_I)`. -/
theorem qc_chain (Q : ℝ × (Fin n → ℝ) → ℝ) (L : ℝ × (Fin n → ℝ) →L[ℝ] ℝ)
    (α : ℝ → ℝ) (φ : ℝ → Fin n → ℝ) (H : ℝ) (w : Fin n → ℝ) (t : ℝ)
    (hα : HasDerivAt α H t) (hφ : ∀ I, HasDerivAt (fun s => φ s I) (w I) t)
    (hQ : HasFDerivAt Q L (α t, φ t)) :
    HasDerivAt (fun s => rhoQ (α s) (Q (α s, φ s)))
      (-3 * H * rhoQ (α t) (Q (α t, φ t))
        + Real.exp (-3 * α t) * (L (1, 0) * H + ∑ I, L (0, Pi.single I 1) * w I)) t := by
  have he : HasDerivAt (fun s => Real.exp (-3 * α s)) (Real.exp (-3 * α t) * (-3 * H)) t :=
    (hα.const_mul (-3)).exp
  have h := he.mul (quantum_chain Q L α φ H w t hα hφ hQ)
  unfold rhoQ
  convert h using 1
  ring

/-- Summenregel: `K̇_v = Σ_I 2v_Iv̇_I`. -/
theorem kin_hasDerivAt (v : ℝ → Fin n → ℝ) (dv : Fin n → ℝ) (t : ℝ)
    (hv : ∀ I, HasDerivAt (fun s => v s I) (dv I) t) :
    HasDerivAt (fun s => kin (v s)) (∑ I, 2 * v t I * dv I) t := by
  have h : ∀ I ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun s => v s I ^ 2) (2 * v t I * dv I) t := by
    intro I _
    convert (hv I).pow 2 using 1
    ring
  have hs := HasDerivAt.sum h
  convert hs using 1
  funext s
  simp [kin, Finset.sum_apply]

/-- **Aggregierte Feldgleichung.** Aus den `n` Feldgleichungen folgt
`Σ_I 2v_Iv̇_I = -6HK_v - 2βΣ_I𝒰_{,I}v_I - 2βe^{-3α}Σ_IQ_{M,φ^I}v_I`. -/
theorem aggregate_field_equation (β H e : ℝ) (v dv Up Qp : Fin n → ℝ)
    (hfe : ∀ I, dv I = -3 * H * v I - β * Up I - β * (e * Qp I)) :
    ∑ I, 2 * v I * dv I
      = -6 * H * kin v - 2 * β * ∑ I, Up I * v I - 2 * β * (e * ∑ I, Qp I * v I) := by
  unfold kin
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun I _ => by rw [hfe I]; ring)

/-- Hypothesensatz einer Trajektorie an der Stelle `t`: `α̇ = H`, `φ̇^I = v_I`,
Differenzierbarkeit von `v`, Fréchet-Differenzierbarkeit von `𝒰` und `Q_M`, und die
`n` Feldgleichungen `v̇_I = -3Hv_I - β𝒰_{,I} - βe^{-3α}Q_{M,φ^I}`. -/
structure Traj (β : ℝ) (U : (Fin n → ℝ) → ℝ) (U' : (Fin n → ℝ) →L[ℝ] ℝ)
    (Q : ℝ × (Fin n → ℝ) → ℝ) (L : ℝ × (Fin n → ℝ) →L[ℝ] ℝ)
    (α : ℝ → ℝ) (φ v : ℝ → Fin n → ℝ) (H : ℝ) (dv : Fin n → ℝ) (t : ℝ) : Prop where
  hα : HasDerivAt α H t
  hφ : ∀ I, HasDerivAt (fun s => φ s I) (v t I) t
  hv : ∀ I, HasDerivAt (fun s => v s I) (dv I) t
  hU : HasFDerivAt U U' (φ t)
  hQ : HasFDerivAt Q L (α t, φ t)
  hfe : ∀ I, dv I = -3 * H * v t I - β * U' (Pi.single I 1)
    - β * (Real.exp (-3 * α t) * L (0, Pi.single I 1))

variable {β : ℝ} {U : (Fin n → ℝ) → ℝ} {U' : (Fin n → ℝ) →L[ℝ] ℝ}
  {Q : ℝ × (Fin n → ℝ) → ℝ} {L : ℝ × (Fin n → ℝ) →L[ℝ] ℝ}
  {α : ℝ → ℝ} {φ v : ℝ → Fin n → ℝ} {H : ℝ} {dv : Fin n → ℝ} {t : ℝ}

/-- Totalableitung von `K_v` entlang der Trajektorie:
`K̇_v = -6HK_v - 2βΣ_I𝒰_{,I}v_I - 2βe^{-3α}Σ_IQ_{M,φ^I}v_I`. -/
theorem kin_along (T : Traj β U U' Q L α φ v H dv t) :
    HasDerivAt (fun s => kin (v s))
      (-6 * H * kin (v t) - 2 * β * ∑ I, U' (Pi.single I 1) * v t I
        - 2 * β * (Real.exp (-3 * α t) * ∑ I, L (0, Pi.single I 1) * v t I)) t := by
  have h := kin_hasDerivAt v dv t T.hv
  rw [aggregate_field_equation β H (Real.exp (-3 * α t)) (v t) dv
    (fun I => U' (Pi.single I 1)) (fun I => L (0, Pi.single I 1)) T.hfe] at h
  exact h

/-- **Feldbilanz (erste Box).**
`ρ̇_F + 3H(ρ_F + p_F) = -e^{-3α}Σ_I v_I Q_{M,φ^I}`. -/
theorem field_balance (hβ : β ≠ 0) (T : Traj β U U' Q L α φ v H dv t) :
    HasDerivAt (fun s => rhoF β (v s) (U (φ s)))
      (-3 * H * (rhoF β (v t) (U (φ t)) + pF β (v t) (U (φ t)))
        - Real.exp (-3 * α t) * ∑ I, v t I * L (0, Pi.single I 1)) t := by
  have h := ((kin_along T).div_const (2 * β)).add (potential_chain U U' φ (v t) t T.hφ T.hU)
  unfold rhoF pF
  convert h using 1
  have hs : ∑ I, v t I * L (0, Pi.single I 1) = ∑ I, L (0, Pi.single I 1) * v t I :=
    sum_congr rfl (fun I _ => by ring)
  rw [hs]
  field_simp
  ring

/-- **Quantenbilanz (zweite Box).**
`ρ̇_Q + 3H(ρ_Q + p_Q) = +e^{-3α}Σ_I v_I Q_{M,φ^I}`. -/
theorem quantum_balance (T : Traj β U U' Q L α φ v H dv t) :
    HasDerivAt (fun s => rhoQ (α s) (Q (α s, φ s)))
      (-3 * H * (rhoQ (α t) (Q (α t, φ t)) + pQ (α t) (L (1, 0)))
        + Real.exp (-3 * α t) * ∑ I, v t I * L (0, Pi.single I 1)) t := by
  have h := qc_chain Q L α φ H (v t) t T.hα T.hφ T.hQ
  unfold pQ
  convert h using 1
  have hs : ∑ I, v t I * L (0, Pi.single I 1) = ∑ I, L (0, Pi.single I 1) * v t I :=
    sum_congr rfl (fun I _ => by ring)
  rw [hs]
  ring

/-- **Divergenzfreiheit der Einzelkonfigurationsquelle (dritte Box, Satz 10.4).**
`d/dt(ρ_F + ρ_Q) + 3H(ρ_F + p_F + ρ_Q + p_Q) = 0`, für jedes `n` und jedes glatte
Potential: die Austauschbeiträge heben sich exakt. -/
theorem total_balance (hβ : β ≠ 0) (T : Traj β U U' Q L α φ v H dv t) :
    HasDerivAt (fun s => rhoF β (v s) (U (φ s)) + rhoQ (α s) (Q (α s, φ s)))
      (-3 * H * (rhoF β (v t) (U (φ t)) + pF β (v t) (U (φ t))
        + rhoQ (α t) (Q (α t, φ t)) + pQ (α t) (L (1, 0)))) t := by
  have h := (field_balance hβ T).add (quantum_balance T)
  convert h using 1
  ring

/-- Die Austauschbeiträge sind betragsmäßig gleich und entgegengesetzt: die Summe der
Bilanzreste aus erster und zweiter Box ist null. -/
theorem exchange_terms_cancel (hβ : β ≠ 0) (T : Traj β U U' Q L α φ v H dv t)
    (dF dQ : ℝ)
    (hF : HasDerivAt (fun s => rhoF β (v s) (U (φ s))) dF t)
    (hQ : HasDerivAt (fun s => rhoQ (α s) (Q (α s, φ s))) dQ t) :
    (dF + 3 * H * (rhoF β (v t) (U (φ t)) + pF β (v t) (U (φ t))))
      + (dQ + 3 * H * (rhoQ (α t) (Q (α t, φ t)) + pQ (α t) (L (1, 0)))) = 0 ∧
    dF + 3 * H * (rhoF β (v t) (U (φ t)) + pF β (v t) (U (φ t)))
      = -(Real.exp (-3 * α t) * ∑ I, v t I * L (0, Pi.single I 1)) := by
  have e1 := hF.unique (field_balance hβ T)
  have e2 := hQ.unique (quantum_balance T)
  constructor
  · rw [e1, e2]
    ring
  · rw [e1]
    ring

/-- **Rückanschluss an `n = 1`.** Für eine Feldkomponente ist `K_v = v^2` und der
Austauschterm `e^{-3α}Σ_I v_IQ_{M,φ^I} = e^{-3α}vQ_{M,φ}` wie in Abschnitt 8.3. -/
theorem one_field (e : ℝ) (v Qp : Fin 1 → ℝ) :
    kin v = v 0 ^ 2 ∧ e * ∑ I, v I * Qp I = e * v 0 * Qp 0 := by
  constructor
  · simp [kin]
  · rw [Fin.sum_univ_one]
    ring

end

end AustauschbilanzN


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
