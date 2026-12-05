import Lean
import Mathlib
/-
Beweis: Fortpflanzung des mechanischen Constraints im Potentialmodell mit Quantenpotential
Kapitel: 8
Baut auf: GeometrieFeld/FLRW/PotentialRueckwirkung; GeometrieFeld/FLRW/ConstraintPropagationFLRW; GeometrieFeld/FLRW/UnifiedWard; NFelder/NFieldConstraintPropagation
Aussage: Für eine fest vorgegebene differenzierbare Funktion Q_M(α, φ), ein differenzierbares 𝒰(φ) und β ∈ ℝ ist entlang jeder Bahn mit α̇ = H, φ̇ = v, die die Feldgleichung v̇ + 3Hv = -β𝒰_φ - βe^{-3α}Q_{M,φ} erfüllt, die Ableitung von E = H^2 - v^2 - 2β𝒰 - 2βe^{-3α}Q_M gleich 2H(Ḣ + 3v^2 - βe^{-3α}Q_{M,α} + 3βe^{-3α}Q_M); gilt zusätzlich die geometrische Gleichung Ḣ + 3H^2 = (3/2)(H^2 - v^2) + 3β𝒰 + βe^{-3α}Q_{M,α}, so ist Ė = -3HE, e^{3α}E ist konstant, und E(t₀) = 0 erzwingt E ≡ 0; für 𝒰 = 0 und Q_M = βe^{-3α}q mit Q_{M,α} = βe^{-3α}(q_α - 3q) unterscheidet sich die geometrische Gleichung von der mit dem Constraint umgeschriebenen Gleichung Ḣ = -3H^2 + β^2e^{-6α}q_α genau um (3/2)E, beide stimmen also genau auf E = 0 überein, und die Fortpflanzungsfaktoren -3H und -6H sind abseits von E = 0 bei H ≠ 0 verschieden.
-/



/-!
Fortpflanzung des mechanischen Constraints (Abschnitt 8.4)

`H = α̇`, `v = φ̇`. Das Quantenpotential ist eine beliebige fest vorgegebene Funktion
`Q : ℝ × ℝ → ℝ` mit Fréchet-Ableitung `L t` an `(α t, φ t)`; ein zugrunde liegender
Zustand oder die Kontinuitätsgleichung wird nicht benutzt.
-/

namespace PotentialFortpflanzung

noncomputable section

/-- Der mechanische Constraint `E = H^2 - v^2 - 2β𝒰 - 2βe^{-3α}Q_M`. -/
def zwangE (β α H v Uc Q : ℝ) : ℝ :=
  H ^ 2 - v ^ 2 - 2 * β * Uc - 2 * β * Real.exp (-3 * α) * Q

/-- Kettenregel für `Q_M(α(t), φ(t))`. -/
theorem quantum_chain (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (a p : ℝ → ℝ) (t H v : ℝ)
    (ha : HasDerivAt a H t) (hp : HasDerivAt p v t) (hQ : HasFDerivAt Q L (a t, p t)) :
    HasDerivAt (fun s => Q (a s, p s)) (H * L (1, 0) + v * L (0, 1)) t := by
  have h := hQ.comp_hasDerivAt t (ha.prodMk hp)
  convert h using 1
  have : ((H, v) : ℝ × ℝ) = H • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Zwischenschritt.** Mit der Feldgleichung heben sich die `𝒰_φv`- und `Q_{M,φ}v`-Beiträge,
und `Ė = 2H(Ḣ + 3v^2 - βe^{-3α}Q_{M,α} + 3βe^{-3α}Q_M)`. -/
theorem zwang_derivative_field (β : ℝ) (U : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (α φ H v : ℝ → ℝ) (t dH dv Up : ℝ)
    (hα : HasDerivAt α (H t) t) (hφ : HasDerivAt φ (v t) t)
    (hH : HasDerivAt H dH t) (hv : HasDerivAt v dv t)
    (hU : HasDerivAt U Up (φ t)) (hQ : HasFDerivAt Q L (α t, φ t))
    (hfe : dv + 3 * H t * v t = -β * Up - β * Real.exp (-3 * α t) * L (0, 1)) :
    HasDerivAt (fun s => zwangE β (α s) (H s) (v s) (U (φ s)) (Q (α s, φ s)))
      (2 * H t * (dH + 3 * v t ^ 2 - β * Real.exp (-3 * α t) * L (1, 0)
        + 3 * β * Real.exp (-3 * α t) * Q (α t, φ t))) t := by
  have he : HasDerivAt (fun s => Real.exp (-3 * α s)) (Real.exp (-3 * α t) * (-3 * H t)) t :=
    (hα.const_mul (-3)).exp
  have hq := quantum_chain Q L α φ t (H t) (v t) hα hφ hQ
  have h := (((hH.pow 2).sub (hv.pow 2)).sub ((hU.comp t hφ).const_mul (2 * β))).sub
    ((he.const_mul (2 * β)).mul hq)
  unfold zwangE
  convert h using 1
  · funext s
    simp only [Pi.sub_apply, Pi.pow_apply, Function.comp]
    ring
  · have hdv : dv = -3 * H t * v t - β * Up - β * Real.exp (-3 * α t) * L (0, 1) := by linarith
    simp only [Function.comp]
    rw [hdv]
    ring

/-- **Fortpflanzung.** Mit der geometrischen Gleichung wird `Ė = -3HE`. -/
theorem zwang_propagation (β : ℝ) (U : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (α φ H v : ℝ → ℝ) (t dH dv Up : ℝ)
    (hα : HasDerivAt α (H t) t) (hφ : HasDerivAt φ (v t) t)
    (hH : HasDerivAt H dH t) (hv : HasDerivAt v dv t)
    (hU : HasDerivAt U Up (φ t)) (hQ : HasFDerivAt Q L (α t, φ t))
    (hfe : dv + 3 * H t * v t = -β * Up - β * Real.exp (-3 * α t) * L (0, 1))
    (hge : dH + 3 * H t ^ 2 = 3 / 2 * (H t ^ 2 - v t ^ 2) + 3 * β * U (φ t)
      + β * Real.exp (-3 * α t) * L (1, 0)) :
    HasDerivAt (fun s => zwangE β (α s) (H s) (v s) (U (φ s)) (Q (α s, φ s)))
      (-3 * H t * zwangE β (α t) (H t) (v t) (U (φ t)) (Q (α t, φ t))) t := by
  convert zwang_derivative_field β U Q L α φ H v t dH dv Up hα hφ hH hv hU hQ hfe using 1
  unfold zwangE
  linear_combination (-2 * H t) * hge

/-- Die Voraussetzungen für alle Zeiten: Regularität, Feld- und geometrische Gleichung. -/
structure Sys (β : ℝ) (U U' : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (L : ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (α φ H v dH dv : ℝ → ℝ) : Prop where
  hα : ∀ t, HasDerivAt α (H t) t
  hφ : ∀ t, HasDerivAt φ (v t) t
  hH : ∀ t, HasDerivAt H (dH t) t
  hv : ∀ t, HasDerivAt v (dv t) t
  hU : ∀ x, HasDerivAt U (U' x) x
  hQ : ∀ t, HasFDerivAt Q (L t) (α t, φ t)
  fe : ∀ t, dv t + 3 * H t * v t = -β * U' (φ t) - β * Real.exp (-3 * α t) * L t (0, 1)
  ge : ∀ t, dH t + 3 * H t ^ 2 = 3 / 2 * (H t ^ 2 - v t ^ 2) + 3 * β * U (φ t)
    + β * Real.exp (-3 * α t) * L t (1, 0)

/-- Der Constraint als Funktion der Zeit. -/
def zwangT (β : ℝ) (U : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (α φ H v : ℝ → ℝ) (s : ℝ) : ℝ :=
  zwangE β (α s) (H s) (v s) (U (φ s)) (Q (α s, φ s))

/-- **Gewichtete Erhaltung.** `d/dt(e^{3α}E) = 0`. -/
theorem weighted_conserved {β : ℝ} {U U' : ℝ → ℝ} {Q : ℝ × ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {α φ H v dH dv : ℝ → ℝ} (S : Sys β U U' Q L α φ H v dH dv) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (3 * α s) * zwangT β U Q α φ H v s) 0 t := by
  have hz := zwang_propagation β U Q (L t) α φ H v t (dH t) (dv t) (U' (φ t)) (S.hα t) (S.hφ t)
    (S.hH t) (S.hv t) (S.hU (φ t)) (S.hQ t) (S.fe t) (S.ge t)
  have hexp : HasDerivAt (fun s => Real.exp (3 * α s)) (Real.exp (3 * α t) * (3 * H t)) t :=
    ((S.hα t).const_mul 3).exp
  unfold zwangT
  convert hexp.mul hz using 1
  ring

/-- `e^{3α}E` ist konstant. -/
theorem weighted_const {β : ℝ} {U U' : ℝ → ℝ} {Q : ℝ × ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {α φ H v dH dv : ℝ → ℝ} (S : Sys β U U' Q L α φ H v dH dv) (s u : ℝ) :
    Real.exp (3 * α s) * zwangT β U Q α φ H v s = Real.exp (3 * α u) * zwangT β U Q α φ H v u := by
  have hf : Differentiable ℝ (fun s => Real.exp (3 * α s) * zwangT β U Q α φ H v s) :=
    fun t => (weighted_conserved S t).differentiableAt
  exact is_const_of_deriv_eq_zero hf (fun t => (weighted_conserved S t).deriv) s u

/-- **Invarianz der Constraintfläche.** Aus `E(t₀) = 0` folgt `E(t) = 0` für alle `t`. -/
theorem zwang_eq_zero {β : ℝ} {U U' : ℝ → ℝ} {Q : ℝ × ℝ → ℝ} {L : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {α φ H v dH dv : ℝ → ℝ} (S : Sys β U U' Q L α φ H v dH dv) (t₀ t : ℝ)
    (h₀ : zwangT β U Q α φ H v t₀ = 0) : zwangT β U Q α φ H v t = 0 := by
  have h := weighted_const S t t₀
  rw [h₀, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)

/-- **Skalierung des Quantenpotentials.** Für `Q_M(y) = βe^{-3y}q(y)` entlang der α-Linie
ist `∂_αQ_M = βe^{-3α}(q_α - 3q)`. -/
theorem scaled_alpha_derivative (β α qa : ℝ) (q : ℝ → ℝ) (hq : HasDerivAt q qa α) :
    HasDerivAt (fun y => β * Real.exp (-3 * y) * q y)
      (β * Real.exp (-3 * α) * (qa - 3 * q α)) α := by
  have he : HasDerivAt (fun y => Real.exp (-3 * y)) (Real.exp (-3 * α) * (-3)) α :=
    ((hasDerivAt_id α).const_mul (-3)).exp.congr_deriv (by simp)
  convert (he.const_mul β).mul hq using 1
  ring

/-- **Vergleich mit den Gleichungen von `UnifiedWard`.** Für `𝒰 = 0`, `u = e^{-3α}`,
`Q_M = βuq` und `Q_{M,α} = βu(q_α - 3q)` ist die rechte Seite der geometrischen Gleichung
von Kapitel 8 gleich `-3H^2 + β^2u^2q_α + (3/2)E`, und `E = H^2 - v^2 - 2β^2u^2q`. -/
theorem geometric_vs_unified (β α H v q qa : ℝ) :
    -3 * H ^ 2 + 3 / 2 * (H ^ 2 - v ^ 2) + 3 * β * 0
        + β * Real.exp (-3 * α) * (β * Real.exp (-3 * α) * (qa - 3 * q))
      = (-3 * H ^ 2 + β ^ 2 * Real.exp (-3 * α) ^ 2 * qa)
        + 3 / 2 * zwangE β α H v 0 (β * Real.exp (-3 * α) * q) ∧
    zwangE β α H v 0 (β * Real.exp (-3 * α) * q)
      = H ^ 2 - v ^ 2 - 2 * β ^ 2 * Real.exp (-3 * α) ^ 2 * q := by
  unfold zwangE
  constructor <;> ring

/-- Die beiden Evolutionen von `Ḣ` stimmen genau auf der Constraintfläche überein. -/
theorem evolutions_agree_iff (β α H v q qa : ℝ) :
    -3 * H ^ 2 + 3 / 2 * (H ^ 2 - v ^ 2) + 3 * β * 0
        + β * Real.exp (-3 * α) * (β * Real.exp (-3 * α) * (qa - 3 * q))
      = -3 * H ^ 2 + β ^ 2 * Real.exp (-3 * α) ^ 2 * qa
      ↔ zwangE β α H v 0 (β * Real.exp (-3 * α) * q) = 0 := by
  rw [(geometric_vs_unified β α H v q qa).1]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- Die Feldgleichungen stimmen überein: `βe^{-3α}Q_{M,φ} = β^2u^2q_φ` für `Q_{M,φ} = βuq_φ`. -/
theorem field_vs_unified (β α qp : ℝ) :
    β * Real.exp (-3 * α) * (β * Real.exp (-3 * α) * qp) = β ^ 2 * Real.exp (-3 * α) ^ 2 * qp := by
  ring

/-- Dichte und Druck der Quantenquelle stimmen mit `UnifiedWard` überein:
`e^{-3α}Q_M = βu^2q` und `-(u/3)Q_{M,α} = βu^2(q - q_α/3)`. -/
theorem densities_vs_unified (β α q qa : ℝ) :
    Real.exp (-3 * α) * (β * Real.exp (-3 * α) * q) = β * Real.exp (-3 * α) ^ 2 * q ∧
    -(Real.exp (-3 * α) / 3) * (β * Real.exp (-3 * α) * (qa - 3 * q))
      = β * Real.exp (-3 * α) ^ 2 * (q - qa / 3) := by
  constructor <;> ring

/-- Abseits der Constraintfläche sind die Fortpflanzungsraten verschieden:
für `H ≠ 0` und `E ≠ 0` ist `-3HE ≠ -6HE`. -/
theorem rates_differ (H E : ℝ) (hH : H ≠ 0) (hE : E ≠ 0) : -3 * H * E ≠ -6 * H * E := by
  intro h
  have : 3 * H * E = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · norm_num at h2
    · exact hH h2
  · exact hE h1

end

end PotentialFortpflanzung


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
