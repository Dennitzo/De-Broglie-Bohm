import Lean
import Mathlib
/-
Beweis: Euler-Lagrange-Gleichungen der reduzierten FLRW-Wirkung bei allgemeinem Lapse
Kapitel: 5
Baut auf: GeometrieFeld/FLRW/ReduzierteWirkung
Aussage: Für L = (1/(2κ))(6Nka - 2Na^3Λ - 6aȧ^2/N) + (a^3/2)(Φ'^2/N - 2NU(Φ)) mit a, N, κ ≠ 0 ist ∂L/∂N = (3a^3/κ)(H^2 - Λ/3 + k/a^2 - κρ/3) mit H = ȧ/(Na), ρ = Φ'^2/(2N^2) + U, also ∂L/∂N = 0 genau dann, wenn H^2 = Λ/3 - k/a^2 + κρ/3; die Φ-Gleichung (N/a^3)[d/dt(a^3Φ'/N) + a^3NU'] ist Φ'' + (3ȧ/a - N'/N)Φ' + N^2U'; die a-Gleichung (-κN/3)[d/dt(∂L/∂ȧ) - ∂L/∂a] ist 2aä + ȧ^2 - 2aȧN'/N + N^2k - N^2Λa^2 + (κa^2/2)(Φ'^2 - 2N^2U); bei N = 1 folgt ä/a = -H^2/2 - k/(2a^2) + Λ/2 - κp/2 mit p = Φ'^2/2 - U und mit dem Friedmann-Zwang ä/a = Λ/3 - κ(ρ + 3p)/6.
-/



/-!
Variationen der reduzierten Wirkung (Abschnitt 5.12)

Die partiellen Ableitungen der Lagrange-Funktion werden als echte Ableitungen
in der jeweiligen Variablen bewiesen, die Zeitableitung des Impulses entlang
einer differenzierbaren Bahn `a(t), N(t), Φ(t)` mit Produkt- und
Quotientenregel. Das Potential geht in der a- und N-Variation als fester
Wert `U = U(Φ(t))` ein.
-/

namespace ReduzierteVariation

noncomputable section

/-- Die reduzierte Lagrange-Funktion. -/
def lag (κ Λ k U : ℝ) (N a da dΦ : ℝ) : ℝ :=
  1 / (2 * κ) * (6 * N * k * a - 2 * N * a ^ 3 * Λ - 6 * a * da ^ 2 / N)
    + a ^ 3 / 2 * (dΦ ^ 2 / N - 2 * N * U)

/-- Partielle Ableitung nach dem Lapse. -/
theorem dL_dN (κ Λ k U N a da dΦ : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => lag κ Λ k U n a da dΦ)
      (1 / (2 * κ) * (6 * k * a - 2 * a ^ 3 * Λ + 6 * a * da ^ 2 / N ^ 2)
        + a ^ 3 / 2 * (-dΦ ^ 2 / N ^ 2 - 2 * U)) N := by
  have hinv : HasDerivAt (fun n : ℝ => 1 / n) (-1 / N ^ 2) N := by
    convert (hasDerivAt_const N (1:ℝ)).div (hasDerivAt_id N) hN using 1
    simp
  have h1 := ((((hasDerivAt_id N).mul_const (6 * k * a)).sub
    ((hasDerivAt_id N).mul_const (2 * a ^ 3 * Λ))).sub (hinv.const_mul (6 * a * da ^ 2))).const_mul
    (1 / (2 * κ))
  have h2 := ((hinv.const_mul (dΦ ^ 2)).sub ((hasDerivAt_id N).const_mul (2 * U))).const_mul
    (a ^ 3 / 2)
  unfold lag
  convert h1.add h2 using 1
  · funext n
    simp only [id]
    ring
  · simp only [id]
    ring

/-- **Friedmann-Zwang aus der Lapse-Variation:** `∂L/∂N = (3a^3/κ)C_N`. -/
theorem dL_dN_constraint (κ Λ k U N a da dΦ : ℝ) (hN : N ≠ 0) (ha : a ≠ 0) (hκ : κ ≠ 0) :
    1 / (2 * κ) * (6 * k * a - 2 * a ^ 3 * Λ + 6 * a * da ^ 2 / N ^ 2)
        + a ^ 3 / 2 * (-dΦ ^ 2 / N ^ 2 - 2 * U)
      = 3 * a ^ 3 / κ * ((da / (N * a)) ^ 2 - Λ / 3 + k / a ^ 2
          - κ / 3 * (dΦ ^ 2 / (2 * N ^ 2) + U)) := by
  field_simp
  ring

theorem lapse_variation_iff (κ Λ k U N a da dΦ : ℝ) (hN : N ≠ 0) (ha : a ≠ 0) (hκ : κ ≠ 0) :
    (1 / (2 * κ) * (6 * k * a - 2 * a ^ 3 * Λ + 6 * a * da ^ 2 / N ^ 2)
        + a ^ 3 / 2 * (-dΦ ^ 2 / N ^ 2 - 2 * U) = 0) ↔
      (da / (N * a)) ^ 2 = Λ / 3 - k / a ^ 2 + κ / 3 * (dΦ ^ 2 / (2 * N ^ 2) + U) := by
  rw [dL_dN_constraint κ Λ k U N a da dΦ hN ha hκ]
  have hc : 3 * a ^ 3 / κ ≠ 0 := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact absurd h2 hc
    · linarith
  · intro h
    rw [h]
    ring

/-- Partielle Ableitungen nach `Φ'` und `Φ`. -/
theorem dL_ddΦ (κ Λ k U N a da dΦ : ℝ) :
    HasDerivAt (fun v => lag κ Λ k U N a da v) (a ^ 3 * dΦ / N) dΦ := by
  have h := ((((hasDerivAt_id dΦ).pow 2).div_const N).sub_const (2 * N * U)).const_mul (a ^ 3 / 2)
  unfold lag
  convert h.const_add (1 / (2 * κ) * (6 * N * k * a - 2 * N * a ^ 3 * Λ - 6 * a * da ^ 2 / N))
    using 1
  simp only [id]
  norm_num
  ring

theorem dL_dΦ (κ Λ k N a da dΦ : ℝ) (Upot : ℝ → ℝ) (φ U1 : ℝ) (hU : HasDerivAt Upot U1 φ) :
    HasDerivAt (fun x => lag κ Λ k (Upot x) N a da dΦ) (-(a ^ 3 * N * U1)) φ := by
  have h := ((hU.const_mul (2 * N)).const_sub (dΦ ^ 2 / N)).const_mul (a ^ 3 / 2)
  unfold lag
  convert h.const_add (1 / (2 * κ) * (6 * N * k * a - 2 * N * a ^ 3 * Λ - 6 * a * da ^ 2 / N))
    using 1
  ring

/-- **Φ-Gleichung bei allgemeinem Lapse.** -/
theorem phi_equation (a N dΦ : ℝ → ℝ) (t da dN ddΦ U1 : ℝ) (ha : HasDerivAt a da t)
    (hN : HasDerivAt N dN t) (hΦ : HasDerivAt dΦ ddΦ t) (ha0 : a t ≠ 0) (hN0 : N t ≠ 0) :
    ∃ P, HasDerivAt (fun u => (a u) ^ 3 * dΦ u / N u) P t ∧
      N t / (a t) ^ 3 * (P + (a t) ^ 3 * N t * U1)
        = ddΦ + (3 * da / a t - dN / N t) * dΦ t + (N t) ^ 2 * U1 := by
  refine ⟨_, ((ha.pow 3).mul hΦ).div hN hN0, ?_⟩
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Partielle Ableitungen nach `ȧ` und `a`. -/
theorem dL_dda (κ Λ k U N a da dΦ : ℝ) :
    HasDerivAt (fun v => lag κ Λ k U N a v dΦ) (-6 * a * da / (κ * N)) da := by
  have h := ((((hasDerivAt_id da).pow 2).const_mul (6 * a)).div_const N).const_sub
    (6 * N * k * a - 2 * N * a ^ 3 * Λ)
  unfold lag
  convert (h.const_mul (1 / (2 * κ))).add_const (a ^ 3 / 2 * (dΦ ^ 2 / N - 2 * N * U)) using 1
  · funext v
    simp only [id]
    ring
  · simp only [id]
    norm_num
    field_simp
    ring

theorem dL_da (κ Λ k U N a da dΦ : ℝ) :
    HasDerivAt (fun x => lag κ Λ k U N x da dΦ)
      (3 / κ * (N * k - N * a ^ 2 * Λ - da ^ 2 / N) + 3 * a ^ 2 / 2 * (dΦ ^ 2 / N - 2 * N * U)) a := by
  have h1 := (((((hasDerivAt_id a).const_mul (6 * N * k)).sub
    (((hasDerivAt_id a).pow 3).const_mul (2 * N * Λ))).sub
      (((hasDerivAt_id a).const_mul (6 * da ^ 2)).div_const N))).const_mul (1 / (2 * κ))
  have h2 := (((hasDerivAt_id a).pow 3).div_const 2).mul_const (dΦ ^ 2 / N - 2 * N * U)
  unfold lag
  convert h1.add h2 using 1
  · funext x
    simp only [id, Pi.pow_apply]
    ring
  · simp only [id]
    norm_num
    ring

/-- Zeitableitung des Impulses `∂L/∂ȧ = -6aȧ/(κN)` entlang einer Bahn. -/
theorem momentum_a_hasDerivAt (κ : ℝ) (a da N : ℝ → ℝ) (t dda dN : ℝ)
    (ha : HasDerivAt a (da t) t) (hda : HasDerivAt da dda t) (hN : HasDerivAt N dN t)
    (hN0 : N t ≠ 0) (hκ : κ ≠ 0) :
    HasDerivAt (fun u => -6 * a u * da u / (κ * N u))
      (-(6 / κ) * (((da t) ^ 2 + a t * dda) / N t - a t * da t * dN / (N t) ^ 2)) t := by
  have h := (((ha.const_mul (-6)).mul hda)).div (hN.const_mul κ) (mul_ne_zero hκ hN0)
  convert h using 1
  · funext u
    ring
  · field_simp
    ring

/-- **a-Gleichung bei allgemeinem Lapse:** `(-κN/3)[d/dt(∂L/∂ȧ) - ∂L/∂a]`. -/
theorem a_equation (κ Λ k U N a da dda dN dΦ : ℝ) (hN : N ≠ 0) (hκ : κ ≠ 0) :
    -(κ * N / 3) * (-(6 / κ) * ((da ^ 2 + a * dda) / N - a * da * dN / N ^ 2)
      - (3 / κ * (N * k - N * a ^ 2 * Λ - da ^ 2 / N) + 3 * a ^ 2 / 2 * (dΦ ^ 2 / N - 2 * N * U)))
      = 2 * a * dda + da ^ 2 - 2 * a * da * (dN / N) + N ^ 2 * k - N ^ 2 * Λ * a ^ 2
        + κ * a ^ 2 / 2 * (dΦ ^ 2 - 2 * N ^ 2 * U) := by
  field_simp
  ring

/-- Spezialisierung `N = 1`, `N' = 0`. -/
theorem a_equation_unit_lapse (κ Λ k U a da dda dΦ : ℝ) :
    2 * a * dda + da ^ 2 - 2 * a * da * (0 / 1) + 1 ^ 2 * k - 1 ^ 2 * Λ * a ^ 2
        + κ * a ^ 2 / 2 * (dΦ ^ 2 - 2 * 1 ^ 2 * U)
      = 2 * a * dda + da ^ 2 + k - Λ * a ^ 2 + κ * a ^ 2 / 2 * (dΦ ^ 2 - 2 * U) := by
  ring

/-- **Beschleunigungsgleichung** aus der Variationsgleichung bei `N = 1`. -/
theorem acceleration (κ Λ k U a da dda dΦ : ℝ) (ha : a ≠ 0)
    (h : 2 * a * dda + da ^ 2 + k - Λ * a ^ 2 + κ * a ^ 2 / 2 * (dΦ ^ 2 - 2 * U) = 0) :
    dda / a = -(da / a) ^ 2 / 2 - k / (2 * a ^ 2) + Λ / 2 - κ * (dΦ ^ 2 / 2 - U) / 2 := by
  field_simp
  linear_combination h

/-- **Raychaudhuri-Form** mit dem Friedmann-Zwang. -/
theorem raychaudhuri (κ Λ k U a da dda dΦ : ℝ) (ha : a ≠ 0)
    (h : 2 * a * dda + da ^ 2 + k - Λ * a ^ 2 + κ * a ^ 2 / 2 * (dΦ ^ 2 - 2 * U) = 0)
    (hF : (da / a) ^ 2 = Λ / 3 - k / a ^ 2 + κ / 3 * (dΦ ^ 2 / 2 + U)) :
    dda / a = Λ / 3 - κ / 6 * ((dΦ ^ 2 / 2 + U) + 3 * (dΦ ^ 2 / 2 - U)) := by
  rw [acceleration κ Λ k U a da dda dΦ ha h, hF]
  field_simp
  ring

end
end ReduzierteVariation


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
