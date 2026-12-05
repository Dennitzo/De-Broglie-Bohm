import Lean
import Mathlib
/-
Beweis: Vorzeichen der Zwangsdichten, Dirac-Bergmann-Zählung und Lapse-Proportionalität
Kapitel: 5
Baut auf: GeometrieFeld/ADM/MaterieLegendre
Aussage: Der kosmologische Term ergibt -(√h/2κ)(R - 2Λ) = -(√h/2κ)R + √hΛ/κ; in der kanonischen Wirkung mit -N H_⊥ - N^i H_i ist die Ableitung nach N gleich -H_⊥, im Hamiltonian N H_⊥ + N^i H_i gleich +H_⊥, und die Erhaltung des Primärzwangs π_N liefert π_N' = -H_⊥; ein symmetrischer Tensor in drei Dimensionen hat 6 unabhängige Komponenten, pro Raumpunkt ergeben 20 kanonische Variablen mit 8 erstklassigen Zwängen 4 Phasenraum- und 2 Konfigurationsfreiheitsgrade, mit Skalarfeld 22 - 16 = 6 und 3; für M = fN ist N∂M - M∂N = f'N^2, die Strukturfunktion verschwindet bei N ≠ 0 also genau für räumlich konstantes f und ist antisymmetrisch.
-/



/-!
Zwangsstruktur (Abschnitte 5.7, 5.9 und 5.10)

Die Poisson-Klammern der verschmierten Funktionale selbst (Hypersurflächen-
Deformationsalgebra) sind Feldtheorie und hier nicht formalisiert; formalisiert
sind die Vorzeichen, die Zählung und die Aussage über proportionale Lapsen,
letztere entlang einer Koordinatenrichtung.
-/

namespace ZwangsstrukturADM

noncomputable section

/-- Herkunft des Terms `+√hΛ/κ`. -/
theorem lambda_term (sh κ R Λ : ℝ) :
    -(sh / (2 * κ)) * (R - 2 * Λ) = -(sh / (2 * κ)) * R + sh * Λ / κ := by
  ring

/-- `δI_can/δN = -H_⊥`: die kanonische Dichte ist affin in `N`. -/
theorem canonical_action_lapse (N piDot Hp NiHi : ℝ) :
    HasDerivAt (fun n => piDot - n * Hp - NiHi) (-Hp) N := by
  have h := ((hasDerivAt_id N).mul_const Hp).const_sub piDot
  convert h.sub_const NiHi using 1
  simp

/-- `∂H/∂N = +H_⊥` für `H = N H_⊥ + N^i H_i`: das Vorzeichen ist entgegengesetzt. -/
theorem hamiltonian_lapse (N Hp NiHi : ℝ) :
    HasDerivAt (fun n => n * Hp + NiHi) Hp N := by
  have h := ((hasDerivAt_id N).mul_const Hp).add_const NiHi
  convert h using 1
  simp

/-- Sekundärzwang: mit `H_T = N H_⊥ + N^i H_i + u π_N + u^i π_i` ist
`π_N' = {π_N, H_T} = -∂H_T/∂N = -H_⊥`. -/
theorem secondary_constraint (N Hp NiHi u piN uipi : ℝ) :
    HasDerivAt (fun n => -(n * Hp + NiHi + u * piN + uipi)) (-Hp) N := by
  have h := (((((hasDerivAt_id N).mul_const Hp).add_const NiHi).add_const (u * piN)).add_const
    uipi).neg
  convert h using 1
  simp

/-- Ein symmetrischer Tensor in drei Dimensionen hat 6 unabhängige Komponenten. -/
theorem symmetric_components : Fintype.card {p : Fin 3 × Fin 3 // p.1 ≤ p.2} = 6 := by
  decide

/-- **Zählung:** `h_{ij}, π^{ij}` je 6, dazu `N, π_N, N^i, π_i`, also 20 kanonische
Variablen; 4 Primär- und 4 Sekundärzwänge, alle erstklassig, nehmen je 2 weg. -/
theorem dof_count :
    2 * 6 + 2 + 2 * 3 = 20 ∧ 20 - 2 * (4 + 4) = 4 ∧ 4 / 2 = 2 ∧
      20 + 2 = 22 ∧ 22 - 2 * (4 + 4) = 6 ∧ 6 / 2 = 3 := by
  decide

/-- Strukturfunktion der Klammer `{H[N], H[M]}` entlang einer Koordinatenrichtung. -/
def structureFn (N dN M dM : ℝ) : ℝ := N * dM - M * dN

theorem structureFn_antisymm (N dN M dM : ℝ) :
    structureFn N dN M dM = -structureFn M dM N dN := by
  unfold structureFn
  ring

/-- **Proportionale Lapsen:** für `M = fN` ist `N∂M - M∂N = (∂f)N^2`. -/
theorem proportional_lapse (N f : ℝ → ℝ) (x dN df : ℝ) (hN : HasDerivAt N dN x)
    (hf : HasDerivAt f df x) :
    ∃ dM, HasDerivAt (fun y => f y * N y) dM x ∧
      structureFn (N x) dN (f x * N x) dM = df * (N x) ^ 2 := by
  refine ⟨df * N x + f x * dN, hf.mul hN, ?_⟩
  unfold structureFn
  ring

/-- Die Klammer verschwindet bei `N ≠ 0` genau dann, wenn der Proportionalitätsfaktor dort
räumlich konstant ist (`∂f = 0`). -/
theorem proportional_lapse_zero_iff (N f : ℝ → ℝ) (x dN df : ℝ) (hN0 : N x ≠ 0) :
    structureFn (N x) dN (f x * N x) (df * N x + f x * dN) = 0 ↔ df = 0 := by
  have h : structureFn (N x) dN (f x * N x) (df * N x + f x * dN) = df * (N x) ^ 2 := by
    unfold structureFn
    ring
  rw [h]
  constructor
  · intro h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3) hN0
  · intro h2
    rw [h2, zero_mul]

end
end ZwangsstrukturADM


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
