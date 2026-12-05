import Lean
import Mathlib
/-
Beweis: Kanonische Zerlegung des Skalarfelds mit Lapse und Shift
Kapitel: 5
Baut auf: Quantenfeld/Moden/FeldLegendre
Aussage: Für N ≠ 0 und √h ≠ 0 ist bei der Materiedichte L = N√h[(1/2)((Φ' - N^k∂_kΦ)/N)^2 - (1/2)h^{kl}∂_kΦ∂_lΦ - U] der konjugierte Impuls π_Φ = (√h/N)(Φ' - N^k∂_kΦ), die Legendre-Transformierte π_ΦΦ' - L ist N·H_⊥ + N^k·H_k mit H_⊥ = π_Φ^2/(2√h) + (√h/2)h^{kl}∂_kΦ∂_lΦ + √h U und H_k = π_Φ∂_kΦ, das Potential trägt also den vollen Faktor √h, und die halbe Normierung √h U/2 weicht für U ≠ 0 davon ab.
-/



/-!
Materieanteil der Zwangsdichten (Abschnitt 5.7)

Punktweise Rechnung: `v = Φ'`, `b = N^k∂_kΦ` (Shift-Kontraktion des
Gradienten), `G = h^{kl}∂_kΦ∂_lΦ`, `sh = √h`. Die Legendre-Transformation
wird an der Stelle `v = Nπ/sh + b` ausgewertet, die die Impulsdefinition
umkehrt.
-/

namespace MaterieLegendre

noncomputable section

/-- Die Materiedichte als Funktion der Feldgeschwindigkeit `v`. -/
def lagrange (N sh b G U : ℝ) (v : ℝ) : ℝ :=
  N * sh * ((1 / 2) * ((v - b) / N) ^ 2 - (1 / 2) * G - U)

/-- **Konjugierter Impuls** `π_Φ = ∂L/∂Φ' = (√h/N)(Φ' - N^k∂_kΦ)`. -/
theorem momentum (N sh b G U v : ℝ) (hN : N ≠ 0) :
    HasDerivAt (lagrange N sh b G U) (sh / N * (v - b)) v := by
  have h := ((((hasDerivAt_id v).sub_const b).div_const N).pow 2).const_mul (1 / 2)
  have h2 := ((h.sub_const ((1 / 2) * G)).sub_const U).const_mul (N * sh)
  unfold lagrange
  convert h2 using 1
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- Die Impulsdefinition ist umkehrbar: `Φ' = Nπ/√h + N^k∂_kΦ`. -/
theorem velocity_inverse (N sh b p : ℝ) (hN : N ≠ 0) (hsh : sh ≠ 0) :
    sh / N * ((N * p / sh + b) - b) = p := by
  field_simp
  ring

/-- Der Hamilton-Zwang des Materieanteils. -/
def hPerp (sh G U p : ℝ) : ℝ := p ^ 2 / (2 * sh) + sh / 2 * G + sh * U

/-- **Legendre-Transformation:** `π_ΦΦ' - L = N H_⊥^{[m]} + N^k H_k^{[m]}`; dabei ist
`N^k H_k^{[m]} = N^k π_Φ ∂_kΦ = π_Φ b`. -/
theorem legendre (N sh b G U p : ℝ) (hN : N ≠ 0) (hsh : sh ≠ 0) :
    p * (N * p / sh + b) - lagrange N sh b G U (N * p / sh + b)
      = N * hPerp sh G U p + p * b := by
  unfold lagrange hPerp
  field_simp
  ring

/-- Der Impulszwang ist linear im Shift: `N^k H_k^{[m]} = Σ_k N^k (π_Φ ∂_kΦ)`. -/
theorem momentum_constraint_linear (β g : Fin 3 → ℝ) (p : ℝ) :
    p * ∑ k, β k * g k = ∑ k, β k * (p * g k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- **Faktor des Potentialterms:** Die Normierung mit `√h U/2` statt `√h U` stimmt mit der
Legendre-Transformierten nur bei `U = 0` überein. -/
theorem half_potential_wrong (N sh b G U p : ℝ) (hN : N ≠ 0) (hsh : sh ≠ 0) :
    (p * (N * p / sh + b) - lagrange N sh b G U (N * p / sh + b)
      = N * (p ^ 2 / (2 * sh) + sh / 2 * (G + U)) + p * b) ↔ U = 0 := by
  rw [legendre N sh b G U p hN hsh]
  unfold hPerp
  constructor
  · intro h
    have h2 : N * sh * U = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hN
      · exact absurd h4 hsh
    · exact h3
  · intro h
    rw [h]
    ring

end
end MaterieLegendre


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
