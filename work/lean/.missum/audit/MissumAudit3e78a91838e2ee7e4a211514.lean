import Lean
import Mathlib
/-
Beweis: Determinante der ADM-Metrik und Volumendichte
Kapitel: 5
Baut auf: keine
Aussage: Für die ADM-Metrik ds^2 = -N^2dt^2 + h_{ij}(dx^i + N^idt)(dx^j + N^jdt) mit invertierbarer Raummetrik h gilt det g = -N^2 det h für beliebigen Shift N^i, und für N > 0 und det h > 0 folgt √-g = N√h.
-/



/-!
ADM-Determinante (Abschnitt 5.4)

Die Metrik wird als Blockmatrix über `Fin 1 ⊕ Fin 3` geschrieben:
`g_00 = -N^2 + N^i h_ij N^j`, `g_0j = N^i h_ij`, `g_i0 = h_ij N^j`, `g_ij = h_ij`.
Die Schur-Komplement-Formel liefert die Determinante; eine Symmetrie von `h`
wird dabei nicht benötigt.
-/

namespace ADMMetrikDeterminante

open Matrix

noncomputable section

/-- Die ADM-Metrik mit Lapse `N`, Shift `β` und Raummetrik `h`. -/
def admMetric (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fromBlocks (of fun (_ : Fin 1) (_ : Fin 1) => -N ^ 2 + β ⬝ᵥ (h *ᵥ β))
    (replicateRow (Fin 1) (β ᵥ* h)) (replicateCol (Fin 1) (h *ᵥ β)) h

/-- **`det g = -N^2 det h`** für jeden Shift. -/
theorem det_admMetric (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : h.det ≠ 0) : (admMetric N β h).det = -N ^ 2 * h.det := by
  haveI : Invertible h := Matrix.invertibleOfIsUnitDet h (isUnit_iff_ne_zero.mpr hdet)
  unfold admMetric
  rw [det_fromBlocks₂₂]
  have h1 : replicateRow (Fin 1) (β ᵥ* h) * ⅟h * replicateCol (Fin 1) (h *ᵥ β)
      = of fun _ _ => β ⬝ᵥ (h *ᵥ β) := by
    rw [← replicateRow_vecMul, vecMul_vecMul, mul_invOf_self, vecMul_one,
      replicateRow_mul_replicateCol]
  rw [h1, Matrix.det_fin_one]
  simp
  ring

/-- **`√-g = N√h`** für `N > 0` und `det h > 0`. -/
theorem sqrt_neg_det_admMetric (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (hN : 0 < N) (hdet : 0 < h.det) :
    Real.sqrt (-(admMetric N β h).det) = N * Real.sqrt h.det := by
  rw [det_admMetric N β h hdet.ne', show -(-N ^ 2 * h.det) = N ^ 2 * h.det by ring,
    Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le]

/-- Die Lorentz-Signatur bleibt erhalten: `det g < 0` bei `N ≠ 0`, `det h > 0`. -/
theorem det_admMetric_neg (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (hN : N ≠ 0) (hdet : 0 < h.det) : (admMetric N β h).det < 0 := by
  rw [det_admMetric N β h hdet.ne']
  have : 0 < N ^ 2 := by positivity
  nlinarith

end
end ADMMetrikDeterminante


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
