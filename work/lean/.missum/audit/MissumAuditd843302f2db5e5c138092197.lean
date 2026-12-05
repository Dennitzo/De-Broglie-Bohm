import Lean
import Mathlib
/-
Beweis: Passiver Boost des Gesamtviererimpulses im Zweiteilchenmodell
Kapitel: 23
Baut auf: Relativistisch/Foliation/ImpulsFoliation; Relativistisch/RelativisticLorentz
Aussage: Der passive Boost mit b = 3/5 und gamma = 1/sqrt(1 - b^2) = 5/4 bildet P = (P0, P1) auf P' = (gamma(P0 - b P1), gamma(P1 - b P0)) ab und erhält die Minkowski-Norm P0^2 - P1^2 (Signatur (+,-)); für P = (P0, 0) mit P0 > 0 ist P' = (5P0/4, -3P0/4) zukunftsgerichtet zeitartig; die gedruckten Werte P = (3,01739402609; 0) und P' = (3,77174253262; -2,26304551957) sind rundungsverträglich: Es gibt ein P0 mit |P0 - 3,01739402609| <= 5 10^(-12), dessen Bild beide gedruckten Komponenten bis auf 5 10^(-12) trifft.
-/



namespace ImpulsBoostWerte

noncomputable section

def boost (b γ P0 P1 : ℝ) : ℝ × ℝ := (γ * (P0 - b * P1), γ * (P1 - b * P0))

theorem gamma_value : 1 / Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 5 / 4 := by
  have h : (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Normerhaltung für gamma^2 (1 - b^2) = 1. -/
theorem norm_invariant (b γ P0 P1 : ℝ) (hγ : γ ^ 2 * (1 - b ^ 2) = 1) :
    (boost b γ P0 P1).1 ^ 2 - (boost b γ P0 P1).2 ^ 2 = P0 ^ 2 - P1 ^ 2 := by
  unfold boost
  dsimp only
  linear_combination (P0 ^ 2 - P1 ^ 2) * hγ

theorem boost_rest (P0 : ℝ) :
    boost (3 / 5) (5 / 4) P0 0 = (5 / 4 * P0, -(3 / 4) * P0) := by
  unfold boost
  ext <;> dsimp only <;> ring

theorem boost_timelike (P0 : ℝ) (h : 0 < P0) :
    0 < (boost (3 / 5) (5 / 4) P0 0).1 ∧
      (boost (3 / 5) (5 / 4) P0 0).2 ^ 2 < (boost (3 / 5) (5 / 4) P0 0).1 ^ 2 := by
  rw [boost_rest]
  dsimp only
  constructor <;> nlinarith

/-- Rundungsverträglichkeit der gedruckten Werte. -/
theorem printed_consistent :
    ∃ P0 : ℝ, |P0 - 3.01739402609| ≤ 5 / 10 ^ 12 ∧
      |(boost (3 / 5) (5 / 4) P0 0).1 - 3.77174253262| ≤ 5 / 10 ^ 12 ∧
      |(boost (3 / 5) (5 / 4) P0 0).2 - (-2.26304551957)| ≤ 5 / 10 ^ 12 := by
  refine ⟨3.017394026094, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> norm_num
  · rw [boost_rest, abs_le]; dsimp only; constructor <;> norm_num
  · rw [boost_rest, abs_le]; dsimp only; constructor <;> norm_num

end

end ImpulsBoostWerte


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
