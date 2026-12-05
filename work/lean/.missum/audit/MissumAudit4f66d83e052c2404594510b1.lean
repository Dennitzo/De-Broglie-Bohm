import Lean
import Mathlib
/-
Beweis: Modenzahlen und Summenspalte der Casimir-Tabelle
Kapitel: 23
Baut auf: Quantenfeld/Moden/Halbmenge; Konsistenz/Lokal/LocalRenormalization
Aussage: Der Würfel max|n_j| <= K in Z^3 ohne den Nullvektor hat (2K+1)^3 - 1 Punkte; für die Cutoffs 84, 42, 21, 11, 8 ergibt das genau die Modenzahlen 4826808, 614124, 79506, 12166, 4912 der Tabelle; die Spalte L^4(rho_C + p_C) stimmt mit der Summe der gedruckten Spalten L^4 rho_C und L^4 p_C bis auf eine Rundungseinheit 10^(-6) überein, und alle sechs Summen sind strikt negativ.
-/



namespace CasimirTabelle

open Finset

/-- Würfel max|n_j| <= K in Z^3. -/
noncomputable def wuerfel (K : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Icc (-(K : ℤ)) K

theorem wuerfel_card (K : ℕ) : (wuerfel K).card = (2 * K + 1) ^ 3 := by
  unfold wuerfel
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

theorem null_mem (K : ℕ) : (0 : Fin 3 → ℤ) ∈ wuerfel K := by
  unfold wuerfel
  rw [Fintype.mem_piFinset]
  intro _
  simp

/-- Ohne Nullmode: (2K+1)^3 - 1 Moden. -/
theorem moden_card (K : ℕ) : ((wuerfel K).erase 0).card = (2 * K + 1) ^ 3 - 1 := by
  rw [card_erase_of_mem (null_mem K), wuerfel_card]

theorem tabelle_moden :
    (2 * 84 + 1) ^ 3 - 1 = 4826808 ∧ (2 * 42 + 1) ^ 3 - 1 = 614124 ∧
      (2 * 21 + 1) ^ 3 - 1 = 79506 ∧ (2 * 11 + 1) ^ 3 - 1 = 12166 ∧
      (2 * 8 + 1) ^ 3 - 1 = 4912 := by
  norm_num

/-- Summenspalte: Abweichung höchstens eine Rundungseinheit, alle Summen negativ. -/
theorem tabelle_summen :
    |(-0.615231 + -0.270235) - (-0.885466 : ℝ)| ≤ 1 / 10 ^ 6 ∧
    |(-0.444137 + -0.246806) - (-0.690944 : ℝ)| ≤ 1 / 10 ^ 6 ∧
    |(-0.222043 + -0.180128) - (-0.402171 : ℝ)| ≤ 1 / 10 ^ 6 ∧
    |(-0.049327 + -0.067852) - (-0.117180 : ℝ)| ≤ 1 / 10 ^ 6 ∧
    |(-0.001856 + -0.004828) - (-0.006684 : ℝ)| ≤ 1 / 10 ^ 6 ∧
    |(-5.68e-5 + -0.000221) - (-0.000278 : ℝ)| ≤ 1 / 10 ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

theorem tabelle_negativ :
    (-0.885466 : ℝ) < 0 ∧ (-0.690944 : ℝ) < 0 ∧ (-0.402171 : ℝ) < 0 ∧
      (-0.117180 : ℝ) < 0 ∧ (-0.006684 : ℝ) < 0 ∧ (-0.000278 : ℝ) < 0 := by
  norm_num

end CasimirTabelle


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
