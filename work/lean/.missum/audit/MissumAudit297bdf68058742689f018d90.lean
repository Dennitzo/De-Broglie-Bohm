import Lean
import Mathlib


open scoped BigOperators
open Finset Nat

/-- Variant 1: Summennotation mit `open scoped BigOperators`. -/
def S1 (k : ℕ) : ℚ := ∑ j in range (k + 1), (j : ℚ)

theorem S1_3 : S1 3 = 6 := by
  simp only [S1]
  norm_num

/-- Variant 2: Momente mit vorgerechnetem Binomialwert. -/
def M (n : ℕ) : ℚ :=
  if n % 2 = 1 then 0 else (Nat.choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem choose_4_2 : Nat.choose 4 2 = 6 := by decide

theorem M_4_a : M 4 = 3 / 8 := by
  rw [M]
  norm_num [choose_4_2]

theorem M_4_b : M 4 = 3 / 8 := by
  have h : (Nat.choose 4 2 : ℚ) = 6 := by norm_cast
  rw [M, h]
  norm_num

/-- Variant 3: Transversalität mit Summen und Momenten. -/
def T (k : ℕ) (c q : ℚ) : ℚ :=
  3 * ∑ j in range (k + 1), ((Nat.choose k j : ℚ) * c ^ (k - j) * q ^ j * M (j + 1))
    - (3 / 2) * (k : ℚ) * q * ∑ i in range k,
      ((Nat.choose (k - 1) i : ℚ) * c ^ (k - 1 - i) * q ^ i * M i)

theorem T_0 : ∀ c q : ℚ, T 0 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, M]
  norm_num

theorem T_1 : ∀ c q : ℚ, T 1 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, M]
  norm_num

theorem T_2 : ∀ c q : ℚ, T 2 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, M]
  norm_num

theorem T_3 : ∀ c q : ℚ, T 3 c q = -(9 / 8) * q ^ 3 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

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
