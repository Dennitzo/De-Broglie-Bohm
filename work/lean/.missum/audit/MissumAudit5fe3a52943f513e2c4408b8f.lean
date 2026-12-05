import Lean
import Mathlib


open Finset Nat

/-- Explizite Summenanwendung statt Binder-Notation. -/
def S1 (k : ℕ) : ℚ := sum (range (k + 1)) fun j => (j : ℚ)

theorem S1_3 : S1 3 = 6 := by
  simp only [S1, Finset.sum_range_succ, Finset.sum_range_zero, add_zero]
  norm_num

theorem choose_2_1 : Nat.choose 2 1 = 2 := by decide
theorem choose_4_2 : Nat.choose 4 2 = 6 := by decide
theorem choose_6_3 : Nat.choose 6 3 = 20 := by decide
theorem choose_8_4 : Nat.choose 8 4 = 70 := by decide
theorem choose_10_5 : Nat.choose 10 5 = 252 := by decide

def M (n : ℕ) : ℚ :=
  if n % 2 = 1 then 0 else (Nat.choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem M_4 : M 4 = 3 / 8 := by
  rw [M]
  norm_num [choose_4_2]

theorem M_2 : M 2 = 1 / 2 := by
  rw [M]
  norm_num [choose_2_1]

theorem M_6 : M 6 = 5 / 16 := by
  rw [M]
  norm_num [choose_6_3]

theorem M_8 : M 8 = 35 / 128 := by
  rw [M]
  norm_num [choose_8_4]

theorem M_10 : M 10 = 63 / 256 := by
  rw [M]
  norm_num [choose_10_5]

theorem verschiebung_test (m : ℕ) (hm : m ≤ 2) :
    M (2 * m + 2) = ((2 * m + 1 : ℚ) / (2 * m + 2)) * M (2 * m) := by
  interval_cases m
  · rw [M_2]
    norm_num
  · rw [M_4, M_2]; norm_num
  · rw [M_6, M_4]; norm_num

def T (k : ℕ) (c q : ℚ) : ℚ :=
  3 * sum (range (k + 1)) fun j => (Nat.choose k j : ℚ) * c ^ (k - j) * q ^ j * M (j + 1)
    - (3 / 2) * (k : ℚ) * q * sum (range k) fun i =>
      (Nat.choose (k - 1) i : ℚ) * c ^ (k - 1 - i) * q ^ i * M i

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

theorem linear_test (w3 w4 w5 w6 : ℚ)
    (hA : -(9 / 8 : ℚ) * w3 - (15 / 8 : ℚ) * w5 = 0)
    (hB : -(9 : ℚ) * w3 - 60 * w5 = 0)
    (hC : -(9 / 2 : ℚ) * w4 - (135 / 4 : ℚ) * w6 = 0)
    (hD : -(9 : ℚ) * w4 - (405 / 2 : ℚ) * w6 = 0) :
    w3 = 0 ∧ w4 = 0 ∧ w5 = 0 ∧ w6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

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
