import Lean
import Mathlib


/-
Sondierung B: Entscheidbare Nachbarschaft, Dreidiagonalmatrix und multiplikative Balance.
-/

namespace ProbeB

variable {N : Nat}

theorem b1_expprodukt (n : Real) :
    Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
  rw [← Real.exp_add, add_left_neg (3 * n), Real.exp_zero]

theorem b2_hauptprodukt (beta hbar : Real) (n : Real) :
    Real.exp (3 * n) * (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n))) = hbar ^ 2 * beta / 2 := by
  have h1 : Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
    rw [← Real.exp_add, add_left_neg (3 * n), Real.exp_zero]
  rw [mul_comm (Real.exp (3 * n)) _, ← mul_assoc, h1, mul_one]

def abstand (i j : Fin N) : Nat := max i.val j.val - min i.val j.val

def benachbart (i j : Fin N) : Prop := abstand i j = 1

theorem missumExample1 (i j : Fin N) : Decidable (benachbart i j) := inferInstance

theorem b3_abstand_symm (i j : Fin N) : abstand i j = abstand j i := by
  unfold abstand
  omega

theorem b4_benachbart_symm (i j : Fin N) : benachbart i j <-> benachbart j i := by
  unfold benachbart
  rw [b3_abstand_symm]

def H_diskret (A V : Fin N -> Real) (h : Real) : Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2
  else 0

theorem b5_diag (A V : Fin N -> Real) (h : Real) (i : Fin N) :
    H_diskret A V h i i = -2 * A i / h ^ 2 + V i := by
  simp [H_diskret]

theorem b6_off_yes (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : benachbart i j) : H_diskret A V h i j = A i / h ^ 2 := by
  simp [H_diskret, hij, hb]

theorem b7_off_not (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : ¬ benachbart i j) : H_diskret A V h i j = 0 := by
  simp [H_diskret, hij, hb]

theorem b8_balance (A V : Fin N -> Real) (h : Real) :
    ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [b5_diag, b5_diag]
  · by_cases hb : benachbart i j
    · rw [b6_off_yes A V h i j hij hb,
        b6_off_yes A V h j i (Ne.symm hij) (b4_benachbart_symm.mp hb)]
      ring
    · rw [b7_off_not A V h i j hij hb, b7_off_not A V h j i (Ne.symm hij)
        (fun hh => hb (b4_benachbart_symm.mpr hh))]
      simp

theorem b9_nichtnull (beta hbar : Real) (hbeta : 0 < beta) (hbarpos : 0 < hbar) (n : Real) :
    hbar ^ 2 * beta / 2 * Real.exp (-(3 * n)) ≠ 0 := by
  positivity

end ProbeB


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
