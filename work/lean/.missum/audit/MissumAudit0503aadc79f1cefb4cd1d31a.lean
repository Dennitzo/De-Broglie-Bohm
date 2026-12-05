import Lean
import Mathlib


/-
Sondierung E: Produktidentitaet ohne add_left_neg, entscheidbare Nachbarschaft
ueber Nat.max und Nat.min, gewichtete Symmetrie ohne Fallunterscheidung.
-/

namespace ProbeE

variable {N : Nat}

theorem e1_expprodukt (n : Real) :
    Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
  rw [Real.exp_neg (3 * n)]
  field_simp [Real.exp_ne_zero (3 * n)]

theorem e2_hauptprodukt (beta hbar : Real) (n : Real) :
    Real.exp (3 * n) * (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n))) = hbar ^ 2 * beta / 2 := by
  have h1 : Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
    rw [Real.exp_neg (3 * n)]
    field_simp [Real.exp_ne_zero (3 * n)]
  rw [mul_comm (Real.exp (3 * n)) _, mul_assoc, h1, mul_one]

def abstand (i j : Fin N) : Nat := Nat.max i.val j.val - Nat.min i.val j.val

theorem e3_abstand_symm (i j : Fin N) : abstand i j = abstand j i := by
  unfold abstand
  rw [Nat.max_comm, Nat.min_comm]

def benachbart (i j : Fin N) : Prop := abstand i j = 1

instance (i j : Fin N) : Decidable (benachbart i j) := Nat.decEq (abstand i j) 1

theorem e4_benachbart_symm (i j : Fin N) : benachbart i j <-> benachbart j i := by
  unfold benachbart
  rw [e3_abstand_symm]

noncomputable def H_diskret (A V : Fin N -> Real) (h : Real) :
    Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2
  else 0

theorem e5_diag (A V : Fin N -> Real) (h : Real) (i : Fin N) :
    H_diskret A V h i i = -2 * A i / h ^ 2 + V i := by
  simp [H_diskret]

theorem e6_off_yes (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : benachbart i j) : H_diskret A V h i j = A i / h ^ 2 := by
  simp [H_diskret, hij, hb]

theorem e7_off_not (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : ¬ benachbart i j) : H_diskret A V h i j = 0 := by
  simp [H_diskret, hij, hb]

theorem e8_balance (A V : Fin N -> Real) (h : Real) :
    ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [e5_diag, e5_diag]
  · by_cases hb : benachbart i j
    · rw [e6_off_yes A V h i j hij hb,
        e6_off_yes A V h j i (Ne.symm hij) (e4_benachbart_symm.mp hb)]
      ring
    · rw [e7_off_not A V h i j hij hb, e7_off_not A V h j i (Ne.symm hij)
        (fun hh => hb (e4_benachbart_symm.mpr hh))]
      simp

theorem e9_gewichtet (A V mu : Fin N -> Real) (h c : Real) (hA : ∀ i, A i ≠ 0)
    (hmu : ∀ i, mu i * A i = c)
    (hbal : ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i) :
    ∀ i j, mu i * H_diskret A V h i j = mu j * H_diskret A V h j i := by
  intro i j
  have hi : mu i = c / A i := (eq_div_iff (hA i)).mpr (hmu i)
  have hj : mu j = c / A j := (eq_div_iff (hA j)).mpr (hmu j)
  rw [hi, hj]
  have hbalij := hbal i j
  field_simp [hA i, hA j]
  linear_combination (norm := ring) c * hbalij

theorem e10_reduziert (beta hbar : Real) (hbeta : 0 < beta) (hbarpos : 0 < hbar)
    (n : Fin N -> Real) (V : Fin N -> Real) :
    let A := fun i => hbar ^ 2 * beta / 2 * Real.exp (-(3 * n i))
    let mu := fun i => Real.exp (3 * n i)
    ∀ i j, mu i * H_diskret A V 1 i j = mu j * H_diskret A V 1 j i := by
  intro A mu i j
  refine e9_gewichtet A V mu 1 (hbar ^ 2 * beta / 2) ?_ ?_ ?_
  · intro i
    positivity
  · intro i
    exact e2_hauptprodukt beta hbar (n i)
  · exact e8_balance A V 1

theorem e11_nichtnull (beta hbar : Real) (hbeta : 0 < beta) (hbarpos : 0 < hbar) (n : Real) :
    hbar ^ 2 * beta / 2 * Real.exp (-(3 * n)) ≠ 0 := by
  positivity

end ProbeE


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
