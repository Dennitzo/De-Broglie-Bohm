import Lean
import Mathlib


/-
Sondierung von Taktiken und Satznamen fuer die eigentliche Beweisdatei.
Diese Datei enthaelt nur isolierte Testbehauptungen ohne fachlichen Gehalt.
-/

namespace Probe

variable {N : Nat}

theorem t1_normSq (x y : Complex) :
    normSq (y) - normSq (x) = ((y - x) * star (y + x)).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [Complex.normSq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem t2_re_sum (f : Fin N -> Complex) :
    (Finset.sum Finset.univ f).re = Finset.sum Finset.univ (fun i => (f i).re) := by
  simpa using (Complex.reAddHom.map_sum f)

theorem t3_star_sum (f : Fin N -> Complex) :
    star (Finset.sum Finset.univ f) = Finset.sum Finset.univ (fun i => star (f i)) := by
  simpa using (starRingEnd Complex).map_sum f

theorem t4_expprodukt (n : Real) :
    Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
  rw [← Real.exp_add, add_left_neg (3 * n), Real.exp_zero]

theorem t5_hauptprodukt (beta hbar : Real) (n : Real) :
    Real.exp (3 * n) * (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n))) = hbar ^ 2 * beta / 2 := by
  have h1 : Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
    rw [← Real.exp_add, add_left_neg (3 * n), Real.exp_zero]
  rw [mul_comm (Real.exp (3 * n)) _, <- mul_assoc, h1, mul_one]

def abstand (i j : Fin N) : Nat := max i.val j.val - min i.val j.val

def benachbart (i j : Fin N) : Prop := abstand i j = 1

theorem missumExample1 (i j : Fin N) : Decidable (benachbart i j) := inferInstance

theorem t6_abstand_symm (i j : Fin N) : abstand i j = abstand j i := by
  unfold abstand
  omega

theorem t6b_benachbart_symm (i j : Fin N) : benachbart i j <-> benachbart j i := by
  unfold benachbart
  rw [t6_abstand_symm]

def H_diskret (A V : Fin N -> Real) (h : Real) : Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2
  else 0

theorem t7_diag (A V : Fin N -> Real) (h : Real) (i : Fin N) :
    H_diskret A V h i i = -2 * A i / h ^ 2 + V i := by
  simp [H_diskret]

theorem t7b_off_yes (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i <> j) (hb : benachbart i j) : H_diskret A V h i j = A i / h ^ 2 := by
  simp [H_diskret, hij, hb]

theorem t7c_off_not (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i <> j) (hb : ¬ benachbart i j) : H_diskret A V h i j = 0 := by
  simp [H_diskret, hij, hb]

theorem t8_balance (A V : Fin N -> Real) (h : Real) :
    ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [t7_diag, t7_diag]
  · by_cases hb : benachbart i j
    · rw [t7b_off_yes A V h i j hij hb,
        t7b_off_yes A V h j i (Ne.symm hij) (t6b_benachbart_symm.mp hb)]
      ring
    · rw [t7c_off_not A V h i j hij hb, t7c_off_not A V h j i (Ne.symm hij)
        (fun hh => hb (t6b_benachbart_symm.mpr hh))]
      simp

theorem t9_div (a c : Real) (ha : a <> 0) : a = c / a * a := by
  field_simp

theorem t10_eqdiv (mu c A : Real) (hA : A <> 0) (hmu : mu * A = c) : mu = c / A :=
  (eq_div_iff hA).mpr hmu

theorem missumExample2 (c : Real) (e : Complex) (he : e.im = 0) : (c * e).re = c * e.re := by
  simp [Complex.mul_re, he]

theorem missumExample3 (A V : Fin N -> Real) (h : Real) (hA : ∀ i, A i <> 0) (c : Real)
    (e : ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i) :
    ∀ i j, (c / A i) * H_diskret A V h i j = (c / A j) * H_diskret A V h j i := by
  intro i j
  have hbal := e i j
  field_simp [hA i, hA j]
  linear_combination (norm := ring) c * hbal

theorem missumExample4 (beta hbar : Real) (hbeta : 0 < beta) (hbarpos : 0 < hbar) (n : Real) :
    hbar ^ 2 * beta / 2 * Real.exp (-(3 * n)) ≠ 0 := by
  positivity

theorem t11_congrStar (T : Complex) (hT : T = star T) : T.im = 0 := by
  have hz := congrArg Complex.im hT
  rw [Complex.star_def, Complex.conj_im] at hz
  linarith

theorem missumExample5 (i j : Nat) :
    (Finset.sum Finset.range 3 (fun i => Finset.sum Finset.range 3 (fun j => (i : Real) * j)))
      = Finset.sum Finset.range 3 (fun j => Finset.sum Finset.range 3 (fun i => (i : Real) * j)) := by
  rw [Finset.sum_comm]

theorem t12_mul_sum (a : Complex) (f : Fin N -> Complex) :
    a * Finset.sum Finset.univ f = Finset.sum Finset.univ (fun i => a * f i) := by
  rw [Finset.mul_sum]

theorem missumExample6 (x y : Complex) : ((y - x) * star (y + x)).re =
    (y * star y - x * star x).re := by
  rw [Complex.mul_conj, Complex.mul_conj]
  ring_nf

end Probe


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
