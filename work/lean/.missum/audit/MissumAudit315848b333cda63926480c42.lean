import Lean
import Mathlib


/-
Sondierung C: Divisionsumformungen, gewichtete Symmetrie per linear_kombination,
Summenvertauschung und Stern-Identitaet.
-/

namespace ProbeC

variable {N : Nat}

def abstand (i j : Fin N) : Nat := max i.val j.val - min i.val j.val

def benachbart (i j : Fin N) : Prop := abstand i j = 1

def H_diskret (A V : Fin N -> Real) (h : Real) : Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2
  else 0

theorem c1_eqdiv (mu c A : Real) (hA : A ≠ 0) (hmu : mu * A = c) : mu = c / A :=
  (eq_div_iff hA).mpr hmu

theorem c2_gewichtet (A V : Fin N -> Real) (h : Real) (hA : ∀ i, A i ≠ 0) (c : Real)
    (hbal : ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i) :
    ∀ i j, (c / A i) * H_diskret A V h i j = (c / A j) * H_diskret A V h j i := by
  intro i j
  have hbalij := hbal i j
  field_simp [hA i, hA j]
  linear_combination (norm := ring) c * hbalij

theorem c3_im_reell (c : Real) (e : Complex) (he : e.im = 0) : (c * e).re = c * e.re := by
  simp [Complex.mul_re, he]

theorem c4_im_null (c : Real) (e : Complex) (he : e.im = 0) : ((c : Complex) * Complex.I * e).re = 0 := by
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem c5_sum_comm :
    (Finset.sum Finset.range 3 (fun i => Finset.sum Finset.range 3 (fun j => (i : Real) * j)))
      = Finset.sum Finset.range 3 (fun j => Finset.sum Finset.range 3 (fun i => (i : Real) * j)) := by
  rw [Finset.sum_comm]

theorem c6_mul_conj (x y : Complex) : ((y - x) * star (y + x)).re =
    (y * star y - x * star x).re := by
  rw [Complex.mul_conj, Complex.mul_conj]
  ring_nf

end ProbeC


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
