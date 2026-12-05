import Lean
import Mathlib


/-! Sondatei v2: prueft die endgueltigen Beweismuster fuer
    work/phase6_kettenrang_lean.lean. Nur Arbeitsmittel, wird nach dem Fund entfernt. -/

noncomputable section

open MvPolynomial

namespace Sonde

abbrev R := MvPolynomial (Fin 16) ℚ

def d (i : Fin 16) : R → R := fun p => (pderiv i) p

theorem d_X (i j : Fin 16) : d i (X j) = (if j = i then (1 : R) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C (i : Fin 16) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul (i : Fin 16) (f g : R) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_add (i : Fin 16) (f g : R) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub (i : Fin 16) (f g : R) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem d_neg (i : Fin 16) (f : R) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

/-! T: Nichtnullheit von 2 im Polynomring. -/

theorem t1 : (2 : R) ≠ 0 := by
  intro h
  norm_cast at h

theorem t2 : (2 : R) ≠ 0 := by
  norm_num

theorem t3 : (2 : R) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)

/-! K: Klammer mit rationalen Konstanten. -/

def cv : R := X 5
def u1 : R := X 6
def u2 : R := X 7
def Pi1 : R := X 9
def H1 : R := X 10
def p0 : R := X 13
def pi1 : R := X 14
def pi2 : R := X 15

def pb (f g : R) : R :=
  (d 0 f * d 8 g - d 8 f * d 0 g) +
    (d 1 f * d 9 g - d 9 f * d 1 g) +
    (d 2 f * d 10 g - d 10 f * d 2 g) +
    (d 3 f * d 11 g - d 11 f * d 3 g) +
    (d 4 f * d 12 g - d 12 f * d 4 g) +
    (d 5 f * d 13 g - d 13 f * d 5 g) +
    (d 6 f * d 14 g - d 14 f * d 6 g) +
    (d 7 f * d 15 g - d 15 f * d 7 g)

def Cs1 : R := C (-(1 / 3 : ℚ)) * H1 + pi1 * u2 - C (1 / 2 : ℚ) * pi2 * u1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1

theorem k1 : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

theorem k2 : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem k3 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb Cc1
  simp [d_X, d_C, d_mul, d_sub]

/-! D: Determinante einer antisymmetrischen 4x4-Matrix. -/

theorem d4 {S : Type} [CommRing S] (a b c e f g : S) :
    Matrix.det !![(0 : S), a, b, c; -a, 0, e, f; -b, -e, 0, g; -c, -f, -g, 0] =
      (a * g - b * f + c * e) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_two]
  ring

/-! N: Nichtnullheit eines Monoms mit rationaler Konstanter. -/

theorem n1 : C (1 / 2 : ℚ) * p0 * u1 ≠ 0 := by
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact MvPolynomial.C_ne_zero.mpr (by norm_num : (1 / 2 : ℚ) ≠ 0)
  · exact MvPolynomial.X_ne_zero 13
  · exact MvPolynomial.X_ne_zero 6

theorem n2 : -(C (1 / 2 : ℚ) * p0 * u1) * (C (1 / 4 : ℚ) * p0 * u1) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (by
      refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
      · exact MvPolynomial.C_ne_zero.mpr (by norm_num : (1 / 2 : ℚ) ≠ 0)
      · exact MvPolynomial.X_ne_zero 13
      · exact MvPolynomial.X_ne_zero 6))
    (by
      refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
      · exact MvPolynomial.C_ne_zero.mpr (by norm_num : (1 / 4 : ℚ) ≠ 0)
      · exact MvPolynomial.X_ne_zero 13
      · exact MvPolynomial.X_ne_zero 6)

end Sonde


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
