import Lean
import Mathlib


/-! Sondatei v6: Determinante einer duennen antisymmetrischen 4x4-Matrix und
    kappa-Eintraege. Arbeitsmittel, wird entfernt. -/

noncomputable section

open MvPolynomial

namespace Sonde

abbrev R := MvPolynomial (Fin 16) ℚ

/-! Konstantenprodukt mit fester Typangabe. -/

theorem hC4 {σ : Type} :
    (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) : MvPolynomial σ ℚ) = C (1 / 4 : ℚ) := by
  rw [← MvPolynomial.C_mul]
  apply MvPolynomial.C_injective
  norm_num

/-! M: Determinante der antisymmetrischen Matrix mit Eintraegen
    x = a_12, y = a_13, z = a_14, w = a_23 und Nullen sonst;
    erwartet (z * w)^2. -/

theorem m1 (x y z w : R) :
    Matrix.det !![(0 : R), x, y, z; -x, 0, w, 0; -y, -w, 0, 0; -z, 0, 0, 0] =
      (z * w) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

theorem m2 (x y z w : R) :
    Matrix.det !![(0 : R), x, y, z; -x, 0, w, 0; -y, -w, 0, 0; -z, 0, 0, 0] =
      (z * w) ^ 2 := by
  simp [Matrix.det_fin_four]
  ring

theorem m3 (x y z w : R) :
    Matrix.det !![(0 : R), x, y, z; -x, 0, w, 0; -y, -w, 0, 0; -z, 0, 0, 0] =
      (z * w) ^ 2 := by
  ring_nf
  ring

/-! K: kappa-Eintraege als formale Ableitungen. -/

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

def u1 : R := X 6
def u2 : R := X 7
def Pi1 : R := X 9
def H1 : R := X 10
def Pi2 : R := X 11
def H2 : R := X 12
def p0 : R := X 13
def pi1 : R := X 14
def pi2 : R := X 15

def Cs1 : R := C (-(1 / 3 : ℚ)) * H1 + pi1 * u2 - C (1 / 2 : ℚ) * pi2 * u1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1
def Cs2 : R := C (-(2 / 3 : ℚ)) * H2 + C (-(1 / 2 : ℚ)) * pi1 * u1
def Cc2 : R := C (2 / 3 : ℚ) * Pi2 - p0 * u2

theorem k_a : d 10 Cs1 = C (-(1 / 3 : ℚ)) := by
  unfold Cs1 H1 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem k_b : d 14 Cs1 = u2 := by
  unfold Cs1 H1 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem k_c : d 11 Cs1 = 0 := by
  unfold Cs1 H1 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem k_d : d 9 Cc1 = C (1 / 3 : ℚ) := by
  unfold Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

theorem k_e : d 15 Cs2 = C (-(1 / 2 : ℚ)) * u1 := by
  unfold Cs2 H2 u1 pi1
  simp [d_X, d_C, d_mul, d_add]

theorem k_f : d 13 Cc2 = -u2 := by
  unfold Cc2 Pi2 u2 p0
  simp [d_X, d_C, d_mul, d_sub]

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
