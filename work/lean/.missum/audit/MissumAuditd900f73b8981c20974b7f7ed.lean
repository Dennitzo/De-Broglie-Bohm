import Lean
import Mathlib


/-! Sondatei: sucht funktionierende Taktiken fuer Konstanten-Arithmetik im Polynomring
    MvPolynomial (Fin 16) ℚ und fuer Determinanten konstanten Klammermatrizen.
    Nach dem Fund werden die Muster in work/phase6_kettenrang_lean.lean uebernommen;
    diese Datei ist nur Arbeitsmittel und wird nach dem Fund entfernt. -/

noncomputable section

open MvPolynomial

namespace Sonde

abbrev R := MvPolynomial (Fin 16) ℚ

/-! Batterie partieller Ableitungen ( Muster aus phase5_kettenklammer_lean.lean ) -/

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

theorem d_one (i : Fin 16) : d i (1 : R) = 0 := by
  unfold d
  exact pderiv_one

theorem d_zero (i : Fin 16) : d i (0 : R) = 0 := by
  unfold d
  simp

/-! Koordinaten der Familie K = 2 -/

def a1 : R := X 1
def b1 : R := X 2
def cv : R := X 5
def u1 : R := X 6
def u2 : R := X 7
def Pi1 : R := X 9
def H1 : R := X 10
def Pi2 : R := X 11
def H2 : R := X 12
def p0 : R := X 13
def pi1 : R := X 14
def pi2 : R := X 15

/-! P6: Zweierlei Nachweis, dass 2 im Polynomring nicht null ist. -/

theorem p6a : (2 : R) ≠ 0 := two_ne_zero₀

theorem p6b : (2 : R) ≠ 0 := by
  intro h
  norm_cast at h
  exact (by norm_num : (2 : ℚ) ≠ 0) h

/-! P8: Strukturlemma zur Determinante antisymmetrischer Matrizen ungerader Ordnung. -/

theorem det_antisymm_odd {S : Type} [CommRing S] [IsDomain S] {k : ℕ}
    (hne : (2 : S) ≠ 0)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) S) (h : A.transpose = -A) :
    A.det = 0 := by
  have hp : (-1 : S) ^ Fintype.card (Fin (2 * k + 1)) = -1 := by
    rw [Fintype.card_fin, pow_add, pow_mul, pow_two]
    simp
  have hsum : A.det + A.det = 0 := by
    calc A.det + A.det = A.det + -A.det := congrArg (fun x => A.det + x)
      (by rw [← Matrix.det_transpose, h, Matrix.det_neg, hp])
    _ = 0 := by abel
  have htwo : (2 : S) * A.det = 0 := by
    rw [two_mul]
    exact hsum
  cases eq_zero_or_eq_zero_of_mul_eq_zero htwo with
  | inl hz => exact absurd hz hne
  | inr hh => exact hh

/-! P1/P2: Determinante und Nichtnullheit einer 2x2-Matrix mit rationalen Konstanten. -/

def kap1 : Matrix (Fin 2) (Fin 2) R := !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0]

theorem p1a : Matrix.det kap1 = C (1 / 9 : ℚ) := by
  rw [kap1, Matrix.det_fin_two]
  simp only [mul_zero, zero_mul, sub_zero]
  rw [← MvPolynomial.C_mul]
  exact congrArg C (by norm_num)

theorem p1b : Matrix.det kap1 = C (1 / 9 : ℚ) := by
  rw [kap1]
  norm_num

theorem p1c : Matrix.det kap1 = C (1 / 9 : ℚ) := by
  rw [kap1]
  polyrith

theorem p2a : Matrix.det kap1 ≠ 0 := by
  rw [p1a]
  exact MvPolynomial.C_ne_zero (by norm_num : (1 / 9 : ℚ) ≠ 0)

theorem p2b : IsUnit kap1 := by
  refine Matrix.isUnit_of_det_isUnit ?_
  rw [p1a]
  exact isUnit_of_ne_zero (MvPolynomial.C_ne_zero (by norm_num : (1 / 9 : ℚ) ≠ 0))

/-! P7/P7d: Determinante einer 4x4-Matrix mit rationalen Konstanten. -/

def kap2 : Matrix (Fin 4) (Fin 4) R :=
  !![0, C (-(1 / 3 : ℚ)), 0, 0;
    C (1 / 3 : ℚ), 0, 0, 0;
    0, 0, 0, C (-(2 / 3 : ℚ));
    0, 0, C (2 / 3 : ℚ), 0]

theorem p7a : Matrix.det kap2 = C (4 / 81 : ℚ) := by
  rw [kap2]
  polyrith

theorem p7b : Matrix.det kap2 = C (4 / 81 : ℚ) := by
  rw [kap2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-! P9: Klammerausdruck mit rationalen Konstanten, Geschlossenheit gegen die
    symbolische Referenzrechnung. -/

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

theorem p9a : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

theorem p9b : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1
  polyrith

theorem p9c : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb Cc1
  simp [d_X, d_C, d_mul, d_sub]

/-! P10: Eintraege der kappa-Matrix als Ableitungen. -/

theorem p10a : d 10 Cs1 = C (-(1 / 3 : ℚ)) := by
  unfold Cs1
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem p10b : d 14 Cs1 = u2 := by
  unfold Cs1
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem p10c : d 15 Cs1 = -C (1 / 2 : ℚ) * u1 := by
  unfold Cs1
  simp [d_X, d_C, d_mul, d_add, d_sub]

theorem p10d : d 9 Cc1 = C (1 / 3 : ℚ) := by
  unfold Cc1
  simp [d_X, d_C, d_mul, d_sub]

theorem p10e : d 11 Cs1 = 0 := by
  unfold Cs1
  simp [d_X, d_C, d_mul, d_add, d_sub]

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
