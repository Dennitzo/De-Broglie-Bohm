import Lean
import Mathlib


/-! Sondatei v5: Abschlussmuster fuer Klammern und Determinanten. Arbeitsmittel. -/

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

/-! Hilfslemma: rationale Konstanten zusammenziehen. -/

theorem hC4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) :=
  (MvPolynomial.C_mul (1 / 2 : ℚ) (1 / 2 : ℚ)).trans
    (congrArg C (by norm_num : (1 / 2 : ℚ) * (1 / 2 : ℚ) = (1 / 4 : ℚ)))

def cv : R := X 5
def u1 : R := X 6
def u2 : R := X 7
def Pi1 : R := X 9
def H1 : R := X 10
def H2 : R := X 12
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
def Cs2 : R := C (-(2 / 3 : ℚ)) * H2 + C (-(1 / 2 : ℚ)) * pi1 * u1

theorem q7b : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1 H1 Pi1 p0 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem q9b : pb Cs1 Cs2 = C (1 / 2 : ℚ) * pi1 * u2 + C (1 / 4 : ℚ) * pi2 * u1 := by
  unfold pb Cs1 Cs2 H1 H2 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg, hC4]

/-! Determinante einer Explizit angeschriebenen 2x2-Matrix und Nichtnullheit. -/

def kap1 : Matrix (Fin 2) (Fin 2) R := !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0]

theorem q10 : Matrix.det kap1 = C (1 / 9 : ℚ) := by
  rw [kap1, Matrix.det_fin_two]
  simp
  rw [← MvPolynomial.C_mul (a := (1 / 3 : ℚ)) (b := (1 / 3 : ℚ))]
  exact congrArg C (by norm_num)

theorem q11 : Matrix.det kap1 ≠ 0 := by
  rw [q10]
  exact MvPolynomial.C_ne_zero.mpr (by norm_num : (1 / 9 : ℚ) ≠ 0)

/-! Determinantenvanishing ueber eine Nullzeile, sowie das Strukturlemma
    fuer antisymmetrische Matrizen ungerader Ordnung. -/

theorem q12 {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
    (A : Matrix n n S) (i : n) (h : ∀ j, A i j = 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero ?_
  intro sigma _
  have hprod : (∏ k, A (sigma k) k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (sigma.symm i)) (by simpa using h (sigma.symm i))
  rw [hprod, smul_zero]

theorem q13 {S : Type} [CommRing S] [IsDomain S] {k : ℕ} (hne : (2 : S) ≠ 0)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) S) (h : A.transpose = -A) :
    A.det = 0 := by
  have hp : (-1 : S) ^ Fintype.card (Fin (2 * k + 1)) = -1 := by
    rw [Fintype.card_fin, pow_add, pow_mul, pow_two]
    simp
  have h1 : A.det = -A.det := by
    rw [← Matrix.det_transpose, h, Matrix.det_neg, hp]
    simp
  have htwo : (2 : S) * A.det = 0 := by
    rw [two_mul, ← h1]
    abel
  cases eq_zero_or_eq_zero_of_mul_eq_zero htwo with
  | inl hz => exact absurd hz hne
  | inr hh => exact hh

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
