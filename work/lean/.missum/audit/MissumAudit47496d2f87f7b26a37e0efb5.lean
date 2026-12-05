import Lean
import Mathlib


/-! Sondatei: Sucht funktionierende Taktiken fuer Konstanten-Arithmetik im Polynomring
    MvPolynomial sigma Q. Nach dem Fund werden die Muster in
    work/phase6_kettenrang_lean.lean uebernommen; diese Datei ist nur Arbeitsmittel. -/

noncomputable section
open MvPolynomial

namespace Sonde

abbrev R := MvPolynomial (Fin 10) Q

@[simp] def a0 : R := X 0
@[simp] def u1 : R := X 4
@[simp] def Pi1 : R := X 6
@[simp] def H1 : R := X 7
@[simp] def p0 : R := X 8

/-- Determinante einer Explizit angeschriebenen 2x2-Matrix mit rationalen Konstanten. -/
def kap1 : Matrix (Fin 2) (Fin 2) R := !![0, C (-(1 / 3 : Q)); C (1 / 3 : Q), 0]

/- P1: Wert der Determinante. -/

theorem p1a : Matrix.det kap1 = C (1 / 9 : Q) := by
  rw [kap1, Matrix.det_fin_two]
  simp
  rw [← MvPolynomial.C_mul, (show (3 : Q)⁻¹ * (3 : Q)⁻¹ = (9 : Q)⁻¹ by norm_num)]

theorem p1b : Matrix.det kap1 = C (1 / 9 : Q) := by
  rw [kap1, Matrix.det_fin_two]
  norm_num

theorem p1c : Matrix.det kap1 = C (1 / 9 : Q) := by
  rw [kap1, Matrix.det_fin_two]
  simp [MvPolynomial.C_mul]

theorem p1d : Matrix.det kap1 = C (1 / 9 : Q) := by
  rw [kap1, Matrix.det_fin_two]
  simp
  ring

theorem p1e : Matrix.det kap1 = C (1 / 9 : Q) := by
  rw [kap1]
  simp

/- P2: Nichtnullheit der Determinante. -/

theorem p2a : Matrix.det kap1 ≠ 0 := by
  rw [p1a]
  intro h
  exact (by norm_num : (1 / 9 : Q) ≠ 0) (MvPolynomial.C_injective (by simpa using h))

theorem p2b : Matrix.det kap1 ≠ 0 := by
  rw [p1a]
  exact MvPolynomial.C_ne_zero (by norm_num : (1 / 9 : Q) ≠ 0)

theorem p2c : Matrix.det kap1 ≠ 0 := by
  rw [p1a, ← MvPolynomial.C_0]
  exact MvPolynomial.C_injective.ne (by norm_num : (1 / 9 : Q) ≠ (0 : Q))

theorem p2d : Matrix.det kap1 ≠ 0 := by
  rw [p1a]
  norm_num

theorem p2e : Matrix.det kap1 ≠ 0 := by
  rw [kap1, Matrix.det_fin_two]
  simp

/- P3: AC-Umordnung von Monomen mit Konstanten. -/

theorem p3a : X 4 * (C (1 / 2 : Q) * X 8) = C (1 / 2 : Q) * X 8 * X 4 := by
  ac_rfl

theorem p3b : X 4 * (C (1 / 2 : Q) * X 8) = C (1 / 2 : Q) * X 8 * X 4 := by
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem p3c : X 4 * (C (1 / 2 : Q) * X 8) = C (1 / 2 : Q) * X 8 * X 4 := by
  ring

/- P4: Zusammenfassen rationaler Konstanten unter C. -/

theorem p4a : C (2 : Q)⁻¹ * X 9 * (X 4 * C (2 : Q)⁻¹) = C (4 : Q)⁻¹ * X 9 * X 4 := by
  rw [(show (4 : Q)⁻¹ = (2 : Q)⁻¹ * (2 : Q)⁻¹ by norm_num), MvPolynomial.C_mul]
  ac_rfl

theorem p4b : C (2 : Q)⁻¹ * X 9 * (X 4 * C (2 : Q)⁻¹) = C (4 : Q)⁻¹ * X 9 * X 4 := by
  simp only [← MvPolynomial.C_mul]
  rw [(show (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ by norm_num)]

/- P5: Zweierlei Nichtnullheit eines Monoms. -/

theorem p5a : (C (1 / 8 : Q) : R) * p0 * u1 * p0 * u1 ≠ 0 := by
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
  · exact MvPolynomial.C_ne_zero (by norm_num : (1 / 8 : Q) ≠ 0)
  · exact MvPolynomial.X_ne_zero _
  · exact MvPolynomial.X_ne_zero _
  · exact MvPolynomial.X_ne_zero _

theorem p5b : (C (1 / 8 : Q) : R) * p0 * u1 * p0 * u1 ≠ 0 := by
  intro h
  have hq : (1 / 8 : Q) = 0 := by
    have h1 := congrArg (MvPolynomial.eval fun _ => (0 : Q)) h
    simpa [MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_mul] using h1
  exact (by norm_num : (1 / 8 : Q) ≠ 0) hq

/- P6: Zweierlei Nachweis, dass `2` im Polynomring nicht null ist. -/

theorem p6a : (2 : R) ≠ 0 := by
  intro h
  norm_cast at h
  exact (by norm_num : (2 : Q) ≠ 0) h

theorem p6b : (2 : R) ≠ 0 := by
  simp

theorem p6c : (2 : R) ≠ 0 := two_ne_zero₀

/- P7: Determinante einer 4x4-Matrix mit rationalen Konstanten. -/

def kap2 : Matrix (Fin 4) (Fin 4) R :=
  !![0, C (-(1 / 3 : Q)), 0, 0;
    C (1 / 3 : Q), 0, 0, 0;
    0, 0, 0, C (-(2 / 3 : Q));
    0, 0, C (2 / 3 : Q), 0]

theorem p7a : Matrix.det kap2 = C (4 / 81 : Q) := by
  rw [kap2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem p7b : Matrix.det kap2 = C (4 / 81 : Q) := by
  rw [kap2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, ← MvPolynomial.C_mul]
  rw [(show (3 : Q)⁻¹ * (3 : Q)⁻¹ * (3 : Q)⁻¹ * (3 : Q)⁻¹ = (81 : Q)⁻¹ by norm_num),
      (show (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ by norm_num)]

theorem p7c : Matrix.det kap2 = C (4 / 81 : Q) := by
  rw [kap2]
  simp [Matrix.det_fin_four]

theorem p7d : Matrix.det kap2 ≠ 0 := by
  rw [p7a]
  exact MvPolynomial.C_ne_zero (by norm_num : (4 / 81 : Q) ≠ 0)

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
