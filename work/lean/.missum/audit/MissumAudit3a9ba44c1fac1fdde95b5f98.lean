import Lean
import Mathlib
/-
Beweis: Pfaffsche Determinante des K=2-Modenblocks, Verträglichkeitsmatrix und Zählgrößen der Kette
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KettenRang
Aussage: Im Paritätssektor epsilon_m = 0 hat der 4x4-Modenblock der Ketten-Klammermatrix für K = 2 die Pfaffsche -p_0^2 u_1^2/8 und die Determinante p_0^4 u_1^4/64, die als Polynom nicht verschwindet (generischer Rang 4 = 2K); die blockdiagonale Verträglichkeitsmatrix mit Blöcken ((0, -m/3), (m/3, 0)) hat für jedes K die Determinante (K!)^2/9^K mit den Werten 1/9, 4/81, 4/81, 64/729 für K = 1 bis 4; die sechs gedruckten Blockdeterminanten sind exakte Quadrate; die Zählgrößen n_W = 1 + K(1+eps_g) und dim = 2(2 + K(1+eps_g) + K(1+eps_m)) geben die Tabellenwerte, und die reduzierte Dimension des getrimmten Modells ist 10 - 2*2 - 2 = 4.
-/



/-!
Ergaenzung zu `KettenRang`: dort ist fuer K = 2 nur ein nicht verschwindender
2x2-Minor des Modenblocks bewiesen, also Rang mindestens 2. Hier wird die volle
Determinante des 4x4-Modenblocks aus denselben geschlossenen Kettenelementen berechnet;
sie ist das Quadrat der Pfaffschen und als Polynom ungleich null. Zusammen mit der
identisch verschwindenden Zeile des Mittelwertelements ist der generische Rang der
5x5-Klammermatrix damit genau 4.

Die Kettenelemente und die Klammer werden in derselben Konvention wie in `KettenRang`
neu angeschrieben (r = P'/3 - p phi', Vergleichsmodell der Abschnitte 19.9 und 19.10).
-/

noncomputable section

namespace KettenPfaffK2

open MvPolynomial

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

/-- Konfigurationen `a_0, a_1, b_1, a_2, b_2, c, u_1, u_2` auf 0 bis 7, Impulse
`P_0, Pi_1, H_1, Pi_2, H_2, p_0, pi_1, pi_2` auf 8 bis 15. -/
def u1 : R := X 6
def u2 : R := X 7
def Pi1 : R := X 9
def H1 : R := X 10
def Pi2 : R := X 11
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
def Cc2 : R := C (2 / 3 : ℚ) * Pi2 - p0 * u2

theorem pb_Cs1_Cc2 : pb Cs1 Cc2 = -(C (1 / 2 : ℚ) * p0 * u1) := by
  unfold pb Cs1 Cc2 H1 Pi2 p0 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem pb_Cc1_Cs2 : pb Cc1 Cs2 = C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * p0 * u1) := by
  unfold pb Cc1 Cs2 Pi1 H2 p0 u1 pi1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem pb_Cc1_Cc2 : pb Cc1 Cc2 = 0 := by
  unfold pb Cc1 Cc2 Pi1 Pi2 p0 u1 u2
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_Cs2_Cc2 : pb Cs2 Cc2 = 0 := by
  unfold pb Cs2 Cc2 H2 Pi2 p0 u1 u2 pi1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

/-- Modenblock der Klammermatrix in der Reihenfolge `sin 1, cos 1, sin 2, cos 2`. -/
def blockK2 : Matrix (Fin 4) (Fin 4) R :=
  !![0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    -(pb Cs1 Cc1), 0, pb Cc1 Cs2, pb Cc1 Cc2;
    -(pb Cs1 Cs2), -(pb Cc1 Cs2), 0, pb Cs2 Cc2;
    -(pb Cs1 Cc2), -(pb Cc1 Cc2), -(pb Cs2 Cc2), 0]

/-- Determinante einer antisymmetrischen 4x4-Matrix: das Quadrat der Pfaffschen
`a12 a34 - a13 a24 + a14 a23`. -/
theorem det_antisymm_vier {S : Type} [CommRing S] (x y z w v t : S) :
    Matrix.det !![0, x, y, z; -x, 0, w, v; -y, -w, 0, t; -z, -v, -t, 0]
      = (x * t - y * v + z * w) ^ 2 := by
  have h1 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h3 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, h1, h2, h3]
  ring

/-- Pfaffsche des Modenblocks: wegen `{C_cos 1, C_cos 2} = {C_sin 2, C_cos 2} = 0`
bleibt nur `{C_sin 1, C_cos 2} {C_cos 1, C_sin 2} = -p_0^2 u_1^2/8`. -/
theorem pfaff_K2 :
    pb Cs1 Cc1 * pb Cs2 Cc2 - pb Cs1 Cs2 * pb Cc1 Cc2 + pb Cs1 Cc2 * pb Cc1 Cs2
      = -(C (1 / 8 : ℚ) * (p0 ^ 2 * u1 ^ 2)) := by
  rw [pb_Cs2_Cc2, pb_Cc1_Cc2, pb_Cs1_Cc2, pb_Cc1_Cs2]
  have h8 : (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) * C (1 / 2 : ℚ) : R) = C (1 / 8 : ℚ) := by
    rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
    exact congrArg C (by norm_num)
  rw [← h8]
  ring

theorem det_blockK2 : Matrix.det blockK2 = C (1 / 64 : ℚ) * (p0 ^ 4 * u1 ^ 4) := by
  unfold blockK2
  rw [det_antisymm_vier, pfaff_K2]
  have h64 : (C (1 / 8 : ℚ) * C (1 / 8 : ℚ) : R) = C (1 / 64 : ℚ) := by
    rw [← MvPolynomial.C_mul]
    exact congrArg C (by norm_num)
  rw [← h64]
  ring

/-- Die Determinante des Modenblocks ist als Polynom nicht null: generisch ist der
Modenblock invertierbar, die Kettenmatrix von K = 2 hat den generischen Rang 4. -/
theorem det_blockK2_ne_zero : Matrix.det blockK2 ≠ 0 := by
  rw [det_blockK2]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact MvPolynomial.C_ne_zero.mpr (by norm_num)
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero 13)
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero 6)

end KettenPfaffK2

namespace KettenKappa

/-- Block der Vertraeglichkeitsmatrix zur Wellenzahl `m + 1`. -/
def kappaBlock (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(((m : ℝ) + 1) / 3); ((m : ℝ) + 1) / 3, 0]

/-- Vertraeglichkeitsmatrix der Ordnung K als Blockdiagonalmatrix. -/
def kappa (K : ℕ) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.blockDiagonal (fun m : Fin K => kappaBlock m)

theorem det_kappaBlock (m : ℕ) : (kappaBlock m).det = (((m : ℝ) + 1) / 3) ^ 2 := by
  simp [kappaBlock, Matrix.det_fin_two]
  ring

theorem prod_range_formel (K : ℕ) :
    ∏ m ∈ Finset.range K, (((m : ℝ) + 1) / 3) ^ 2 = ((K.factorial : ℝ)) ^ 2 / 9 ^ K := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- `|det kappa| = prod_{m=1}^{K} (m/3)^2 = (K!)^2 / 9^K` fuer jede Ordnung K. -/
theorem det_kappa (K : ℕ) : (kappa K).det = ((K.factorial : ℝ)) ^ 2 / 9 ^ K := by
  unfold kappa
  rw [Matrix.det_blockDiagonal]
  simp only [det_kappaBlock]
  rw [Fin.prod_univ_eq_prod_range (fun m => (((m : ℝ) + 1) / 3) ^ 2) K]
  exact prod_range_formel K

theorem det_kappa_werte :
    (kappa 1).det = 1 / 9 ∧ (kappa 2).det = 4 / 81 ∧ (kappa 3).det = 4 / 81 ∧
      (kappa 4).det = 64 / 729 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [det_kappa] <;> norm_num [Nat.factorial]

end KettenKappa

namespace KettenZaehlung

/-- Pfaff-Struktur als Nebenkontrolle: die sechs gedruckten Blockdeterminanten sind
exakte Quadrate. -/
theorem quadrate :
    (324 : ℚ) = 18 ^ 2 ∧ (746496 : ℚ) = 864 ^ 2 ∧ (41264234496 : ℚ) = 203136 ^ 2 ∧
      (848241 / 16 : ℚ) = (921 / 4) ^ 2 ∧ (10458743824 : ℚ) = 102268 ^ 2 ∧
      (576395279477898049 / 64 : ℚ) = (759207007 / 8) ^ 2 := by
  norm_num

def nW (K eg : ℕ) : ℕ := 1 + K * (1 + eg)
def dimPh (K eg em : ℕ) : ℕ := 2 * (2 + K * (1 + eg) + K * (1 + em))

/-- Tabellenwerte (dim, n_W) der sieben Varianten von Abschnitt 19.9. -/
theorem tabelle :
    (dimPh 1 1 0, nW 1 1) = (10, 3) ∧ (dimPh 1 1 1, nW 1 1) = (12, 3) ∧
      (dimPh 2 1 1, nW 2 1) = (20, 5) ∧ (dimPh 3 1 1, nW 3 1) = (28, 7) ∧
      (dimPh 4 1 1, nW 4 1) = (36, 9) ∧ (dimPh 2 1 0, nW 2 1) = (16, 5) ∧
      (dimPh 3 1 0, nW 3 1) = (22, 7) := by
  decide

/-- Bei eps_g = 1 ist `n_W = 2K + 1`; mit Rang `2K` bleibt genau ein ketteninternes
erstklassiges Element, und die Zahl der Zweitklassenpaare ist K. -/
theorem erstklassig_eins (K : ℕ) : nW K 1 - 2 * K = 1 ∧ 2 * K / 2 = K := by
  unfold nW
  omega

/-- Elementzahlen der Reduktionsanweisungen S3 (zwei feste Eichbedingungen) und S4
(2K Eichbedingungen) fuer eps_g = 1. -/
theorem elementzahlen (K : ℕ) : (nW K 1 - 1) + 2 = 2 * K + 2 ∧ (nW K 1 - 1) + 2 * K = 4 * K := by
  unfold nW
  omega

/-- Reduzierte Phasenraumdimension des getrimmten Modells aus Abschnitt 19.8: zehn
Koordinaten, zwei erstklassige und zwei zweitklassige Constraints. -/
theorem reduzierte_dimension : 10 - 2 * 2 - 2 = 4 := by
  norm_num

end KettenZaehlung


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
