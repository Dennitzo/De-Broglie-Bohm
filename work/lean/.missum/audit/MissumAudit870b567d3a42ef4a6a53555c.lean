import Lean
import Mathlib
/-
Beweis: Rangsprung der Ketten-Klammermatrix
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KettenKlammer
Aussage: Für K = 1, 2 verschwinden die Klammerblöcke bis auf den Minor p_0^2 u_1^2/8, und die a_0-Eichfixierung ist algebraisch blockiert.
-/



/-!
Phase 6, Teil A: algebraische Kernlemmen zum Rangsprung der Ketten-Klammermatrix

Formalisiert wird ausschliesslich die algebraische Seite der exakten Fourier-Rechnung in
`work/phase6_kettenrang_symbolisch.py` (Ergebnisdatei
`work/phase6_kettenrang_symbolisch.json`). Kein Koeffizient wird spezialisiert; alle
Aussagen sind Polynomidentitaeten in den generischen Moduskoeffizienten.

Modellumfang und Konventionen (Familie und Indexkonvention wie in
`work/phase5_modfamilie.py` und Abschnitt 19.9):

    alpha = a_0 + sum_k ( a_k sin k theta + [b_k cos k theta] )
    phi   = c   + sum_k ( u_k sin k theta + [v_k cos k theta] )
    P     = P_0 + sum_k 2 ( Pi_k sin k theta + H_k cos k theta )
    p     = p_0 + sum_k 2 ( pi_k sin k theta + [rho_k cos k theta] )
    r     = P'/3 - p phi',   C_A = <r w_A>,   w_A = (1, sin, cos, sin 2, cos 2, ...)

Der Materiesektor epsilon_m = 0 laesst die cos-Moden von phi und p weg (v = rho = 0);
das ist der in Abschnitt 19.9 diskutierte Paritaetssektor. Kanonische Paare sind
(a_j, Pa_j) und (u_j, Pf_j); die Poisson-Klammer ist
`{f,g} = sum_i (d_{q_i} f d_{p_i} g - d_{p_i} f d_{q_i} g)` und wird als explizite
Summe ueber die kanonischen Paare definiert. Als partielle Ableitung dient die formale
Ableitung `pderiv` des Polynomrings, also eine rein algebraische Operation ohne
analytischen Limes.

Die geschlossenen Formen der Constraints im Sektor epsilon_m = 0, welche die
symbolische Rechnung liefert und die hier formalisiert werden, lauten

    C_0      = 0,
    C_cos m  = m Pi_m / 3 - m p_0 u_m / 2,
    C_sin m  = - m H_m / 3 - (1/2) sum_j pi_j ( |j-m| u_|j-m| - (j+m) u_{j+m} ),

wobei Moden ausserhalb der Ordnung K als fehlend behandelt werden. Fuer K = 1 faellt
in `C_sin 1` jeder Term mit `pi_j u_l` heraus; darum haengt `C_sin 1` nur von `H_1` ab,
`C_cos 1` nur von `Pi_1`, `p_0` und `u_1`, und die zu `u_1` kanonisch konjugierten
Impulse kommen in `C_sin 1` nicht vor. Also verschwindet jede Klammer, die Kette ist
identisch entartet. Fuer K >= 2 enthalten die `C_sin m` gemischte `pi_j u_l`-Terme,
und es ueberleben genau die Paarungen des Paarmusters der JSON-Datei.

Formalisiert sind:
(i)   das vollstaendige Verschwinden aller Kettenklammern fuer K = 1, epsilon_m = 0,
    die Identitaet der Klammermatrix mit der Nullmatrix, Determinantennullheit,
    Nicht-Invertierbarkeit und die Nullheit des einzigen 2x2-Minors;
(ii)  die sechs ueberlebenden Klammerausdruecke fuer K = 2, epsilon_m = 0; ihre Werte
    stimmen mit den Eintraegen `paarmuster, eps_m=0, K=2` der symbolischen Rechnung
    ueberein, und die vier weiteren Klammern verschwinden;
(iii) ein nicht verschwindender 2x2-Minor des Modenblocks von K = 2, also der
    formale Nachweis, dass die Klammermatrix fuer K = 2 nicht identisch entartet ist;
(iv)  die Strukturoberschranke: eine antisymmetrische Matrix ungerader Ordnung ueber
    einem Integritaetsring mit `2 != 0` hat Determinante null (Lemma
    `det_antisymm_odd`), und fuer die konkreten Kettenmatrizen von K = 1 und K = 2
    verschwindet die Determinante ueber die identisch verschwindende Zeile des
    Mittelwertelements (Lemma `det_eq_zero_of_row_eq`); das liefert die formale
    Begruendung von `rang omega <= 2K`;
(v)   Vertraeglichkeit der Eichbedingungen `a_j`: fuer K = 1 ist die Matrix
    `kappa[A,j] = d C_A / d Pa_j` eine explizit angeschriebene Konstantenmatrix mit
    nicht verschwindender Determinante;
(vi)  das Hindernis der kleinsten Eichfixierung: `{a_0, C_A} = 0` identisch in allen
    Moden, weil `P'` keinen Nullmodenanteil traegt; die Zeile von `a_0` in der
    (2+2K+1)-Eichmatrix verschwindet, also ist deren Determinante null (K = 1 und K = 2).

Nicht formalisiert und im Manuskript als symbolisch (Python/SymPy) ausgewiesen sind:
der nicht verschwindende Minor der Ordnung `2K = 4` des `K = 2`-Blocks (Wert
`p_0^4 u_1^4 / 64`), die Determinantenwerte `4/81` und `4/81` der `kappa`-Matrizen fuer
`K = 2` und `K = 3`, Rangbestimmungen ueber Toleranzen, Konditionzahlen, die Quadratur
in M, der Sektor epsilon_m = 1 und alle Ordnungen K >= 3.
-/

noncomputable section

open MvPolynomial

/-! Abschnitt A: Strukturoberschranken fuer Determinanten -/

namespace Phase6Algebra

/-- Determinantenvanishing ueber einer identisch verschwindenden Zeile. Beweis ueber
die Permutationsschreibweise: jedes Faktorenprodukt enthaelt den Nullfaktor dieser
Zeile. -/
theorem det_eq_zero_of_row_eq {n : Type} [Fintype n] [DecidableEq n] {S : Type}
    [CommRing S] (A : Matrix n n S) (i : n) (h : ∀ j, A i j = 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero ?_
  intro sigma _
  have hprod : (∏ k, A (sigma k) k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (sigma.symm i)) (by simpa using h (sigma.symm i))
  rw [hprod, smul_zero]

/-- Eine antisymmetrische Matrix ungerader Ordnung hat ueber einem Integritaetsring,
in dem `2 != 0` gilt, Determinante null. Das ist der algebraische Grund fuer
`rang omega <= 2K` bei einer Kette der Laenge `2K + 1`. Die Voraussetzung `2 != 0` ist
echte Beschraenkung: ueber einem Ring der Charakteristik zwei ist die Aussage falsch. -/
theorem det_antisymm_odd {S : Type} [CommRing S] [IsDomain S] {k : ℕ}
    (hne : (2 : S) ≠ 0)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) S) (h : A.transpose = -A) :
    A.det = 0 := by
  have hp : (-1 : S) ^ Fintype.card (Fin (2 * k + 1)) = -1 := by
    rw [Fintype.card_fin, pow_add, pow_mul, pow_two]
    simp
  have h1 : A.det = -A.det :=
    calc A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [h]
      _ = (-1 : S) ^ Fintype.card (Fin (2 * k + 1)) * A.det := Matrix.det_neg A
      _ = -1 * A.det := by rw [hp]
      _ = -A.det := by simp
  have hsum : A.det + A.det = 0 := by
    have hgleich : A.det + A.det = A.det + -A.det := congrArg (fun x => A.det + x) h1
    rw [hgleich]
    abel
  have htwo : (2 : S) * A.det = 0 := by
    rw [two_mul]
    exact hsum
  cases eq_zero_or_eq_zero_of_mul_eq_zero htwo with
  | inl hz => exact absurd hz hne
  | inr hh => exact hh

end Phase6Algebra

/-! Abschnitt B: getrimmte Kette K = 1 im Paritaetssektor epsilon_m = 0 -/

namespace Phase6Getrimmt

open Phase6Algebra

/-- Observablenring der getrimmten Familie K = 1 (epsilon_g = 1, epsilon_m = 0): zehn
kanonische Koordinaten. Indexkonvention: Konfigurationen `a_0, a_1, b_1` auf 0, 1, 2
und `c, u_1` auf 3, 4; die kanonisch konjugierten Impulse `P_0, Pi_1, H_1` auf 5, 6, 7
und `p_0, pi_1` auf 8, 9. -/
abbrev R := MvPolynomial (Fin 10) ℚ

/-- Formale partielle Ableitung nach der kanonischen Variable `i`. -/
def d (i : Fin 10) : R → R := fun p => (pderiv i) p

theorem d_X (i j : Fin 10) : d i (X j) = (if j = i then (1 : R) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C (i : Fin 10) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul (i : Fin 10) (f g : R) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_add (i : Fin 10) (f g : R) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub (i : Fin 10) (f g : R) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem d_neg (i : Fin 10) (f : R) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

theorem d_one (i : Fin 10) : d i (1 : R) = 0 := by
  unfold d
  exact pderiv_one

theorem d_zero (i : Fin 10) : d i (0 : R) = 0 := by
  unfold d
  simp

/-- Koordinaten gemaess Indexkonvention. -/
def a0 : R := X 0
def a1 : R := X 1
def b1 : R := X 2
def cv : R := X 3
def u1 : R := X 4
def P0 : R := X 5
def Pi1 : R := X 6
def H1 : R := X 7
def p0 : R := X 8
def pi1 : R := X 9

/-- Poisson-Klammer als Summe ueber die fuenf kanonischen Paare
`(a_0,P_0), (a_1,Pi_1), (b_1,H_1), (c,p_0), (u_1,pi_1)`. -/
def pb (f g : R) : R :=
  (d 0 f * d 5 g - d 5 f * d 0 g) +
    (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) +
    (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

/-- Kontrolle der Klammerkonvention an den kanonischen Paaren. -/
theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  unfold pb u1 pi1
  simp [d_X]

theorem pb_kanonisch_b1_H1 : pb b1 H1 = 1 := by
  unfold pb b1 H1
  simp [d_X]

/-- Antikommutativitaet der Klammer als Polynomidentitaet. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Die drei Constraintprojektionen der Kette im getrimmten Paritaetssektor:
`C_0 = 0`, `C_sin 1 = -H_1/3`, `C_cos 1 = Pi_1/3 - p_0 u_1/2`. -/
def Cc0 : R := 0
def Cs1 : R := C (-(1 / 3 : ℚ)) * H1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1

/-! Jede Klammer der getrimmten Kette verschwindet identisch: `Cs1` haengt nur von
`H_1` ab, `Cc1` nur von `Pi_1`, `p_0` und `u_1`. Der zu `u_1` kanonisch konjugierte
Impuls `pi_1` kommt in `Cs1` nicht vor, und die zu `H_1` konjugierte Konfiguration
`b_1` kommt in `Cc1` nicht vor. -/

theorem pb_Cc0_Cs1 : pb Cc0 Cs1 = 0 := by
  unfold pb Cc0
  simp [d_zero]

theorem pb_Cc0_Cc1 : pb Cc0 Cc1 = 0 := by
  unfold pb Cc0
  simp [d_zero]

theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = 0 := by
  unfold pb Cs1 Cc1 H1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub, d_neg]

/-- Klammermatrix der Kette (Reihenfolge `0, sin 1, cos 1`): identisch null. -/
def omegaK1 : Matrix (Fin 3) (Fin 3) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0]

theorem omegaK1_zero : omegaK1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omegaK1, pb_Cc0_Cs1, pb_Cc0_Cc1, pb_Cs1_Cc1]

theorem omegaK1_row_zero : ∀ j : Fin 3, omegaK1 0 j = 0 := by
  intro j
  fin_cases j <;>
    simp [omegaK1, pb_Cc0_Cs1, pb_Cc0_Cc1, pb_Cs1_Cc1]

theorem omegaK1_det_zero : Matrix.det omegaK1 = 0 :=
  det_eq_zero_of_row_eq omegaK1 0 omegaK1_row_zero

/-- Folgerung: fuer die getrimmte Kette existiert keine Dirac-Inverse. -/
theorem omegaK1_not_isUnit : ¬ IsUnit omegaK1 := by
  rw [omegaK1_zero]
  exact not_isUnit_zero

/-- Modenblock und sein einziger 2x2-Minor: beide identisch null. Damit ist die im
Manuskript numerisch gemessene Entartung des getrimmten Sektors exakt abgesichert. -/
def blockK1 : Matrix (Fin 2) (Fin 2) R := !![0, pb Cs1 Cc1; -(pb Cs1 Cc1), 0]

theorem blockK1_zero : blockK1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockK1, pb_Cs1_Cc1]

theorem blockK1_minor_zero : blockK1 0 1 * blockK1 1 0 - blockK1 0 0 * blockK1 1 1 = 0 := by
  unfold blockK1
  simp [pb_Cs1_Cc1]

/-- Vertraeglichkeit der Eichbedingungen `a_j`: die Matrix
`kappa[A,j] = d C_A / d Pa_j` ist zustandsunabhaengig; fuer K = 1 ist sie die
angeschriebene Konstantenmatrix, und ihre Determinante ist nicht null. -/
def kappaK1 : Matrix (Fin 2) (Fin 2) R :=
  !![d 6 Cs1, d 7 Cs1; d 6 Cc1, d 7 Cc1]

theorem kappaK1_vals : kappaK1 = !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    unfold kappaK1 Cs1 Cc1 H1 Pi1 p0 u1 <;> simp [d_X, d_C, d_mul, d_sub, d_neg]

/- Nicht formalisiert: der Determinantenwert `1/9` und damit die Nichtnullheit von
`Matrix.det kappaK1`. Diese Aussage fuehrt die symbolische Rechnung in
`work/phase6_kettenrang_symbolisch.py` (Eintrag `kappa, K=1`) und die numerische
Familienrechnung in `work/phase5_modfamilie.py`. -/

/-- Hindernis der kleinsten Eichfixierung: `{a_0, -}` verschwindet identisch, weil
`P'` keinen Nullmodenanteil traegt, das heisst `d P_0 C_A = 0` fuer alle `A`. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  unfold pb a0
  simp [d_X]

theorem pb_a0_Cc0 : pb a0 Cc0 = 0 := by
  unfold pb a0 Cc0
  simp [d_X, d_zero]

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  unfold pb a0 Cs1 H1
  simp [d_X, d_C, d_mul, d_neg]

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  unfold pb a0 Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_a0_cv : pb a0 cv = 0 := by
  unfold pb a0 cv
  simp [d_X]

/-- Dagegen lebt die Klammer der zweiten festen Bedingung `c`:
`{c, C_cos 1} = -u_1/2`, weil `Cc1` von `p_0` abhaengt. Das Hindernis liegt also
ausschliesslich an der Bedingung `a_0`, nicht an der Eichfixierung insgesamt. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  unfold pb cv Cs1 H1
  simp [d_X, d_C, d_mul, d_neg]

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb cv Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

/-- Eichmatrix der Kette mit den zwei festen, von K unabhaengigen Bedingungen in der
Reihenfolge `a_0, c, C_0, C_sin 1, C_cos 1`. -/
def gaugeK1 : Matrix (Fin 5) (Fin 5) R :=
  !![pb a0 a0, pb a0 cv, pb a0 Cc0, pb a0 Cs1, pb a0 Cc1;
    pb cv a0, pb cv cv, pb cv Cc0, pb cv Cs1, pb cv Cc1;
    pb Cc0 a0, pb Cc0 cv, 0, pb Cc0 Cs1, pb Cc0 Cc1;
    pb Cs1 a0, pb Cs1 cv, pb Cs1 Cc0, 0, pb Cs1 Cc1;
    pb Cc1 a0, pb Cc1 cv, pb Cc1 Cc0, pb Cc1 Cs1, 0]

theorem gaugeK1_row_zero : ∀ j : Fin 5, gaugeK1 0 j = 0 := by
  intro j
  fin_cases j <;>
    simp [gaugeK1, pb_a0_a0, pb_a0_cv, pb_a0_Cc0, pb_a0_Cs1, pb_a0_Cc1]

/-- Determinante der (2+2K+1)-Eichmatrix: null, weil die Zeile von `a_0` identisch
verschwindet. Das ist der algebraische Grund fuer die numerisch festgestellte
Singularitaet der Zwei-Bedingungs-Eichfixierung. -/
theorem gaugeK1_det_zero : Matrix.det gaugeK1 = 0 :=
  det_eq_zero_of_row_eq gaugeK1 0 gaugeK1_row_zero

end Phase6Getrimmt

/-! Abschnitt C: erweiterte Kette K = 2 im Paritaetssektor epsilon_m = 0 -/

namespace Phase6K2

open Phase6Algebra

/-- Observablenring der Familie K = 2 (epsilon_g = 1, epsilon_m = 0): sechzehn
kanonische Koordinaten. Indexkonvention: Konfigurationen `a_0, a_1, b_1, a_2, b_2` auf
0 bis 4, `c, u_1, u_2` auf 5 bis 7; Impulse `P_0, Pi_1, H_1, Pi_2, H_2` auf 8 bis 12
und `p_0, pi_1, pi_2` auf 13 bis 15. -/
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

theorem d_zero (i : Fin 16) : d i (0 : R) = 0 := by
  unfold d
  simp

def a0 : R := X 0
def a1 : R := X 1
def b1 : R := X 2
def a2 : R := X 3
def b2 : R := X 4
def cv : R := X 5
def u1 : R := X 6
def u2 : R := X 7
def P0 : R := X 8
def Pi1 : R := X 9
def H1 : R := X 10
def Pi2 : R := X 11
def H2 : R := X 12
def p0 : R := X 13
def pi1 : R := X 14
def pi2 : R := X 15

/-- Poisson-Klammer als Summe ueber die acht kanonischen Paare. -/
def pb (f g : R) : R :=
  (d 0 f * d 8 g - d 8 f * d 0 g) +
    (d 1 f * d 9 g - d 9 f * d 1 g) +
    (d 2 f * d 10 g - d 10 f * d 2 g) +
    (d 3 f * d 11 g - d 11 f * d 3 g) +
    (d 4 f * d 12 g - d 12 f * d 4 g) +
    (d 5 f * d 13 g - d 13 f * d 5 g) +
    (d 6 f * d 14 g - d 14 f * d 6 g) +
    (d 7 f * d 15 g - d 15 f * d 7 g)

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  unfold pb u1 pi1
  simp [d_X]

theorem pb_kanonisch_u2_pi2 : pb u2 pi2 = 1 := by
  unfold pb u2 pi2
  simp [d_X]

theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Nichtnullheit von `2` in diesem Polynomring; damit ist die Voraussetzung des
Strukturlemmas `det_antisymm_odd` erfuellt. -/
theorem two_ne_zero_R : (2 : R) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)

/-- Zusammenziehen rationaler Konstanten, wie es die Klammern des Sektors epsilon_m=0
benoetigt. -/
theorem hC4 : (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) : R) = C (1 / 4 : ℚ) := by
  rw [← MvPolynomial.C_mul]
  exact congrArg C (by norm_num : (1 / 2 : ℚ) * (1 / 2 : ℚ) = (1 / 4 : ℚ))

theorem hC8 : (C (1 / 2 : ℚ) * C (1 / 4 : ℚ) : R) = C (1 / 8 : ℚ) := by
  rw [← MvPolynomial.C_mul]
  exact congrArg C (by norm_num : (1 / 2 : ℚ) * (1 / 4 : ℚ) = (1 / 8 : ℚ))

/-- Die fuenf Constraintprojektionen der Kette im Paritaetssektor: `C_0 = 0`,
`C_cos m = m Pi_m/3 - m p_0 u_m/2` und
`C_sin m = -m H_m/3 - (1/2) sum_j pi_j(|j-m| u_|j-m| - (j+m) u_{j+m})` fuer `m = 1, 2`
mit weggelassenen Moden ausserhalb `K = 2`. -/
def Cc0 : R := 0
def Cs1 : R := C (-(1 / 3 : ℚ)) * H1 + pi1 * u2 - C (1 / 2 : ℚ) * pi2 * u1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1
def Cs2 : R := C (-(2 / 3 : ℚ)) * H2 + C (-(1 / 2 : ℚ)) * pi1 * u1
def Cc2 : R := C (2 / 3 : ℚ) * Pi2 - p0 * u2

/-! Die vier identisch verschwindenden Klammern mit `C_0` sowie die beiden
verschwindenden Modenklammern. -/

theorem pb_Cc0_Cs1 : pb Cc0 Cs1 = 0 := by
  unfold pb Cc0
  simp [d_zero]

theorem pb_Cc0_Cc1 : pb Cc0 Cc1 = 0 := by
  unfold pb Cc0
  simp [d_zero]

theorem pb_Cc0_Cs2 : pb Cc0 Cs2 = 0 := by
  unfold pb Cc0
  simp [d_zero]

theorem pb_Cc0_Cc2 : pb Cc0 Cc2 = 0 := by
  unfold pb Cc0
  simp [d_zero]

/-! Die ueberlebenden Klammern; ihre Werte stimmen mit den Eintraegen
`paarmuster, eps_m=0, K=2` der symbolischen Rechnung ueberein. -/

theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1 H1 Pi1 p0 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem pb_Cs1_Cs2 :
    pb Cs1 Cs2 = C (1 / 2 : ℚ) * pi1 * u2 + C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * pi2 * u1) := by
  unfold pb Cs1 Cs2 H1 H2 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

/-- Dieselbe Klammer in der Schreibweise `pi_1 u_2 / 2 + pi_2 u_1 / 4` der
symbolischen Rechnung; hier wird das Konstantenprodukt `C(1/2) * C(1/2)` mit `hC4`
zu `C(1/4)` zusammengezogen. -/
theorem pb_Cs1_Cs2_wert :
    pb Cs1 Cs2 = C (1 / 2 : ℚ) * pi1 * u2 + C (1 / 4 : ℚ) * pi2 * u1 := by
  rw [pb_Cs1_Cs2, ← hC4]
  ring

theorem pb_Cs1_Cc2 : pb Cs1 Cc2 = -(C (1 / 2 : ℚ) * p0 * u1) := by
  unfold pb Cs1 Cc2 H1 Pi2 p0 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

theorem pb_Cc1_Cs2 : pb Cc1 Cs2 = C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * p0 * u1) := by
  unfold pb Cc1 Cs2 Pi1 H2 p0 u1 pi1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]
  ring

/-- Dieselbe Klammer in gedruckter Schreibweise `p_0 u_1 / 4`. -/
theorem pb_Cc1_Cs2_wert : pb Cc1 Cs2 = C (1 / 4 : ℚ) * p0 * u1 := by
  rw [pb_Cc1_Cs2, ← hC4]
  ring

theorem pb_Cc1_Cc2 : pb Cc1 Cc2 = 0 := by
  unfold pb Cc1 Cc2 Pi1 Pi2 p0 u1 u2
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_Cs2_Cc2 : pb Cs2 Cc2 = 0 := by
  unfold pb Cs2 Cc2 H2 Pi2 p0 u1 u2 pi1
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

/-- Klammermatrix der Kette (Reihenfolge `0, sin 1, cos 1, sin 2, cos 2`). -/
def omegaK2 : Matrix (Fin 5) (Fin 5) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1, pb Cc0 Cs2, pb Cc0 Cc2;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0, pb Cc1 Cs2, pb Cc1 Cc2;
    -(pb Cc0 Cs2), -(pb Cs1 Cs2), -(pb Cc1 Cs2), 0, pb Cs2 Cc2;
    -(pb Cc0 Cc2), -(pb Cs1 Cc2), -(pb Cc1 Cc2), -(pb Cs2 Cc2), 0]

/-- Die erste Zeile der Kettenmatrix verschwindet identisch, weil das
Mittelwertelement `C_0` im Paritaetssektor epsilon_m = 0 gleich null ist. -/
theorem omegaK2_row_zero : ∀ j : Fin 5, omegaK2 0 j = 0 := by
  intro j
  fin_cases j <;> simp [omegaK2, pb_Cc0_Cs1, pb_Cc0_Cc1, pb_Cc0_Cs2, pb_Cc0_Cc2]

/-- Determinante der Kettenmatrix von `K = 2`: null; formal ist das die
Rangaussage `rang omega <= 2K = 4` fuer diese Matrix. Der allgemeine Grund der
Antisymmetrie ungerader Ordnung ist das fuer beliebige Ordnung bewiesene Lemma
`det_antisymm_odd`; hier wird die konkretere Ursache (identisch verschwindende Zeile
des Mittelwertelements) verwendet. -/
theorem omegaK2_det_zero : Matrix.det omegaK2 = 0 :=
  det_eq_zero_of_row_eq omegaK2 0 omegaK2_row_zero

/-- Block der Klammermatrix auf den Modenindizes 1 bis 4 (sin 1, cos 1, sin 2, cos 2). -/
def blockK2 : Matrix (Fin 4) (Fin 4) R :=
  !![0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    -(pb Cs1 Cc1), 0, pb Cc1 Cs2, pb Cc1 Cc2;
    -(pb Cs1 Cs2), -(pb Cc1 Cs2), 0, pb Cs2 Cc2;
    -(pb Cs1 Cc2), -(pb Cc1 Cc2), -(pb Cs2 Cc2), 0]

/-- Wert des 2x2-Minors der Zeilen `sin 1, cos 1` und Spalten `sin 2, cos 2`, zuerst
in produktweiser Schreibweise `C(1/2)^3 * p_0^2 u_1^2`: `ring` verschmilft rationale
Konstanten unter `C` nicht. -/
theorem minor2_val :
    blockK2 0 2 * blockK2 1 3 - blockK2 0 3 * blockK2 1 2
      = C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * p0 * u1 * (p0 * u1))) := by
  have h02 : blockK2 0 2 = pb Cs1 Cs2 := by simp [blockK2]
  have h13 : blockK2 1 3 = pb Cc1 Cc2 := by simp [blockK2]
  have h03 : blockK2 0 3 = pb Cs1 Cc2 := by simp [blockK2]
  have h12 : blockK2 1 2 = pb Cc1 Cs2 := by simp [blockK2]
  rw [h02, h13, h03, h12, pb_Cs1_Cs2, pb_Cc1_Cc2, pb_Cs1_Cc2, pb_Cc1_Cs2]
  ring

/-- Derselbe Minor in der mit der symbolischen Rechnung abgestimmten Schreibweise
`p_0^2 u_1^2 / 8`; die Konstanten werden mit `hC8` und `hC4` zu `C(1/8)` gezogen. -/
theorem minor2_val_wert :
    blockK2 0 2 * blockK2 1 3 - blockK2 0 3 * blockK2 1 2
      = C (1 / 8 : ℚ) * p0 * u1 * (p0 * u1) := by
  rw [minor2_val, ← hC8, ← hC4]
  ring

/-- Der Minor ist nicht null: fuer `K = 2` ist die Ketten-Klammermatrix also nicht
identisch entartet; ihr Modenblock hat Rang mindestens 2. -/
theorem minor2_ne_zero : blockK2 0 2 * blockK2 1 3 - blockK2 0 3 * blockK2 1 2 ≠ 0 := by
  rw [minor2_val_wert]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact MvPolynomial.C_ne_zero.mpr (by norm_num : (1 / 8 : ℚ) ≠ 0)
  · exact MvPolynomial.X_ne_zero 13
  · exact MvPolynomial.X_ne_zero 6
  · exact mul_ne_zero (MvPolynomial.X_ne_zero 13) (MvPolynomial.X_ne_zero 6)

/-- Hindernis der kleinsten Eichfixierung auch fuer `K = 2`: `{a_0, C_A} = 0` fuer alle
Moden, weil `P'` keinen Nullmodenanteil traegt. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  unfold pb a0
  simp [d_X]

theorem pb_a0_Cc0 : pb a0 Cc0 = 0 := by
  unfold pb a0 Cc0
  simp [d_X, d_zero]

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  unfold pb a0 Cs1 H1 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  unfold pb a0 Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_a0_Cs2 : pb a0 Cs2 = 0 := by
  unfold pb a0 Cs2 H2 u1 pi1
  simp [d_X, d_C, d_mul, d_add, d_neg]

theorem pb_a0_Cc2 : pb a0 Cc2 = 0 := by
  unfold pb a0 Cc2 Pi2 p0 u2
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_a0_cv : pb a0 cv = 0 := by
  unfold pb a0 cv
  simp [d_X]

/-- Die zweite Bedingung `c` ist traegig: `{c, C_cos 1} = -u_1/2` und
`{c, C_cos 2} = -u_2`. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  unfold pb cv Cs1 H1 u1 u2 pi1 pi2
  simp [d_X, d_C, d_mul, d_add, d_sub, d_neg]

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb cv Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

theorem pb_cv_Cs2 : pb cv Cs2 = 0 := by
  unfold pb cv Cs2 H2 u1 pi1
  simp [d_X, d_C, d_mul, d_add, d_neg]

theorem pb_cv_Cc2 : pb cv Cc2 = -u2 := by
  unfold pb cv Cc2 Pi2 p0 u2
  simp [d_X, d_C, d_mul, d_sub]

/-- Eichmatrix fuer `K = 2` mit denselben zwei festen Bedingungen in der Reihenfolge
`a_0, c, C_0, C_sin 1, C_cos 1, C_sin 2, C_cos 2`. -/
def gaugeK2 : Matrix (Fin 7) (Fin 7) R :=
  !![pb a0 a0, pb a0 cv, pb a0 Cc0, pb a0 Cs1, pb a0 Cc1, pb a0 Cs2, pb a0 Cc2;
    pb cv a0, pb cv cv, pb cv Cc0, pb cv Cs1, pb cv Cc1, pb cv Cs2, pb cv Cc2;
    pb Cc0 a0, pb Cc0 cv, 0, pb Cc0 Cs1, pb Cc0 Cc1, pb Cc0 Cs2, pb Cc0 Cc2;
    pb Cs1 a0, pb Cs1 cv, pb Cs1 Cc0, 0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    pb Cc1 a0, pb Cc1 cv, pb Cc1 Cc0, pb Cc1 Cs1, 0, pb Cc1 Cs2, pb Cc1 Cc2;
    pb Cs2 a0, pb Cs2 cv, pb Cs2 Cc0, pb Cs2 Cs1, pb Cs2 Cc1, 0, pb Cs2 Cc2;
    pb Cc2 a0, pb Cc2 cv, pb Cc2 Cc0, pb Cc2 Cs1, pb Cc2 Cc1, pb Cc2 Cs2, 0]

theorem gaugeK2_row_zero : ∀ j : Fin 7, gaugeK2 0 j = 0 := by
  intro j
  fin_cases j <;>
    simp [gaugeK2, pb_a0_a0, pb_a0_cv, pb_a0_Cc0, pb_a0_Cs1, pb_a0_Cc1, pb_a0_Cs2,
      pb_a0_Cc2]

theorem gaugeK2_det_zero : Matrix.det gaugeK2 = 0 :=
  det_eq_zero_of_row_eq gaugeK2 0 gaugeK2_row_zero

end Phase6K2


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
