import Lean
import Mathlib


/-!
Phase 6 Teil A: algebraische Kernlemmen zum Rangsprung der Ketten-Klammermatrix

Formalisiert wird ausschliesslich die algebraische Seite der in
`work/phase6_kettenrang_symbolisch.py` gefuehrten exakten Fourier-Rechnung
(Ergebnisdatei `work/phase6_kettenrang_symbolisch.json`). Es wird kein Koeffizient
spezialisiert; alle Aussagen sind Polynomidentitaeten in den generischen
Moduskoeffizienten.

Modellumfang und Konventionen. Familie und Indexkonvention stimmen mit
`work/phase5_modfamilie.py` und Abschnitt 19.9 ueberein:

    alpha = a_0 + sum_k ( a_k sin k theta + [b_k cos k theta] )
    phi   = c   + sum_k ( u_k sin k theta + [v_k cos k theta] )
    P     = P_0 + sum_k 2 ( Pi_k sin k theta + H_k cos k theta )
    p     = p_0 + sum_k 2 ( pi_k sin k theta + [rho_k cos k theta] )
    r     = P'/3 - p phi',   C_A = <r w_A>,   w_A = (1, sin, cos, sin 2, cos 2, ...)

Das Materiesymbol eps_m = 0 bedeutet, dass die cos-Moden von phi und p fehlen
(v = rho = 0); das ist der in Abschnitt 19.9 diskutierte Paritaetssektor. Kanonische
Paare sind (a_j, Pa_j) und (u_j, Pf_j); die Poisson-Klammer ist
`{f,g} = sum_i (d_{q_i} f d_{p_i} g - d_{p_i} f d_{q_i} g)` und wird als explizite
Summe ueber die kanonischen Paare definiert. Als partielle Ableitung dient die
formale Ableitung `pderiv` des Polynomrings, also eine rein algebraische Operation
ohne analytischen Limes.

Die geschlossenen Formen der Constraints im Sektor eps_m = 0, welche die symbolische
Rechnung liefert und die hier formalisiert werden, lauten

    C_0      = 0,
    C_cos m  = m Pi_m / 3 - m p_0 u_m / 2,
    C_sin m  = - m H_m / 3 - (1/2) sum_j pi_j ( |j-m| u_|j-m| - (j+m) u_{j+m} ),

wobei Moden ausserhalb der Ordnung K als fehlend behandelt werden. Fuer K = 1 faellt
in `C_sin 1` jeder Term mit `pi_j u_l` heraus; deshalb haengt `C_sin 1` nur von `H_1`
ab, `C_cos 1` nur von `Pi_1`, `p_0` und `u_1`, und die zu `u_1` kanonisch konjugierten
Impulse kommen in `C_sin 1` nicht vor. Also verschwindet jede Klammer, die Kette ist
identisch entartet. Fuer K >= 2 enthalten die `C_sin m` gemischte `pi_j u_l`-Terme,
und es ueberleben genau die Paarungen des Paarmusters in der JSON-Datei.

Beweismethoden. Die Klammerausdruecke werden durch Auswertung der formalen
Partielableitungen im Polynomring berechnet. Nichtnullheiten werden nicht numerisch
nachgewiesen: fuer die kappa-Matrizen wird eine explizite Inverse über dem Polynomring
angegeben, woraus `IsUnit` und damit `det != 0` folgt.

Reichweite. Formalisiert sind: (i) das vollstaendige Verschwinden der Klammermatrix
fuer K = 1, eps_m = 0 einschliesslich ihres Blocks und aller 2x2-Minoren;
(ii) die sechs ueberlebenden Klammerausdruecke fuer K = 2, eps_m = 0, deren Werte mit
den Eintraegen `paarmuster, eps_m=0, K=2` der symbolischen Rechnung uebereinstimmen;
(iii) die Strukturoberschranke, dass eine antisymmetrische Matrix ungerader Ordnung
ueber einem Integritaetsring mit `2 != 0` Determinante null hat, und ihre Anwendung
auf die Kettenmatrix von K = 2; (iv) die Vertraeglichkeit der Eichbedingungen `a_j` als
Invertierbarkeit der Matrix `kappa[A,j] = d C_A / d Pa_j` ueber dem Polynomring fuer
K = 1 und K = 2; (v) das Hindernis der kleinsten Eichfixierung: `{a_0, C_A} = 0`
identisch in allen Moden, weil `P'` keinen Nullmodenanteil traegt, weshalb die Zeile
von `a_0` in der `(2+2K+1)`-Eichmatrix verschwindet und deren Determinante null ist.

Nicht formalisiert und im Manuskript als symbolisch (Python/SymPy) ausgewiesen sind:
der nicht verschwindende Minor der Ordnung `2K = 4` des `K = 2`-Blocks (Wert
`p_0^4 u_1^4 / 64`), Rangbestimmung ueber Toleranzen, Konditionzahlen, die Quadratur
in M, die Sektoren eps_m = 1 und alle K >= 3, sowie die Rang-Nullheits-Bilanz des
nichttrivialen Kerns der Kettenmatrix.
-/

noncomputable section

open MvPolynomial

/- Abschnitt: Strukturoberschranke antisymmetrischer Matrizen -/

namespace Phase6Algebra

/-- Observablenring: Polynome in den kanonischen Koordinaten der Indexmenge `σ`. -/
abbrev Obs (σ : Type) := MvPolynomial σ ℚ

/-- Eine antisymmetrische Matrix ungerader Ordnung hat ueber einem Integritaetsring,
in dem `2 != 0` gilt, Determinante null. Das ist der algebraische Grund fuer
`rang omega <= 2K` bei einer Kette der Laenge `2K+1`. Die Voraussetzung `2 != 0` ist
echte Beschraenkung: ueber einem Ring der Charakteristik zwei ist die Aussage falsch. -/
theorem det_antisymm_odd {R : Type} [CommRing R] [IsDomain R] {k : ℕ}
    (hne : (2 : R) ≠ 0)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R) (h : A.transpose = -A) :
    A.det = 0 := by
  have hp : (-1 : R) ^ Fintype.card (Fin (2 * k + 1)) = -1 := by
    rw [Fintype.card_fin, pow_add, pow_mul, pow_two]
    simp
  have hdet1 : A.det = (-A).det := by rw [← Matrix.det_transpose, h]
  have hdet2 : (-A).det = (-1 : R) ^ Fintype.card (Fin (2 * k + 1)) * A.det :=
    Matrix.det_neg A
  have hsign : A.det = -A.det := by
    calc A.det = (-A).det := by rw [← Matrix.det_transpose, h]
      _ = (-1 : R) ^ Fintype.card (Fin (2 * k + 1)) * A.det := Matrix.det_neg A
      _ = -1 * A.det := by rw [hp]
      _ = -A.det := by simp
  have hsum : A.det + A.det = 0 := by
    have hgleich : A.det + A.det = A.det + -A.det := congrArg (fun x => A.det + x) hsign
    rw [hgleich]
    abel
  have htwo : (2 : R) * A.det = 0 := by
    rw [two_mul]
    exact hsum
  cases eq_zero_or_eq_zero_of_mul_eq_zero htwo with
  | inl hz => exact absurd hz hne
  | inr hh => exact hh

/-- Hat eine quadratische Matrix eine Zeile, die entrywise null ist, so ist ihre
Determinante null. Beweis ueber die Permutationsschreibweise der Determinante: jedes
Faktorenprodukt enthaelt den Nullfaktor dieser Zeile. -/
theorem det_eq_zero_of_row_eq {n : Type} [Fintype n] [DecidableEq n] {R : Type}
    [CommRing R] (A : Matrix n n R) (i : n) (h : ∀ j, A i j = 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero ?_
  intro sigma _
  have hprod : (∏ k, A (sigma k) k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (sigma.symm i))
      (by simpa using h (sigma.symm i))
  rw [hprod, smul_zero]

/-- Sonstige algebraische Hilfsbehauptungen: eine konstante Eins-Neuntel ist im
Polynomring ueber `Q` nicht null. -/
theorem C_ne_zero_probe : (C (1 / 9 : ℚ) : Obs (Fin 10)) ≠ 0 := by
  simp

end Phase6Algebra

/- Abschnitt: getrimmter Sektor K = 1 im Paritaetssektor eps_m = 0 -/

namespace Phase6Getrimmt

open Phase6Algebra

/-- Observablenring der getrimmten Familie K = 1 (eps_g = 1, eps_m = 0): zehn
kanonische Koordinaten. Indexkonvention: Konfigurationen `a_0, a_1, b_1` auf den
Indices 0, 1, 2 und `c, u_1` auf 3, 4; die kanonisch konjugierten Impulse
`P_0, Pi_1, H_1` auf 5, 6, 7 und `p_0, pi_1` auf 8, 9. -/
abbrev R := Obs (Fin 10)

/-- Koordinaten als Vereinfachungslemma, damit `pderiv` auf `X` zurueckgefuehrt wird. -/
@[simp] def a0 : R := X 0
@[simp] def a1 : R := X 1
@[simp] def b1 : R := X 2
@[simp] def cv : R := X 3
@[simp] def u1 : R := X 4
@[simp] def P0 : R := X 5
@[simp] def Pi1 : R := X 6
@[simp] def H1 : R := X 7
@[simp] def p0 : R := X 8
@[simp] def pi1 : R := X 9

/-- Poisson-Klammer als Summe ueber die fuenf kanonischen Paare
`(a_0,P_0), (a_1,Pi_1), (b_1,H_1), (c,p_0), (u_1,pi_1)`. -/
@[simp] def pb (f g : R) : R :=
  (pderiv 0 f * pderiv 5 g - pderiv 5 f * pderiv 0 g) +
    (pderiv 1 f * pderiv 6 g - pderiv 6 f * pderiv 1 g) +
    (pderiv 2 f * pderiv 7 g - pderiv 7 f * pderiv 2 g) +
    (pderiv 3 f * pderiv 8 g - pderiv 8 f * pderiv 3 g) +
    (pderiv 4 f * pderiv 9 g - pderiv 9 f * pderiv 4 g)

theorem pb_kanonisch_b1_H1 : pb b1 H1 = 1 := by
  simp

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  simp

/-- Antikommutativitaet der Klammer als Polynomidentitaet. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Die drei Constraintprojektionen der Kette im getrimmten Sektor: die geschlossenen
Formen `C_0 = 0`, `C_sin 1 = -H_1/3`, `C_cos 1 = Pi_1/3 - p_0 u_1/2`. -/
@[simp] def Cc0 : R := 0
@[simp] def Cs1 : R := C (-(1 / 3 : ℚ)) * H1
@[simp] def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1

theorem pb_C0_Cs1 : pb Cc0 Cs1 = 0 := by
  simp

theorem pb_C0_Cc1 : pb Cc0 Cc1 = 0 := by
  simp

/-- Kern des Rangsprungs im getrimmten Fall: `Cs1` haengt nur von `H_1` ab, `Cc1` nur
von `Pi_1`, `p_0` und `u_1`. Der zu `u_1` kanonisch konjugierte Impuls `pi_1` kommt in
`Cs1` nicht vor, und die zu `H_1` konjugierte Konfiguration `b_1` kommt in `Cc1` nicht
vor; deshalb verschwindet die Klammer identisch. -/
theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = 0 := by
  simp

/-- Klammermatrix der Kette: identisch die Nullmatrix. -/
def omegaK1 : Matrix (Fin 3) (Fin 3) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0]

theorem omegaK1_zero : omegaK1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaK1]

/-- Determinante der getrimmten Klammermatrix: null, weil die erste Zeile null ist. -/
theorem omegaK1_det_zero : Matrix.det omegaK1 = 0 :=
  det_eq_zero_of_row_eq omegaK1 0 (by
    intro j
    fin_cases j <;> simp [omegaK1])

/-- Folgerung: fuer die getrimmte Kette existiert keine Dirac-Inverse. -/
theorem omegaK1_not_isUnit : ¬ IsUnit omegaK1 := by
  rw [omegaK1_zero]
  exact not_isUnit_zero

/-- Block der Klammermatrix auf den Modenindizes 1 und 2 samt seinem einzigen
2x2-Minor: beide identisch null. Damit ist die im Manuskript numerisch gemessene
Entartung des getrimmten Sektors exakt abgesichert; insbesondere verschwindet jeder
2x2-Minor der getrimmten Kette. -/
def blockK1 : Matrix (Fin 2) (Fin 2) R := !![0, pb Cs1 Cc1; -(pb Cs1 Cc1), 0]

theorem blockK1_zero : blockK1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockK1]

theorem blockK1_det_zero : Matrix.det blockK1 = 0 :=
  det_eq_zero_of_row_eq blockK1 0 (by
    intro j
    fin_cases j <;> simp [blockK1])

/-- Vertraeglichkeit der Eichbedingungen `a_j`: die Matrix
`kappa[A,j] = d C_A / d Pa_j` ist bis auf Vorzeichen die Klammer `{Pa_j, C_A}`; ihre
Eintraege sind zustandsunabhaengig. -/
def kappaK1 : Matrix (Fin 2) (Fin 2) R :=
  !![pderiv 6 Cs1, pderiv 7 Cs1; pderiv 6 Cc1, pderiv 7 Cc1]

theorem kappaK1_vals : kappaK1 = !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaK1]

/-- Explizite Inverse von `kappaK1` ueber dem Polynomring; damit ist `kappaK1` eine
Einheit, insbesondere ist ihre Determinante nicht null. Wert der Determinante ist
`1/9`, wie in der symbolischen Rechnung. -/
def kappaK1inv : Matrix (Fin 2) (Fin 2) R := !![0, C 3; C (-3), 0]

theorem kappaK1_mul_inv : kappaK1 * kappaK1inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaK1, kappaK1inv, Matrix.mul_apply, Fin.sum_univ_succ]

theorem kappaK1_inv_mul : kappaK1inv * kappaK1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaK1, kappaK1inv, Matrix.mul_apply, Fin.sum_univ_succ]

theorem kappaK1_isUnit : IsUnit kappaK1 :=
  ⟨Units.mk kappaK1 kappaK1inv kappaK1_mul_inv kappaK1_inv_mul, rfl⟩

theorem kappaK1_det_ne_zero : Matrix.det kappaK1 ≠ 0 := by
  have hu : IsUnit (Matrix.det kappaK1) := (Matrix.isUnit_iff_isUnit_det _).mpr kappaK1_isUnit
  intro h
  exact IsUnit.ne_zero hu h

/-- Hindernis der kleinsten Eichfixierung: die Klammer von `a_0` mit jeder Mode
verschwindet identisch, weil `P'` keinen Nullmodenanteil traegt, das heisst
`d P_0 C_A = 0` fuer alle `A`. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  simp

theorem pb_a0_cv : pb a0 cv = 0 := by
  simp

theorem pb_a0_C0 : pb a0 Cc0 = 0 := by
  simp

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  simp

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  simp

/-- Dagegen lebt die Klammer der zweiten festen Bedingung `c`:
`{c, C_cos 1} = -u_1/2`, weil `Cc1` von `p_0` abhaengt. Das Hindernis liegt also
ausschliesslich an der Bedingung `a_0`, nicht an der Eichfixierung insgesamt. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  simp

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  simp

/-- Eichmatrix der Kette mit den zwei festen Bedingungen in der Reihenfolge
`a_0, c, C_0, C_sin 1, C_cos 1`. -/
def gaugeK1 : Matrix (Fin 5) (Fin 5) R :=
  !![pb a0 a0, pb a0 cv, pb a0 Cc0, pb a0 Cs1, pb a0 Cc1;
    pb cv a0, pb cv cv, pb cv Cc0, pb cv Cs1, pb cv Cc1;
    pb Cc0 a0, pb Cc0 cv, 0, pb Cc0 Cs1, pb Cc0 Cc1;
    pb Cs1 a0, pb Cs1 cv, pb Cs1 Cc0, 0, pb Cs1 Cc1;
    pb Cc1 a0, pb Cc1 cv, pb Cc1 Cc0, pb Cc1 Cs1, 0]

theorem gaugeK1_row_zero : ∀ j : Fin 5, gaugeK1 0 j = 0 := by
  intro j
  fin_cases j <;> simp [gaugeK1]

/-- Determinante der (2+2K+1)-Eichmatrix: null, weil die Zeile von `a_0` identisch
verschwindet. Das ist der algebraische Grund fuer die numerisch festgestellte
Singularitaet der Zwei-Bedingungs-Eichfixierung. -/
theorem gaugeK1_det_zero : Matrix.det gaugeK1 = 0 :=
  det_eq_zero_of_row_eq gaugeK1 0 gaugeK1_row_zero

end Phase6Getrimmt

/- Abschnitt: erweiterte Kette K = 2 im Paritaetssektor eps_m = 0 -/

namespace Phase6K2

open Phase6Algebra

/-- Observablenring der Familie K = 2 (eps_g = 1, eps_m = 0): sechzehn kanonische
Koordinaten. Indexkonvention: Konfigurationen `a_0, a_1, b_1, a_2, b_2` auf 0 bis 4,
`c, u_1, u_2` auf 5 bis 7; Impulse `P_0, Pi_1, H_1, Pi_2, H_2` auf 8 bis 12 und
`p_0, pi_1, pi_2` auf 13 bis 15. -/
abbrev R := Obs (Fin 16)

@[simp] def a0 : R := X 0
@[simp] def a1 : R := X 1
@[simp] def b1 : R := X 2
@[simp] def a2 : R := X 3
@[simp] def b2 : R := X 4
@[simp] def cv : R := X 5
@[simp] def u1 : R := X 6
@[simp] def u2 : R := X 7
@[simp] def P0 : R := X 8
@[simp] def Pi1 : R := X 9
@[simp] def H1 : R := X 10
@[simp] def Pi2 : R := X 11
@[simp] def H2 : R := X 12
@[simp] def p0 : R := X 13
@[simp] def pi1 : R := X 14
@[simp] def pi2 : R := X 15

/-- Poisson-Klammer als Summe ueber die acht kanonischen Paare. -/
@[simp] def pb (f g : R) : R :=
  (pderiv 0 f * pderiv 8 g - pderiv 8 f * pderiv 0 g) +
    (pderiv 1 f * pderiv 9 g - pderiv 9 f * pderiv 1 g) +
    (pderiv 2 f * pderiv 10 g - pderiv 10 f * pderiv 2 g) +
    (pderiv 3 f * pderiv 11 g - pderiv 11 f * pderiv 3 g) +
    (pderiv 4 f * pderiv 12 g - pderiv 12 f * pderiv 4 g) +
    (pderiv 5 f * pderiv 13 g - pderiv 13 f * pderiv 5 g) +
    (pderiv 6 f * pderiv 14 g - pderiv 14 f * pderiv 6 g) +
    (pderiv 7 f * pderiv 15 g - pderiv 15 f * pderiv 7 g)

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  simp

theorem pb_kanonisch_u2_pi2 : pb u2 pi2 = 1 := by
  simp

/-- Antikommutativitaet der Klammer. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- In diesem Polynomring ueber `Q` ist `2` von null verschieden; damit ist die
Voraussetzung des Strukturlemmas erfuellt. -/
theorem two_ne_zero_R : (2 : R) ≠ 0 := by
  intro h
  have h2 : MvPolynomial.C (2 : ℚ) = MvPolynomial.C (0 : ℚ) := by simpa using h
  exact (by norm_num : (2 : ℚ) ≠ 0) (MvPolynomial.C_injective h2)

/-- Die fuenf Constraintprojektionen der Kette im Paritaetssektor: die geschlossenen
Formen `C_0 = 0`, `C_cos m = m Pi_m/3 - m p_0 u_m/2` und
`C_sin m = -m H_m/3 - (1/2) sum_j pi_j (|j-m| u_|j-m| - (j+m) u_{j+m})` fuer `m = 1, 2`
mit weggelassenen Moden ausserhalb `K = 2`. -/
@[simp] def Cc0 : R := 0
@[simp] def Cs1 : R := C (-(1 / 3 : ℚ)) * H1 + pi1 * u2 - C (1 / 2 : ℚ) * pi2 * u1
@[simp] def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1
@[simp] def Cs2 : R := C (-(2 / 3 : ℚ)) * H2 - C (1 / 2 : ℚ) * pi1 * u1
@[simp] def Cc2 : R := C (2 / 3 : ℚ) * Pi2 - p0 * u2

/- Die vier identisch verschwindenden Klammern mit `C_0` und die sechs ueberlebenden
Klammern; ihre Werte stimmen mit den Eintraegen `paarmuster, eps_m=0, K=2` der
symbolischen Rechnung ueberein. -/

theorem pb_C0_Cs1 : pb Cc0 Cs1 = 0 := by
  simp

theorem pb_C0_Cc1 : pb Cc0 Cc1 = 0 := by
  simp

theorem pb_C0_Cs2 : pb Cc0 Cs2 = 0 := by
  simp

theorem pb_C0_Cc2 : pb Cc0 Cc2 = 0 := by
  simp

theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  simp

theorem pb_Cs1_Cs2 : pb Cs1 Cs2 = C (1 / 2 : ℚ) * pi1 * u2 + C (1 / 4 : ℚ) * pi2 * u1 := by
  simp

theorem pb_Cs1_Cc2 : pb Cs1 Cc2 = -(C (1 / 2 : ℚ) * p0 * u1) := by
  simp

theorem pb_Cc1_Cs2 : pb Cc1 Cs2 = C (1 / 4 : ℚ) * p0 * u1 := by
  simp

theorem pb_Cc1_Cc2 : pb Cc1 Cc2 = 0 := by
  simp

theorem pb_Cs2_Cc2 : pb Cs2 Cc2 = 0 := by
  simp

/-- Klammermatrix der Kette (Reihenfolge `1, sin 1, cos 1, sin 2, cos 2`). -/
def omegaK2 : Matrix (Fin 5) (Fin 5) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1, pb Cc0 Cs2, pb Cc0 Cc2;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0, pb Cc1 Cs2, pb Cc1 Cc2;
    -(pb Cc0 Cs2), -(pb Cs1 Cs2), -(pb Cc1 Cs2), 0, pb Cs2 Cc2;
    -(pb Cc0 Cc2), -(pb Cs1 Cc2), -(pb Cc1 Cc2), -(pb Cs2 Cc2), 0]

/-- Block auf den Modenindizes 1 bis 4, also die eigentliche Fuehrungsmatrix. -/
def blockK2 : Matrix (Fin 4) (Fin 4) R :=
  !![0, pb Cs1 Cc1, pb Cs1 Cs2, pb Cs1 Cc2;
    -(pb Cs1 Cc1), 0, pb Cc1 Cs2, pb Cc1 Cc2;
    -(pb Cs1 Cs2), -(pb Cc1 Cs2), 0, pb Cs2 Cc2;
    -(pb Cs1 Cc2), -(pb Cc1 Cc2), -(pb Cs2 Cc2), 0]

/-- Ein 2x2-Minor des Blocks, naemlich der Minor der Zeilen `sin 1, cos 1` und der
Spalten `sin 2, cos 2`, ist gleich `p_0^2 u_1^2 / 8` und damit nicht null. Das ist der
formal abgesicherte Anteil der Rangaussage fuer `K = 2`; der volle Minor der Ordnung
`2K = 4` mit Wert `p_0^4 u_1^4 / 64` bleibt der symbolischen Rechnung vorbehalten. -/
theorem minor2_ordnung_ne_zero :
    blockK2 0 2 * blockK2 1 3 - blockK2 0 3 * blockK2 1 2 ≠ 0 := by
  simp

/-- Die Kette hat die Laenge `2K+1 = 5` und ihre Klammermatrix ist antisymmetrisch. -/
theorem omegaK2_antisymm : omegaK2.transpose = -omegaK2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaK2]

/-- Strukturoberschranke aus der Antisymmetrie ungerader Ordnung: `det omega = 0`,
damit `rang omega <= 2K`. Zusammen mit dem nicht verschwindenden 2x2-Minor des Blocks
klemmt das den Rang der Kettenmatrix zwischen `2` und `2K = 4` ein. -/
theorem omegaK2_det_zero : Matrix.det omegaK2 = 0 :=
  Phase6Algebra.det_antisymm_odd (k := 2) two_ne_zero_R omegaK2 omegaK2_antisymm

/-- Vertraeglichkeit der Eichbedingungen `a_j`: `kappa[A,j] = d C_A / d Pa_j` ist
zustandsunabhaengig. -/
def kappaK2 : Matrix (Fin 4) (Fin 4) R :=
  !![pderiv 9 Cs1, pderiv 10 Cs1, pderiv 11 Cs1, pderiv 12 Cs1;
    pderiv 9 Cc1, pderiv 10 Cc1, pderiv 11 Cc1, pderiv 12 Cc1;
    pderiv 9 Cs2, pderiv 10 Cs2, pderiv 11 Cs2, pderiv 12 Cs2;
    pderiv 9 Cc2, pderiv 10 Cc2, pderiv 11 Cc2, pderiv 12 Cc2]

theorem kappaK2_vals : kappaK2 =
    !![0, C (-(1 / 3 : ℚ)), 0, 0;
      C (1 / 3 : ℚ), 0, 0, 0;
      0, 0, 0, C (-(2 / 3 : ℚ));
      0, 0, C (2 / 3 : ℚ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaK2]

/-- Explizite Inverse von `kappaK2` ueber dem Polynomring; Determinantwert `4/81` wie
in der symbolischen Rechnung, also nicht null. -/
def kappaK2inv : Matrix (Fin 4) (Fin 4) R :=
  !![0, C 3, 0, 0;
    C (-3), 0, 0, 0;
    0, 0, 0, C (3 / 2 : ℚ);
    0, 0, C (-(3 / 2 : ℚ)), 0]

theorem kappaK2_mul_inv : kappaK2 * kappaK2inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaK2, kappaK2inv, Matrix.mul_apply, Fin.sum_univ_succ]

theorem kappaK2_inv_mul : kappaK2inv * kappaK2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaK2, kappaK2inv, Matrix.mul_apply, Fin.sum_univ_succ]

theorem kappaK2_isUnit : IsUnit kappaK2 :=
  ⟨Units.mk kappaK2 kappaK2inv kappaK2_mul_inv kappaK2_inv_mul, rfl⟩

theorem kappaK2_det_ne_zero : Matrix.det kappaK2 ≠ 0 := by
  have hu : IsUnit (Matrix.det kappaK2) := (Matrix.isUnit_iff_isUnit_det _).mpr kappaK2_isUnit
  intro h
  exact IsUnit.ne_zero hu h

/-- Hindernis der kleinsten Eichfixierung auch fuer K = 2: `{a_0, C_A} = 0` fuer alle
Moden, weil `P'` keinen Nullmodenanteil traegt. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  simp

theorem pb_a0_cv : pb a0 cv = 0 := by
  simp

theorem pb_a0_C0 : pb a0 Cc0 = 0 := by
  simp

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  simp

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  simp

theorem pb_a0_Cs2 : pb a0 Cs2 = 0 := by
  simp

theorem pb_a0_Cc2 : pb a0 Cc2 = 0 := by
  simp

/-- Die zweite Bedingung `c` ist traegig: `{c, C_cos 1} = -u_1/2` und
`{c, C_cos 2} = -u_2`. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  simp

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  simp

theorem pb_cv_Cs2 : pb cv Cs2 = 0 := by
  simp

theorem pb_cv_Cc2 : pb cv Cc2 = -u2 := by
  simp

/-- Eichmatrix fuer K = 2 mit denselben zwei festen Bedingungen in der Reihenfolge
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
  fin_cases j <;> simp [gaugeK2]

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
