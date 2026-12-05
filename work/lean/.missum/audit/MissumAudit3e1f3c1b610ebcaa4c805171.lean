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

Reichweite. Formalisiert sind: (i) das vollstaendige Verschwinden der Klammermatrix
fuer K = 1, eps_m = 0 einschliesslich ihres Blocks und seines 2x2-Minors;
(ii) die sechs ueberlebenden Klammerausdruecke fuer K = 2, eps_m = 0, deren Werte mit
den Eintraegen `paarmuster, eps_m=0, K=2` der symbolischen Rechnung uebereinstimmen;
(iii) die Nichtnullheit der Determinante des 4x4-Blocks, also eines Minors der Ordnung
2K = 4, gefolgert aus einer festen rationalen Auswertung. Die exakte Gestalt dieses
Minors als Monom `p_0^4 u_1^4 / 64` liefert die symbolische Rechnung, sie ist hier
nicht behauptet; (iv) die Strukturoberschranke, dass eine antisymmetrische Matrix
ungerader Ordnung ueber einem Integritaetsring mit `2 != 0` Determinante null hat, und
ihre Anwendung auf die Kettenmatrix von K = 2; (v) die Vertraeglichkeit der
Eichbedingungen `a_j`, formalisiert als Nichtnullheit der Determinante von
`kappa[A,j] = d C_A / d Pa_j` fuer K = 1 und K = 2; (vi) das Hindernis der kleinsten
Eichfixierung: `{a_0, C_A} = 0` identisch in allen Moden, weil `P'` keinen
Nullmodenanteil traegt, weshalb die Zeile von `a_0` in der (2+2K+1)-Eichmatrix
verschwindet und deren Determinante null ist.

Nicht formalisiert und im Manuskript als numerisch ausgewiesen sind: Rangbestimmung
ueber Toleranzen, Konditionzahlen, die Quadratur in M, die Sektoren eps_m = 1 und alle
K >= 3, deren Minorpolynome nicht expandiert wurden, und die Rang-Nullheits-Bilanz
des nichttrivialen Kerns der Kettenmatrix.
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
Determinante null. Beweis ueber die Permutationsschreibweise der Determinante: jeder
Faktorproduct enthaelt den Nullfaktor dieser Zeile. -/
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
def pb (f g : R) : R :=
  (pderiv 0 f * pderiv 5 g - pderiv 5 f * pderiv 0 g) +
    (pderiv 1 f * pderiv 6 g - pderiv 6 f * pderiv 1 g) +
    (pderiv 2 f * pderiv 7 g - pderiv 7 f * pderiv 2 g) +
    (pderiv 3 f * pderiv 8 g - pderiv 8 f * pderiv 3 g) +
    (pderiv 4 f * pderiv 9 g - pderiv 9 f * pderiv 4 g)

theorem pb_kanonisch_b1_H1 : pb b1 H1 = 1 := by
  unfold pb b1 H1
  simp

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  unfold pb u1 pi1
  simp

/-- Antikommutativitaet der Klammer als Polynomidentitaet. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Die drei Constraintprojektionen der Kette im getrimmten Sektor: die geschlossenen
Formen `C_0 = 0`, `C_sin 1 = -H_1/3`, `C_cos 1 = Pi_1/3 - p_0 u_1/2`. -/
def Cc0 : R := 0
def Cs1 : R := C (-(1 / 3 : ℚ)) * H1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1

theorem pb_C0_Cs1 : pb Cc0 Cs1 = 0 := by
  unfold pb Cc0
  simp

theorem pb_C0_Cc1 : pb Cc0 Cc1 = 0 := by
  unfold pb Cc0
  simp

/-- Kern des Rangsprungs im getrimmten Fall: `Cs1` haengt nur von `H_1` ab, `Cc1` nur
von `Pi_1`, `p_0` und `u_1`. Der zu `u_1` kanonisch konjugierte Impuls `pi_1` kommt in
`Cs1` nicht vor, und die zu `H_1` konjugierte Konfiguration `b_1` kommt in `Cc1` nicht
vor; deshalb verschwindet die Klammer identisch. -/
theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = 0 := by
  unfold pb Cs1 Cc1
  simp

/-- Klammermatrix der Kette: identisch die Nullmatrix. -/
def omegaK1 : Matrix (Fin 3) (Fin 3) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0]

theorem omegaK1_zero : omegaK1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omegaK1, pb_C0_Cs1, pb_C0_Cc1, pb_Cs1_Cc1]

/-- Determinante der getrimmten Klammermatrix: null, weil die erste Zeile null ist. -/
theorem omegaK1_det_zero : Matrix.det omegaK1 = 0 :=
  det_eq_zero_of_row_eq omegaK1 0 (by
    intro j
    fin_cases j <;> simp [omegaK1, pb_C0_Cs1, pb_C0_Cc1])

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
  fin_cases i <;> fin_cases j <;> simp [blockK1, pb_Cs1_Cc1]

theorem blockK1_det_zero : Matrix.det blockK1 = 0 :=
  det_eq_zero_of_row_eq blockK1 0 (by
    intro j
    fin_cases j <;> simp [blockK1, pb_Cs1_Cc1])

/-- Vertraeglichkeit der Eichbedingungen `a_j`: die Matrix
`kappa[A,j] = d C_A / d Pa_j` ist bis auf Vorzeichen die Klammer `{Pa_j, C_A}`; ihre
Eintraege sind zustandsunabhaengig. -/
def kappaK1 : Matrix (Fin 2) (Fin 2) R :=
  !![pderiv 6 Cs1, pderiv 7 Cs1; pderiv 6 Cc1, pderiv 7 Cc1]

theorem kappaK1_vals : kappaK1 = !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaK1, Cs1, Cc1]

/-- Feste rationale Auswertung als Ringhomomorphismus. Sie wird nur benutzt, um die
Nichtnullheit einer Polynomdeterminante auf eine rationale Rechnung zurueckzufuehren. -/
def st : Fin 10 → ℚ := fun _ => 0

def ev : R →+* ℚ := MvPolynomial.eval₂_hom (RingHom.id ℚ) st

/-- Die Determinante von `kappa` ist das Monom `1/9`, also nicht null: die Eichbedingungen
`a_1` haengen mit den Impulsprojektionen zusammen. Wert stimmt mit dem Eintrag `kappa,
K=1` der symbolischen Rechnung. -/
theorem kappaK1_det_val : ev (Matrix.det kappaK1) = (1 / 9 : ℚ) := by
  unfold kappaK1 ev st
  simp

theorem kappaK1_det_ne_zero : Matrix.det kappaK1 ≠ 0 := by
  intro h
  have hc : ev (Matrix.det kappaK1) = 0 := by
    rw [h]
    exact map_zero ev
  rw [kappaK1_det_val] at hc
  norm_num at hc

/-- Hindernis der kleinsten Eichfixierung: die Klammer von `a_0` mit jeder Mode
verschwindet identisch, weil `P'` keinen Nullmodenanteil traegt, das heisst
`d P_0 C_A = 0` fuer alle `A`. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  unfold pb a0
  simp

theorem pb_a0_cv : pb a0 cv = 0 := by
  unfold pb a0 cv
  simp

theorem pb_a0_C0 : pb a0 Cc0 = 0 := by
  unfold pb a0 Cc0
  simp

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  unfold pb a0 Cs1
  simp

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  unfold pb a0 Cc1
  simp

/-- Dagegen lebt die Klammer der zweiten festen Bedingung `c`:
`{c, C_cos 1} = -u_1/2`, weil `Cc1` von `p_0` abhaengt. Das Hindernis liegt also
ausschliesslich an der Bedingung `a_0`, nicht an der Eichfixierung insgesamt. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  unfold pb cv Cs1
  simp

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb cv Cc1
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
  fin_cases j <;>
    simp [gaugeK1, pb_a0_a0, pb_a0_cv, pb_a0_C0, pb_a0_Cs1, pb_a0_Cc1]

/-- Determinante der (2+2K+1)-Eichmatrix: null, weil die Zeile von `a_0` identisch
verschwindet. Das ist der algebraische Grund fuer die numerisch festgestellte
Singularitaet der Zwei-Bedingungs-Eichfixierung. -/
theorem gaugeK1_det_zero : Matrix.det gaugeK1 = 0 :=
  det_eq_zero_of_row_eq gaugeK1 0 gaugeK1_row_zero

end Phase6Getrimmt

/- Abschnitt: erweiterte Kette K = 2 im Paritaetssektor eps_m = 0 mit Minorzeugnis -/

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
def pb (f g : R) : R :=
  (pderiv 0 f * pderiv 8 g - pderiv 8 f * pderiv 0 g) +
    (pderiv 1 f * pderiv 9 g - pderiv 9 f * pderiv 1 g) +
    (pderiv 2 f * pderiv 10 g - pderiv 10 f * pderiv 2 g) +
    (pderiv 3 f * pderiv 11 g - pderiv 11 f * pderiv 3 g) +
    (pderiv 4 f * pderiv 12 g - pderiv 12 f * pderiv 4 g) +
    (pderiv 5 f * pderiv 13 g - pderiv 13 f * pderiv 5 g) +
    (pderiv 6 f * pderiv 14 g - pderiv 14 f * pderiv 6 g) +
    (pderiv 7 f * pderiv 15 g - pderiv 15 f * pderiv 7 g)

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  unfold pb u1 pi1
  simp

theorem pb_kanonisch_u2_pi2 : pb u2 pi2 = 1 := by
  unfold pb u2 pi2
  simp

/-- Antikommutativitaet der Klammer. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Die fuenf Constraintprojektionen der Kette im Paritaetssektor: die geschlossenen
Formen `C_0 = 0`, `C_cos m = m Pi_m/3 - m p_0 u_m/2` und
`C_sin m = -m H_m/3 - (1/2) sum_j pi_j (|j-m| u_|j-m| - (j+m) u_{j+m})` fuer `m = 1, 2`
mit weggelassenen Moden ausserhalb `K = 2`. -/
def Cc0 : R := 0
def Cs1 : R := C (-(1 / 3 : ℚ)) * H1 + pi1 * u2 - C (1 / 2 : ℚ) * pi2 * u1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1
def Cs2 : R := C (-(2 / 3 : ℚ)) * H2 - C (1 / 2 : ℚ) * pi1 * u1
def Cc2 : R := C (2 / 3 : ℚ) * Pi2 - p0 * u2

/- Die vier identisch verschwindenden Klammern mit `C_0` und die sechs ueberlebenden
Klammern; ihre Werte stimmen mit den Eintraegen `paarmuster, eps_m=0, K=2` der
symbolischen Rechnung ueberein. -/

theorem pb_C0_Cs1 : pb Cc0 Cs1 = 0 := by
  unfold pb Cc0
  simp

theorem pb_C0_Cc1 : pb Cc0 Cc1 = 0 := by
  unfold pb Cc0
  simp

theorem pb_C0_Cs2 : pb Cc0 Cs2 = 0 := by
  unfold pb Cc0
  simp

theorem pb_C0_Cc2 : pb Cc0 Cc2 = 0 := by
  unfold pb Cc0
  simp

theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = C (1 / 2 : ℚ) * p0 * u2 := by
  unfold pb Cs1 Cc1
  simp

theorem pb_Cs1_Cs2 : pb Cs1 Cs2 = C (1 / 2 : ℚ) * pi1 * u2 + C (1 / 4 : ℚ) * pi2 * u1 := by
  unfold pb Cs1 Cs2
  simp

theorem pb_Cs1_Cc2 : pb Cs1 Cc2 = -(C (1 / 2 : ℚ) * p0 * u1) := by
  unfold pb Cs1 Cc2
  simp

theorem pb_Cc1_Cs2 : pb Cc1 Cs2 = C (1 / 4 : ℚ) * p0 * u1 := by
  unfold pb Cc1 Cs2
  simp

theorem pb_Cc1_Cc2 : pb Cc1 Cc2 = 0 := by
  unfold pb Cc1 Cc2
  simp

theorem pb_Cs2_Cc2 : pb Cs2 Cc2 = 0 := by
  unfold pb Cs2 Cc2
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

/-- Feste rationale Auswertung: `p_0 = 1`, `u_1 = 1`, uebrige Koordinaten null. -/
def st : Fin 16 → ℚ := fun i => if i = 13 then 1 else if i = 6 then 1 else 0

def ev : R →+* ℚ := MvPolynomial.eval₂_hom (RingHom.id ℚ) st

/-- In diesem Polynomring ueber `Q` ist `2` von null verschieden; die Auswertung als
Ringhomomorphismus nach `Q` liefert den Beweis. Damit ist die Voraussetzung des
Strukturlemmas erfuellt. -/
theorem two_ne_zero_R : (2 : R) ≠ 0 := by
  intro h
  have hq := congrArg ev h
  simp only [map_two, map_zero] at hq
  norm_num at hq

/-- Minorzeugnis: die Determinante des Blocks der Ordnung `2K = 4` ist das Monom
`p_0^4 u_1^4 / 64` ausgewertet an der Stelle `p_0 = u_1 = 1`, also `1/64 != 0`. Damit
ist der Rang des Blocks generisch gleich `4`. -/
theorem blockK2_det_val : ev (Matrix.det blockK2) = (1 / 64 : ℚ) := by
  unfold blockK2 ev st
  simp

theorem blockK2_det_ne_zero : Matrix.det blockK2 ≠ 0 := by
  intro h
  have hc : ev (Matrix.det blockK2) = 0 := by
    rw [h]
    exact map_zero ev
  rw [blockK2_det_val] at hc
  norm_num at hc

/-- Die Kette hat die Laenge `2K+1 = 5` und ihre Klammermatrix ist antisymmetrisch. -/
theorem omegaK2_antisymm : omegaK2.transpose = -omegaK2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaK2]

/-- Strukturoberschranke aus der Antisymmetrie ungerader Ordnung: `det omega = 0`,
damit `rang omega <= 2K`. Zusammen mit dem Minorzeugnis hat die Kettenmatrix einen
nicht verschwindenden Minor der Ordnung `2K = 4` und verschwindende Determinante. -/
theorem omegaK2_det_zero : Matrix.det omegaK2 = 0 :=
  Phase6Algebra.det_antisymm_odd (k := 2) two_ne_zero_R omegaK2 omegaK2_antisymm

theorem minor_ordnung_4_nicht_null_und_oberschranke :
    Matrix.det blockK2 ≠ 0 ∧ Matrix.det omegaK2 = 0 :=
  ⟨blockK2_det_ne_zero, omegaK2_det_zero⟩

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
  fin_cases i <;> fin_cases j <;> simp [kappaK2, Cs1, Cc1, Cs2, Cc2]

/-- Determinante von `kappa` fuer `K = 2`: Wert `4/81`, also nicht null; stimmt mit dem
Eintrag `kappa, K=2` der symbolischen Rechnung. -/
theorem kappaK2_det_val : ev (Matrix.det kappaK2) = (4 / 81 : ℚ) := by
  unfold kappaK2 ev st
  simp

theorem kappaK2_det_ne_zero : Matrix.det kappaK2 ≠ 0 := by
  intro h
  have hc : ev (Matrix.det kappaK2) = 0 := by
    rw [h]
    exact map_zero ev
  rw [kappaK2_det_val] at hc
  norm_num at hc

/-- Hindernis der kleinsten Eichfixierung auch fuer K = 2: `{a_0, C_A} = 0` fuer alle
Moden, weil `P'` keinen Nullmodenanteil traegt. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  unfold pb a0
  simp

theorem pb_a0_cv : pb a0 cv = 0 := by
  unfold pb a0 cv
  simp

theorem pb_a0_C0 : pb a0 Cc0 = 0 := by
  unfold pb a0 Cc0
  simp

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  unfold pb a0 Cs1
  simp

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  unfold pb a0 Cc1
  simp

theorem pb_a0_Cs2 : pb a0 Cs2 = 0 := by
  unfold pb a0 Cs2
  simp

theorem pb_a0_Cc2 : pb a0 Cc2 = 0 := by
  unfold pb a0 Cc2
  simp

/-- Die zweite Bedingung `c` ist traegig: `{c, C_cos 1} = -u_1/2` und
`{c, C_cos 2} = -u_2`. -/
theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb cv Cc1
  simp

theorem pb_cv_Cc2 : pb cv Cc2 = -u2 := by
  unfold pb cv Cc2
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
  fin_cases j <;>
    simp [gaugeK2, pb_a0_a0, pb_a0_cv, pb_a0_C0, pb_a0_Cs1, pb_a0_Cc1, pb_a0_Cs2,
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
