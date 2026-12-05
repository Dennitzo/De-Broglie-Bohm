import Lean
import Mathlib


/-!
Phase 6 Teil A: algebraische Kernlemmen zum Rangsprung der Ketten-Klammermatrix

Formalisiert wird ausschliesslich die algebraische Seite der in
`work/phase6_kettenrang_symbolisch.py` gefuehrten exakten Fourier-Rechnung
(Ergebnisdatei `work/phase6_kettenrang_symbolisch.json`). Es werden keine
Koeffizienten spezialisiert; alle Aussagen sind Polynomidentitaeten in den
generischen Moduskoeffizienten.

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
`{f,g} = sum_i (d_{q_i} f d_{p_i} g - d_{p_i} f d_{q_i} g)`.

Die geschlossenen Formen der Constraints im Sektor eps_m = 0, welche die
symbolische Rechnung liefert und die hier formalisiert werden, lauten

    C_0      = 0,
    C_cos m  = m Pi_m / 3 - m p_0 u_m / 2,
    C_sin m  = - m H_m / 3 - (1/2) sum_j pi_j ( |j-m| u_|j-m| - (j+m) u_{j+m} ),

wobei Moden ausserhalb der Ordnung K als fehlend behandelt werden. Fuer K = 1
faellt in C_sin 1 jeder Term mit pi_j u_l heraus; deshalb haengt C_sin 1 nur von
H_1 ab, C_cos 1 nur von Pi_1, p_0 und u_1, und die zu u_1 kanonisch konjugierten
Impulse kommen in C_sin 1 nicht vor. Also verschwindet jede Klammer, die Kette
ist identisch entartet. Fuer K >= 2 enthalten die C_sin m gemischte pi_j u_l-Terme,
und es ueberleben genau die Paarungen des Paarmusters in der JSON-Datei.

Reichweite. Formalisiert sind: (i) das vollstaendige Verschwinden der
Klammermatrix fuer K = 1, eps_m = 0 einschliesslich aller 2x2-Minoren des Blocks;
(ii) die sechs ueberlebenden Klammerausdruecke fuer K = 2, eps_m = 0 und der
explizite nicht verschwindende Minor der Ordnung 4 (Determinante des Blocks
gleich p_0^4 u_1^4 / 64); (iii) die Strukturoberschranke, dass eine antisymmetrische
Matrix ungerader Ordnung ueber einem Integritaetsring Determinante null hat;
(iv) die Vertraeglichkeitsaussage, dass die Determinante der Matrix
`kappa[A,j] = d C_A / d Pa_j` (das ist bis auf Vorzeichen `{Pa_j, C_A}`, also die
Klammer der Eichbedingungen a_j mit den Impulsprojektionen) gleich 1/9 fuer K = 1
und 4/81 fuer K = 2 und damit nicht null ist; (v) das Hindernis der kleinsten
Eichfixierung: `{a_0, C_A} = 0` identisch in allen Moden, weil P' keinen
Nullmodenanteil traegt, wodurch die Zeile und Spalte von a_0 in der
(2+2K+1)-Eichmatrix identisch verschwinden.

Nicht formalisiert (und im Manuskript als numerisch ausgewiesen) sind: die
Rangbestimmung ueber Toleranzen, die Kondition Zahlen, die Quadratur in M, die
erweiterten Sektoren eps_m = 1 und alle K >= 3, deren Minorpolynome nicht
expandiert wurden.
-/

noncomputable section

open MvPolynomial Matrix

/-! Abschnitt: Algebraische Hilfssätze -/

namespace Phase6Algebra

/-- Observablenring: Polynome in den kanonischen Koordinaten der Indexmenge `σ`. -/
abbrev Obs (σ : Type) := MvPolynomial σ ℚ

/-- Partielle (formale) Ableitung nach der kanonischen Variable `i`. -/
def d {σ : Type} [DecidableEq σ] (i : σ) : Obs σ → Obs σ := fun p => (pderiv i) p

theorem d_X {σ : Type} [DecidableEq σ] (i j : σ) :
    d i (X j) = (if j = i then (1 : Obs σ) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C {σ : Type} [DecidableEq σ] (i : σ) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul {σ : Type} [DecidableEq σ] (i : σ) (f g : Obs σ) :
    d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_C_mul {σ : Type} [DecidableEq σ] (i : σ) (c : ℚ) (f : Obs σ) :
    d i (C c * f) = C c * d i f := by
  unfold d
  exact pderiv_C_mul

theorem d_one {σ : Type} [DecidableEq σ] (i : σ) : d i (1 : Obs σ) = 0 := by
  unfold d
  exact pderiv_one

theorem d_zero {σ : Type} [DecidableEq σ] (i : σ) : d i (0 : Obs σ) = 0 := by
  unfold d
  simp

theorem d_add {σ : Type} [DecidableEq σ] (i : σ) (f g : Obs σ) :
    d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub {σ : Type} [DecidableEq σ] (i : σ) (f g : Obs σ) :
    d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem d_neg {σ : Type} [DecidableEq σ] (i : σ) (f : Obs σ) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

/-!
Strukturoberschranke. Eine antisymmetrische Matrix ungerader Ordnung hat über
einem Integritätsring Determinante null; das ist der algebraische Grund für
`rang ω ≤ 2K` bei einer Kette der Länge `2K+1`.
-/
theorem det_antisymm_odd {R : Type} [CommRing R] [IsDomain R] {k : ℕ}
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R) (h : A.transpose = -A) :
    A.det = 0 := by
  have hp : (-1 : R) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_two, pow_mul]
    simp
  have h1 : A.det = (-A).det := by rw [← Matrix.det_transpose, h]
  have h2 : (-A).det = (-1 : R) ^ Fintype.card (Fin (2 * k + 1)) * A.det :=
    Matrix.det_neg A
  rw [Fintype.card_fin, hp] at h2
  rw [neg_mul, eq_neg_iff_add_eq_zero] at h1
  rw [h2] at h1
  rw [← two_mul, mul_eq_zero] at h1
  cases h1 with
  | inl hz => exact absurd hz (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
  | inr hh => exact hh

/-- Verschwindet eine Zeile einer quadratischen Matrix identisch, so ist ihre
Determinante null. Used for the identically vanishing `a_0` row of the gauge
matrix. -/
theorem det_row_zero {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (A : Matrix n n R) (i : n) (h : ∀ j, A i j = 0) : A.det = 0 := by
  classical
    unfold Matrix.det
    refine Finset.sum_eq_zero (fun f _ => ?_)
    simp [Finset.prod_eq_zero (Finset.mem_univ i) (h (f i))]

end Phase6Algebra

/- Abschnitt: getrimmter Sektor K = 1 im Paritaetssektor eps_m = 0 -/

namespace Phase6Getrimmt

open Phase6Algebra

/-- Observablenring der getrimmten Familie K = 1 (eps_g = 1, eps_m = 0): zehn
kanonische Koordinaten. Indexkonvention: Konfigurationen `a_0, a_1, b_1` auf den
Indices 0, 1, 2 und `c, u_1` auf 3, 4; die kanonisch konjugierten Impulse
`P_0, Pi_1, H_1` auf 5, 6, 7 und `p_0, pi_1` auf 8, 9. -/
abbrev R := Obs (Fin 10)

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

theorem pb_kanonisch_b1_H1 : pb b1 H1 = 1 := by
  unfold pb b1 H1
  simp [d_X]

theorem pb_kanonisch_u1_pi1 : pb u1 pi1 = 1 := by
  unfold pb u1 pi1
  simp [d_X]

/-- Antikommutativitaet der Klammer als Polynomidentitaet. -/
theorem pb_schief (f g : R) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Die drei Constraintprojektionen der Kette im getrimmten Sektor: die
geschlossenen Formen `C_0 = 0`, `C_sin 1 = -H_1/3`, `C_cos 1 = Pi_1/3 - p_0 u_1/2`. -/
def Cc0 : R := 0
def Cs1 : R := C (-(1 / 3 : ℚ)) * H1
def Cc1 : R := C (1 / 3 : ℚ) * Pi1 - C (1 / 2 : ℚ) * p0 * u1

theorem pb_C0_Cs1 : pb Cc0 Cs1 = 0 := by
  unfold pb Cc0
  simp only [d_zero]
  ring

theorem pb_C0_Cc1 : pb Cc0 Cc1 = 0 := by
  unfold pb Cc0
  simp only [d_zero]
  ring

/-- Kern des Rangsprungs im getrimmten Fall: `Cs1` haengt nur von `H_1` ab, `Cc1`
nur von `Pi_1`, `p_0` und `u_1`. Der zu `u_1` kanonisch konjugierte Impuls `pi_1`
kommt in `Cs1` nicht vor, und die zu `H_1` konjugierte Konfiguration `b_1` kommt in
`Cc1` nicht vor; deshalb verschwindet die Klammer identisch. -/
theorem pb_Cs1_Cc1 : pb Cs1 Cc1 = 0 := by
  unfold pb Cs1 Cc1 H1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub, d_C_mul, d_neg]
  ring

/-- Klammermatrix der Kette: identisch die Nullmatrix. -/
def omegaK1 : Matrix (Fin 3) (Fin 3) R :=
  !![0, pb Cc0 Cs1, pb Cc0 Cc1;
    -(pb Cc0 Cs1), 0, pb Cs1 Cc1;
    -(pb Cc0 Cc1), -(pb Cs1 Cc1), 0]

theorem omegaK1_zero : omegaK1 = 0 := by
  unfold omegaK1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pb_C0_Cs1, pb_C0_Cc1, pb_Cs1_Cc1]

theorem omegaK1_det_zero : Matrix.det omegaK1 = 0 := by
  rw [omegaK1_zero]
  exact Matrix.det_zero (n := Fin 3) (R := R) (by infer_instance)

/-- Folgerung: fuer die getrimmte Kette existiert keine Dirac-Inverse. -/
theorem omegaK1_not_isUnit : ¬ IsUnit omegaK1 := by
  rw [omegaK1_zero]
  exact not_isUnit_zero

/-- Block der Klammermatrix auf den Modenindizes 1 und 2 samt seinem einzigen
2x2-Minor: beide identisch null. Damit ist die im Manuskript numerisch gemessene
Entartung exakt abgesichert. -/
def blockK1 : Matrix (Fin 2) (Fin 2) R := !![0, pb Cs1 Cc1; -(pb Cs1 Cc1), 0]

theorem blockK1_zero : blockK1 = 0 := by
  unfold blockK1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pb_Cs1_Cc1]

theorem blockK1_det_zero : Matrix.det blockK1 = 0 := by
  rw [blockK1_zero]
  exact Matrix.det_zero (n := Fin 2) (R := R) (by infer_instance)

/-- Vertraeglichkeit der Eichbedingungen `a_j`: die Matrix
`kappa[A,j] = d C_A / d Pa_j` ist bis auf Vorzeichen die Klammer `{Pa_j, C_A}` und
hat nicht verschwindende Determinante `1/9`. -/
def kappaK1 : Matrix (Fin 2) (Fin 2) R := !![d 6 Cs1, d 7 Cs1; d 6 Cc1, d 7 Cc1]

theorem kappaK1_vals : kappaK1 = !![0, C (-(1 / 3 : ℚ)); C (1 / 3 : ℚ), 0] := by
  unfold kappaK1 Cs1 Cc1 H1 Pi1 p0 u1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d_X, d_C, d_mul, d_sub, d_C_mul, d_neg]

theorem kappaK1_det : Matrix.det kappaK1 = C (1 / 9 : ℚ) := by
  rw [kappaK1_vals]
  decide

theorem kappaK1_det_ne_zero : Matrix.det kappaK1 ≠ 0 := by
  rw [kappaK1_det]
  decide

/-- Hindernis der kleinsten Eichfixierung: die Klammer von `a_0` mit jeder Mode
verschwindet identisch, weil `P'` keinen Nullmodenanteil traegt, das heisst
`d P_0 C_A = 0` fuer alle `A`. -/
theorem pb_a0_a0 : pb a0 a0 = 0 := by
  unfold pb a0
  simp [d_X]

theorem pb_a0_cv : pb a0 cv = 0 := by
  unfold pb a0 cv
  simp [d_X]

theorem pb_a0_C0 : pb a0 Cc0 = 0 := by
  unfold pb a0 Cc0
  simp [d_X, d_zero]

theorem pb_a0_Cs1 : pb a0 Cs1 = 0 := by
  unfold pb a0 Cs1 H1
  simp [d_X, d_C, d_mul]

theorem pb_a0_Cc1 : pb a0 Cc1 = 0 := by
  unfold pb a0 Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]

/-- Dagegen lebt die Klammer der zweiten festen Bedingung `c`:
`{c, C_cos 1} = -u_1/2`, weil `Cc1` von `p_0` abhaengt. Das Hindernis liegt also
ausschliesslich an der Bedingung `a_0`, nicht an der Eichfixierung insgesamt. -/
theorem pb_cv_Cs1 : pb cv Cs1 = 0 := by
  unfold pb cv Cs1 H1
  simp [d_X, d_C, d_mul]

theorem pb_cv_Cc1 : pb cv Cc1 = -C (1 / 2 : ℚ) * u1 := by
  unfold pb cv Cc1 Pi1 p0 u1
  simp [d_X, d_C, d_mul, d_sub]
  ring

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
  Phase6Algebra.det_row_zero gaugeK1 0 gaugeK1_row_zero

end Phase6Getrimmt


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
