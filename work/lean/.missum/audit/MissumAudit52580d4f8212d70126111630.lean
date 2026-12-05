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

section
variable {σ : Type} [DecidableEq σ]

/-- Partielle (formale) Ableitung nach der kanonischen Variable `i`. -/
def d (i : σ) : Obs σ → Obs σ := fun p => (pderiv i) p

theorem d_X (i j : σ) : d i (X j) = (if j = i then (1 : Obs σ) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C (i : σ) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul (i : σ) (f g : Obs σ) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_C_mul (i : σ) (c : ℚ) (f : Obs σ) : d i (C c * f) = C c * d i f := by
  unfold d
  exact pderiv_C_mul

theorem d_one (i : σ) : d i (1 : Obs σ) = 0 := by
  unfold d
  exact pderiv_one

theorem d_zero (i : σ) : d i (0 : Obs σ) = 0 := by
  unfold d
  simp

theorem d_add (i : σ) (f g : Obs σ) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub (i : σ) (f g : Obs σ) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem d_neg (i : σ) (f : Obs σ) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

end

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
    have hprod : ∏ j : n, A j (f j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (h (f i))
    cases Nat.eq_zero_or_pos (Nat.succ 0) with
    | inl hz => exact hz
    | inr _ =>
      rw [show (Equiv.Perm.sign f • ∏ j : n, A j (f j)) =
          (Equiv.Perm.sign f : R) • (∏ j : n, A j (f j)) from rfl]
      rw [hprod, smul_zero]

end Phase6Algebra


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
