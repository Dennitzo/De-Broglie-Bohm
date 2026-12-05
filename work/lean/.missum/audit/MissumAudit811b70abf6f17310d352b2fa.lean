import Lean
import Mathlib
/-
Beweis: Kettenklammern des getrimmten Modells
Kapitel: 19
Baut auf: Funktional/Modenturm/DiracKlassifikation
Aussage: Für die Vergleichsconstraint r = P'/3 - p phi' ohne das Glied P alpha' aus Abschnitt 19.6 verschwinden die gegenseitigen Poisson-Klammern der drei Projektionen identisch, und die Kettenmatrix ist singulär; unter der korrigierten Impulsconstraint gilt das nicht.
-/



/-!
Kettenklammern des getrimmten gemeinsamen Modells (Phase 5)

Formalisiert wird die algebraische Seite der in `work/phase5_modfamilie.py` gemessenen
Entartung. Auf der getrimmten Scheibe des konformen Regulators (Abschnitt 19.7) lauten
die drei Projektionen der Impulsconstraint

    C0 = 0,
    C1 = - P_c / 3,
    C2 = P_1 / 3 - p_0 q / 2,

und ihre gegenseitigen Poisson-Klammern verschwinden identisch, nicht bloss auf der
Constraintflaeche. Die Klammermatrix der Kette ist deshalb die Nullmatrix; eine
Inversion nach Dirac existiert fuer diese Constraintmenge nicht. Das ist der algebraische
Grund dafuer, dass die Constraintreduktion beim Uebergang von der getrimmten zur
erweiterten Modalfamilie nicht stetig ist.

Indexkonvention (zehn kanonische Variablen, siehe Abschnitt 19.7 und
`work/phase4_model.py`): Konfiguration `alpha_0, alpha_1, alpha_c, c, q` auf den Indices
0 bis 4, die kanonisch konjugierten Impulse `P_0, P_1, P_c, p_0, p_q` auf den Indices
5 bis 9. Die Poisson-Klammer ist `{f,g} = sum_i (d_{q_i} f d_{p_i} g - d_{p_i} f d_{q_i} g)`
und wird hier als explizite Summe ueber die fuenf kanonischen Paare definiert.

Partielle Ableitungen werden mit der formalen Ableitung `pderiv` des Polynomrings
(`Mathlib.Algebra.MvPolynomial.PDeriv`) gebildet; sie sind rein algebraisch und haben
mit der Ableitung der Analysis nichts zu tun.

Reichweite. Die Aussagen gelten im Polynomring der kanonischen Koordinaten, also fuer
polynomiale Observablen des getrimmten Modells auf der alpha_c-Scheibe. Ausgesprochen
und nicht enthalten sind: die Bessel-Closed-Form-Ausdruecke von Hbar (nicht polynomiell),
die Klammer `{C2, Hbar}` (deren Nichtverschwinden numerisch gemessen ist), und die
erweiterte Modalfamilie, deren Kettenklammern nur als Quadraturen vorliegen und deren
Rangmessung numerisch bleibt.
-/

noncomputable section

namespace Phase5Kettenklammer

open MvPolynomial

/-- Observablenring: Polynome in den zehn kanonischen Koordinaten. -/
abbrev Obs := MvPolynomial (Fin 10) ℚ

/-- Partielle Ableitung nach der kanonischen Variable `i` (formale Ableitung des
Polynomrings, kein analytischer Limes). -/
def d (i : Fin 10) : Obs → Obs := fun p => (pderiv i) p

/-- Konfigurations- und Impulsvariablen gemäss Indexkonvention. -/
def a0 : Obs := X 0
def a1 : Obs := X 1
def ac : Obs := X 2
def cv : Obs := X 3
def qv : Obs := X 4
def P0 : Obs := X 5
def P1 : Obs := X 6
def Pc : Obs := X 7
def p0 : Obs := X 8
def pq : Obs := X 9

/-! Hilfslemma-Batterie: die Ableitung auf Erzeugern, Konstanten und Produkten. -/

theorem d_X (i j : Fin 10) : d i (X j) = (if j = i then (1 : Obs) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

theorem d_C (i : Fin 10) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

theorem d_mul (i : Fin 10) (f g : Obs) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

theorem d_C_mul (i : Fin 10) (c : ℚ) (f : Obs) : d i (C c * f) = C c * d i f := by
  unfold d
  exact pderiv_C_mul

theorem d_one (i : Fin 10) : d i (1 : Obs) = 0 := by
  unfold d
  exact pderiv_one

theorem d_zero (i : Fin 10) : d i (0 : Obs) = 0 := by
  unfold d
  simp

theorem d_add (i : Fin 10) (f g : Obs) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

theorem d_sub (i : Fin 10) (f g : Obs) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

theorem d_neg (i : Fin 10) (f : Obs) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

/-- Poisson-Klammer als explizite Summe über die fünf kanonischen Paare. -/
def pb (f g : Obs) : Obs :=
  (d 0 f * d 5 g - d 5 f * d 0 g) +
    (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) +
    (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

/-- Die drei Projektionen der Impulsconstraint auf der getrimmten Scheibe (19.7). -/
def C0 : Obs := 0
def C1 : Obs := C (-(1 / 3 : ℚ)) * Pc
def C2 : Obs := C (1 / 3 : ℚ) * P1 - C (1 / 2 : ℚ) * p0 * qv

/-! Kontrollen der Klammer selbst -/

/-- Kontrolle der Klammerkonvention: das kanonische Paar `(q, p_q)` hat die erwartete
Klammer `1`. -/
theorem pb_kanonisch_q : pb qv pq = 1 := by
  unfold pb qv pq
  simp [d_X]

/-- Kontrolle der Klammerkonvention: das kanonische Paar `(alpha_c, P_c)` hat die
erwartete Klammer `1`. -/
theorem pb_kanonisch_ac : pb ac Pc = 1 := by
  unfold pb ac Pc
  simp [d_X]

/-- Die Klammer ist alternierend (Antikommutativitaet als Polynomidentitaet). -/
theorem pb_schief (f g : Obs) : pb f g + pb g f = 0 := by
  unfold pb
  ring

/-- Ueberlebende Klammer der Kette: `{C2, p_q} = - p_0 / 2`. Sie zeigt, dass die Kette
nicht trivial ist, sondern gerade die *gegenseitigen* Klammern verschwinden. -/
theorem pb_C2_pq : pb C2 pq = -C (1 / 2 : ℚ) * p0 := by
  unfold pb C2 p0 qv P1 pq
  simp [d_X, d_C, d_mul, d_sub]

/-! Hauptsaetze: die Kette ist identisch entartet -/

theorem pb_C0_C1 : pb C0 C1 = 0 := by
  unfold pb C0
  simp only [d_zero]
  ring

theorem pb_C0_C2 : pb C0 C2 = 0 := by
  unfold pb C0
  simp only [d_zero]
  ring

/-- Der eigentliche Inhalt: `{C1, C2}` verschwindet als Polynomidentitaet, weil `C1` nur
vom Impuls `P_c` abhaengt und `C2` von keiner der dazu konjugierten
Konfigurationsvariablen. -/
theorem pb_C1_C2 : pb C1 C2 = 0 := by
  unfold pb C1 C2 Pc P1 p0 qv
  simp [d_X, d_C, d_mul, d_sub, d_neg]

/-- Klammermatrix der Kette als explizite drei mal drei Matrix. -/
def chainMatrix : Matrix (Fin 3) (Fin 3) Obs :=
  !![0, pb C0 C1, pb C0 C2;
    -(pb C0 C1), 0, pb C1 C2;
    -(pb C0 C2), -(pb C1 C2), 0]

theorem chainMatrix_zero : chainMatrix = 0 := by
  unfold chainMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pb_C0_C1, pb_C0_C2, pb_C1_C2]

/-- Folgerung: die Dirac-Matrix der Kette ist singulaer, ihre Inversion existiert nicht. -/
theorem chain_det_zero : Matrix.det chainMatrix = 0 := by
  rw [chainMatrix_zero]
  exact Matrix.det_zero (n := Fin 3) (R := Obs) (by infer_instance : Nonempty (Fin 3))

/-- Dieselbe Aussage in der fuer die Reduktion massgeblichen Formulierung: die
Klammermatrix der Kette ist nicht invertierbar, es gibt also keine Dirac-Inverse. -/
theorem chain_not_invertible : ¬ IsUnit chainMatrix := by
  rw [chainMatrix_zero]
  exact not_isUnit_zero

end Phase5Kettenklammer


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
