import Lean
import Mathlib


/-!
Kettenklammern des getrimmten gemeinsamen Modells (Phase 5)

Formalisiert wird die algebraische Seite der in `work/phase5_modfamilie.py` gemessenen
Entartung: Auf der getrimmten Scheibe des konformen Regulators (§19.7) lauten die drei
Projektionen der Impulsconstraint

    C_0 = 0,
    C_1 = -P_c / 3,
    C_2 = P_1 / 3 - p_0 q / 2,

und ihre gegenseitigen Poisson-Klammern verschwinden *identisch*, nicht nur auf der
Constraintflaeche. Die Klammermatrix der Kette ist daher die Nullmatrix und kann nicht
nach Dirac invertiert werden; das ist der Grund, warum die Reduktion beim Uebergang von
der getrimmten zur erweiterten Modalfamilie nicht stetig ist.

Indexkonvention der Observablen (10 kanonische Variablen, siehe §19.7 und
`work/phase4_model.py`): Konfiguration `alpha_0, alpha_1, alpha_c, c, q` auf den Indices
0..4, kanonisch dazu impulsive `P_0, P_1, P_c, p_0, p_q` auf den Indices 5..9. Die
Poisson-Klammer ist `{f,g} = sum_i (d_{q_i} f d_{p_i} g - d_{p_i} f d_{q_i} g)`.

Reichweite: Die Aussage gilt im Polynomring der kanonischen Koordinaten, also fuer die
*polynomiellen* Observablen des getrimmten Modells auf der alpha_c-Scheibe. Sie sagt
nichts ueber die Closed-Form-Bessel-Ausdruecke von Hbar (die nicht polynomiell sind),
nichts ueber die Klammer {C_2, Hbar} (deren Nichtverschwinden numerisch gemessen ist),
und nichts ueber die erweitert Familie, deren Kettenklammern nur als Quadraturen
vorliegen und deren Rangmessung numerisch bleibt.
-/

namespace Phase5Kettenklammer

open MvPolynomial

/-- Observablenring: Polynome in den zehn kanonischen Koordinaten. -/
abbrev Obs := MvPolynomial (Fin 10) ℚ

/-- Konfigurationsvariable `i` (Index `0..4`). -/
def qv (i : Fin 5) : Obs := X (Fin.castSucc i)

/-- Kanonisch konjugierte Impulsvariable zu `i` (Index `5..9`). -/
def pv (i : Fin 5) : Obs := X (⟨i.val + 5, by omega : Fin 10⟩)

/-- Poisson-Klammer im Polynomring. -/
def pb (f g : Obs) : Obs :=
  ∑ i : Fin 5, derivative (Fin.castSucc i) f * derivative (⟨i.val + 5, by omega : Fin 10⟩) g -
    derivative (⟨i.val + 5, by omega : Fin 10⟩) f * derivative (Fin.castSucc i) g

/-- Die drei Projektionen der Impulsconstraint auf der getrimmten Scheibe (§19.7). -/
def C0 : Obs := 0
def C1 : Obs := -(1 / 3 : ℚ) * pv 2
def C2 : Obs := (1 / 3 : ℚ) * pv 1 - (1 / 2 : ℚ) * pv 3 * qv 4

/-! Kontrollen der Klammer selbst -/

/-- Nichtdegeneraz-Kontrolle: kanonische Paare haben die erwartete Klammer. -/
theorem pb_kanonisch : pb (qv 4) (pv 4) = 1 := by
  unfold pb qv pv
  simp only [Fin.sum_univ_five, derivative_X, derivative_C, derivative_mul, derivative_sub,
            derivative_add, derivative_one]
  ring

/-- Die Klammer ist alternierend auf dem Polynomring. -/
theorem pb_schief (f g : Obs) : pb f g + pb g f = 0 := by
  unfold pb
  rw [Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-! Hauptsaetze: die Kette ist identisch entartet -/

theorem pb_C0_C1 : pb C0 C1 = 0 := by
  unfold pb C0
  simp

theorem pb_C0_C2 : pb C0 C2 = 0 := by
  unfold pb C0
  simp

/-- Der eigentliche Inhalt: $\\{C_1,C_2\\}$ verschwindet als Polynomidentitaet, weil $C_1$
nur vom Impuls $P_c$ und $C_2$ von keinem der zu $C_1$ konjugierten Konfigurations-
variablen abhaengt. -/
theorem pb_C1_C2 : pb C1 C2 = 0 := by
  unfold pb C1 C2 qv pv
  simp only [Fin.sum_univ_five, derivative_X, derivative_C, derivative_mul, derivative_sub,
            derivative_add, derivative_one]
  ring

/-- Klammermatrix der Kette als explizite $3\\times3$-Matrix. -/
def chainMatrix : Matrix (Fin 3) (Fin 3) Obs :=
  !![0, pb C0 C1, pb C0 C2;
     -(pb C0 C1), 0, pb C1 C2;
     -(pb C0 C2), -(pb C1 C2), 0]

theorem chainMatrix_zero : chainMatrix = 0 := by
  unfold chainMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pb_C0_C1, pb_C0_C2, pb_C1_C2]

/-- Folgerung: die Dirac-Matrix der Kette ist singulaer, eine Inversion nach Dirac
existeert fuer diese Constraintmenge nicht. -/
theorem chain_det_zero : Matrix.det chainMatrix = 0 := by
  rw [chainMatrix_zero]
  simp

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
