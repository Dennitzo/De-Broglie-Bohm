import Lean
import Mathlib


/-!
Phase 8, algebraischer Kern: die korrigierte Impulsconstraint-Kette des K=1-Modells

Nach Phase 1 traegt die Impulsconstraint den konformen Geometrieimpuls-Term
`P alpha'`; die Galerkin-Projektionen auf `{1, sin theta, cos theta}` lauten damit
fuer den K=1-Modenansatz (alpha = a_0 + a_1 sin + b_1 cos, P = P_0 + 2 P_1 sin + 2 P_c cos,
phi = c + q sin, p = p_0 + 2 p_q sin):

    C_0 = b_1 P_1 - a_1 P_c ,   C_s = -P_c/3 + P_0 b_1/2 ,
    C_c = P_1/3 - (P_0 a_1 + p_0 q)/2 .

Das Vergleichsmodell ohne den `P alpha'`-Term (Abschnitt 19.7 bis 19.10 der alten
Druckfassung) liefert C_0 = 0 und damit die identisch entartete (Null-)Kettenmatrix.
Hier wird die KETTE DER KORRIGIERTEN CONSTRAINT formalisiert: ihre Poisson-Klammern
als Polynomidentitaeten im Observablenring ueber Q, das Schliessen der Kette mit
C_hat = C_c + p_0 q/2 und der Nachweis, dass die Kette nicht identisch entartet ist.

Konventionen wie in `work/phase6_kettenrang_lean.lean`: Polynomring
`R = MvPolynomial (Fin 10) Q` in den zehn kanonischen Koordinaten des K=1-Modells,
Indexkonvention 0=a_0, 1=a_1, 2=b_1, 3=c, 4=q und 5=P_0, 6=P_1, 7=P_c, 8=p_0, 9=p_q.
Partielle Ableitung ist die formale Ableitung `pderiv`, die Poisson-Klammer die
explizite Summe ueber die fuenf kanonischen Paare. Kein Koeffizient wird spezialisiert.
Skalare werden als Konstanten `C (1/2)`, `C (1/3)` geschrieben, weil der Polynomring
keine Division durch eine natuerliche Zahl traegt.

Beweistechnik: `unfold` loest die Definitionen auf, `simp only` wertet die formalen
Ableitungen koordinatenweise aus (`d_X`, `d_C`, `d_add`, `d_sub`, `d_mul` und `reduceIte`),
und `ring_nf` schliesst die verbleibende Polynomidentitaet. Die Kettenelemente sind
bewusst ohne Negationen als Argumente von `d` geschrieben, damit keine Negationsregel
benoetigt wird.
-/


noncomputable section

open MvPolynomial

namespace Phase8Kette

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

/-- Koordinaten gemaess Indexkonvention. -/
def a0 : R := X 0
def a1 : R := X 1
def b1 : R := X 2
def cv : R := X 3
def q : R := X 4
def P0 : R := X 5
def P1 : R := X 6
def Pc : R := X 7
def p0 : R := X 8
def pq : R := X 9

/-- Poisson-Klammer als Summe ueber die fuenf kanonischen Paare
`(a_0,P_0), (a_1,P_1), (b_1,P_c), (c,p_0), (q,p_q)`. -/
def pb (f g : R) : R :=
  (d 0 f * d 5 g - d 5 f * d 0 g) +
    (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) +
    (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

/-- Kontrolle der Klammerkonvention an den kanonischen Paaren. -/
theorem pb_kanonisch_a1_P1 : pb a1 P1 = 1 := by
  unfold pb a1 P1
  simp [d_X]

theorem pb_kanonisch_b1_Pc : pb b1 Pc = 1 := by
  unfold pb b1 Pc
  simp [d_X]

theorem pb_kanonisch_q_pq : pb q pq = 1 := by
  unfold pb q pq
  simp [d_X]

/-- Kettenelemente der korrigierten Constraint (K=1); Skalare als Konstanten. -/
def C0 : R := b1 * P1 - a1 * Pc
def Cs : R := C (1 / 2) * P0 * b1 - C (1 / 3) * Pc
def Cc : R := C (1 / 3) * P1 - C (1 / 2) * (P0 * a1 + p0 * q)

/-- Geschlossene Form der ersten Klammer: `{C_0, C_s} = P_0 a_1/2 - P_1/3`. -/
theorem pb_C0_Cs : pb C0 Cs = C (1 / 2) * X 1 * X 5 - C (1 / 3) * X 6 := by
  unfold pb C0 Cs
  simp only [d_X, d_C, d_sub, d_mul, reduceIte, a1, b1, P0, P1, Pc]
  ring_nf

/-- Geschlossene Form der zweiten Klammer: `{C_0, C_c} = P_0 b_1/2 - P_c/3 = C_s`. -/
theorem pb_C0_Cc : pb C0 Cc = C (1 / 2) * X 5 * X 2 - C (1 / 3) * X 7 := by
  unfold pb C0 Cc
  simp only [d_X, d_C, d_add, d_sub, d_mul, reduceIte, a1, b1, P0, P1, Pc, p0, q]
  ring_nf

/-- Die dritte Klammer verschwindet identisch: `{C_s, C_c} = 0`. -/
theorem pb_Cs_Cc : pb Cs Cc = 0 := by
  unfold pb Cs Cc
  simp only [d_X, d_C, d_add, d_sub, d_mul, reduceIte, a1, b1, P0, P1, Pc, p0, q]
  ring_nf

/-- Die Kette schliesst mit `C_hat = C_c + p_0 q/2`:
`{C_0,C_s} = -C_hat`, `{C_0,C_hat} = C_s`, `{C_s,C_hat} = 0`. -/
def Chat : R := Cc + C (1 / 2) * p0 * q

/-- Erste Kettenrelation, zurueckgefuehrt auf die beiden berechneten Klammern. -/
theorem pb_C0_Cs_eq_neg_Chat : pb C0 Cs + Chat = 0 := by
  unfold Chat
  rw [pb_C0_Cs, pb_C0_Cc]
  unfold Cc
  ring_nf

/-- Zweite Kettenrelation: `{C_0, C_hat} = C_s`. -/
theorem pb_C0_Chat : pb C0 Chat = Cs := by
  unfold Chat Cc
  unfold pb C0
  simp only [d_X, d_C, d_add, d_sub, d_mul, reduceIte, a1, b1, P0, P1, Pc, p0, q, Cs]
  ring_nf

/-- Dritte Kettenrelation: `{C_s, C_hat} = 0`. -/
theorem pb_Cs_Chat : pb Cs Chat = 0 := by
  unfold Chat Cc
  unfold pb Cs
  simp only [d_X, d_C, d_add, d_sub, d_mul, reduceIte, a1, b1, P0, P1, Pc, p0, q]
  ring_nf

/-- Die Kette ist NICHT identisch entartet: die erste Klammer ist als Polynom
ungleich null. Das ist der Gegenstand zum Vergleichsmodell, dessen C_0 identisch
verschwindet und dessen Kettenmatrix die Nullmatrix ist. -/
theorem pb_C0_Cs_ne_zero : pb C0 Cs ≠ 0 := by
  intro h
  rw [pb_C0_Cs] at h
  have h' := congrArg
    (MvPolynomial.eval (fun i : Fin 10 =>
      if (i : Fin 10) = 1 ∨ (i : Fin 10) = 5 then (1 : ℚ) else 0)) h
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, reduceIte] at h'
  norm_num at h'

/-! Kontrollpunkt der Manuskriptrechnung

Der Kontrollpunkt aus Abschnitt 19.8 des Manuskripts und aus
`work/phase8_k1_projektionen.py` lautet

    a_0 = a_1 = b_1 = c = P_c = p_q = 0,  p_0 = 1,  q = 1/3,  P_1 = 1/2,  P_0 = sqrt(5)/3 .

Die Polynomringe dieses Nachweises sind ueber Q aufgebaut; `P_0 = sqrt(5)/3` ist
irrational. Da am Kontrollpunkt `a_1 = 0` gilt, geht `P_0` in `{C_0,C_s}` nicht ein:
die geschlossene Form ist `P_0 a_1/2 - P_1/3`. Die folgende Auswertung setzt daher
`P_0 = 1`; das Ergebnis haengt an dieser Stelle nicht vom Wert von `P_0` ab. -/

/-- Rationale Auswertung am Kontrollpunkt: `q = 1/3`, `P_1 = 1/2`, `p_0 = 1`, `P_0 = 1`,
alle uebrigen Koordinaten null. -/
def kp : Fin 10 → ℚ := fun i =>
  if (i : Fin 10) = 4 then (1 / 3 : ℚ)
  else if (i : Fin 10) = 6 then (1 / 2 : ℚ)
  else if (i : Fin 10) = 5 then (1 : ℚ)
  else if (i : Fin 10) = 8 then (1 : ℚ)
  else 0

/-- Am Kontrollpunkt verschwinden alle drei Projektionen der korrigierten Constraint. -/
theorem kp_C0 : MvPolynomial.eval kp C0 = 0 := by
  unfold C0
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X, kp, reduceIte]
  norm_num

theorem kp_Cs : MvPolynomial.eval kp Cs = 0 := by
  unfold Cs
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, kp, reduceIte]
  norm_num

theorem kp_Cc : MvPolynomial.eval kp Cc = 0 := by
  unfold Cc
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kp, reduceIte]
  norm_num

/-- Am Kontrollpunkt hat die erste Kettenklammer den Wert `-1/6`; das ist der im
Manuskript angegebene Schliessungskoeffizient. -/
theorem pb_C0_Cs_am_Kontrollpunkt : MvPolynomial.eval kp (pb C0 Cs) = -(1 / 6 : ℚ) := by
  rw [pb_C0_Cs]
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, kp, reduceIte]
  norm_num

end Phase8Kette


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
