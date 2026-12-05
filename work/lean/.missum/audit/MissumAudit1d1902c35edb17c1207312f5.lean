import Lean
import Mathlib
/-
Beweis: Korrigierte Impulsconstraint-Kette des K=1-Modells
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KettenRang
Aussage: Mit dem Term P alpha' erfüllen die Projektionen drei Klammeridentitäten, und die Kette schließt mit C = C_c + p_0 q/2.
-/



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
als Polynomidentitaeten im Observablenring ueber Q und das Schliessen der Kette mit
C_hat = C_c + p_0 q/2. Die numerische Auswertung am Kontrollpunkt (Wert `-1/6`)
steht in `work/phase8_k1_projektionen.py` und ist dort exakt verifiziert.

Konventionen: Polynomring `R = MvPolynomial Nat Q` in den zehn kanonischen
Koordinaten des K=1-Modells, Indexkonvention 0=a_0, 1=a_1, 2=b_1, 3=c, 4=q und
5=P_0, 6=P_1, 7=P_c, 8=p_0, 9=p_q. Der unendliche Variablenring macht die
Indexentscheidungen der formalen Ableitung `pderiv` reduzierbar; die endliche
Zahlschranke der Variablen ist dabei kein algebraisches Merkmal der Kette.
Partielle Ableitung ist die formale Ableitung `pderiv`, die Poisson-Klammer die
explizite Summe ueber die fuenf kanonischen Paare. Kein Koeffizient wird
spezialisiert. Skalare werden als Konstanten `C (1/2)`, `C (1/3)` geschrieben,
weil der Polynomring keine Division durch eine natuerliche Zahl traegt.

Beweistechnik: Die Ableitungsgesetze `d_X`, `d_C`, `d_mul`, `d_add`, `d_sub`
sowie alle Koordinaten- und Kettendefinitionen tragen das `simp`-Attribut.
`unfold pb` loest nur die Klammerdefinition auf; volles `simp` loest die
uebrigen Definitionen fixpunktstabil auf, wertet die formalen Ableitungen
koordinatenweise aus und reduziert die geschlossenen Indexentscheidungen;
`try ring` schliesst die verbleibende Polynomidentitaet. -/

noncomputable section

open MvPolynomial

namespace Phase8Kette

abbrev R := MvPolynomial Nat ℚ

/-- Formale partielle Ableitung nach der kanonischen Variable `i`. -/
def d (i : Nat) : R → R := fun p => (pderiv i) p

@[simp] theorem d_X (i j : Nat) : d i (X j) = (if j = i then (1 : R) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

@[simp] theorem d_C (i : Nat) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

@[simp] theorem d_mul (i : Nat) (f g : R) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

@[simp] theorem d_add (i : Nat) (f g : R) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

@[simp] theorem d_sub (i : Nat) (f g : R) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

/-- Koordinaten gemaess Indexkonvention; alle tragen `simp`. -/
@[simp] def a0 : R := X 0
@[simp] def a1 : R := X 1
@[simp] def b1 : R := X 2
@[simp] def cv : R := X 3
@[simp] def q : R := X 4
@[simp] def P0 : R := X 5
@[simp] def P1 : R := X 6
@[simp] def Pc : R := X 7
@[simp] def p0 : R := X 8
@[simp] def pq : R := X 9

/-- Poisson-Klammer als Summe ueber die fuenf kanonischen Paare
`(a_0,P_0), (a_1,P_1), (b_1,P_c), (c,p_0), (q,p_q)`. -/
def pb (f g : R) : R :=
  (d 0 f * d 5 g - d 5 f * d 0 g) +
    (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) +
    (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

/-- Kontrolle der Klammerkonvention an drei kanonischen Paaren. -/
theorem pb_kanonisch_a1_P1 : pb a1 P1 = 1 := by
  unfold pb
  simp
  try ring

theorem pb_kanonisch_b1_Pc : pb b1 Pc = 1 := by
  unfold pb
  simp
  try ring

theorem pb_kanonisch_q_pq : pb q pq = 1 := by
  unfold pb
  simp
  try ring

/-- Kettenelemente der korrigierten Constraint (K=1); Skalare als Konstanten;
alle tragen `simp`. -/
@[simp] def C0 : R := b1 * P1 - a1 * Pc
@[simp] def Cs : R := C (1 / 2) * P0 * b1 - C (1 / 3) * Pc
@[simp] def Cc : R := C (1 / 3) * P1 - C (1 / 2) * (P0 * a1 + p0 * q)

/-- Geschlossene Form der ersten Klammer: `{C_0, C_s} = P_0 a_1/2 - P_1/3`. -/
theorem pb_C0_Cs : pb C0 Cs = C (1 / 2) * X 1 * X 5 - C (1 / 3) * X 6 := by
  unfold pb
  simp
  try ring

/-- Geschlossene Form der zweiten Klammer: `{C_0, C_c} = P_0 b_1/2 - P_c/3 = C_s`. -/
theorem pb_C0_Cc : pb C0 Cc = C (1 / 2) * X 5 * X 2 - C (1 / 3) * X 7 := by
  unfold pb
  simp
  try ring

/-- Die dritte Klammer verschwindet identisch: `{C_s, C_c} = 0`. -/
theorem pb_Cs_Cc : pb Cs Cc = 0 := by
  unfold pb
  simp
  try ring

/-- Die Kette schliesst mit `C_hat = C_c + p_0 q/2`:
`{C_0,C_s} = -C_hat`, `{C_0,C_hat} = C_s`, `{C_s,C_hat} = 0`. -/
@[simp] def Chat : R := Cc + C (1 / 2) * p0 * q

/-- Erste Kettenrelation: `{C_0,C_s} = -C_hat`. -/
theorem pb_C0_Cs_eq_neg_Chat : pb C0 Cs + Chat = 0 := by
  unfold pb
  simp
  try ring

/-- Zweite Kettenrelation: `{C_0, C_hat} = C_s`. -/
theorem pb_C0_Chat : pb C0 Chat = Cs := by
  unfold pb
  simp
  try ring

/-- Dritte Kettenrelation: `{C_s, C_hat} = 0`. -/
theorem pb_Cs_Chat : pb Cs Chat = 0 := by
  unfold pb
  simp
  try ring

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
