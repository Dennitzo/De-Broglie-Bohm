import Lean
import Mathlib
/-
Beweis: Dirac-Klammer des K=2-Sektors
Kapitel: 19
Baut auf: Funktional/Modenturm/DiracKlassifikation
Aussage: Für ein Zweitklassenpaar mit Klammer K ungleich 0 ist die Dirac-Klammer schiefsymmetrisch und annulliert beide Zwänge.
-/



/-!
Phase 13 (q2, K=2-Sektor): strukturelle Aussagen zur Dirac-Klammer eines
zweiten-Klasse-Paares (C1, C2) mit K = {C1, C2} ungleich null.

Verwendete Konvention (identisch zu work/phase13_k2_sektor.py):

  {f, g}_D  =  {f, g} + ( {f, C1}{C2, g} - {f, C2}{C1, g} ) / K .

Die Aussagen sind rein algebraisch und hängen nicht an der speziellen
Realisierung durch das Modenmodell.  Formalisiert wird:

  1.  Aus Additivität und Alterniertheit folgt Schiefsymmetrie.
  2.  Die Dirac-Korrektur ist schiefsymmetrisch.
  3.  Die Dirac-Klammer mit einer der beiden Zwangsbedingungen verschwindet;
      das ist genau die Rechnung, die das Vorzeichen der Korrektur festlegt.

Die Jacobi-Identität der Dirac-Klammer wird hier nicht formalisiert; sie ist
Classical Result und im Modell separat symbolisch geproeft.
-/

namespace Phase13Dirac

variable {F : Type} [Field F]

/-- Aus Additivität in beiden Argumenten und Alterniertheit folgt Schiefsymmetrie.
    Kein Hinweis auf die Charakteristik noetig: 0 = {x+y, x+y} liefert direkt
    {x, y} + {y, x} = 0. -/
theorem skew_of_alternating (brk : F → F → F)
    (hadd1 : ∀ a b c : F, brk (a + b) c = brk a c + brk b c)
    (hadd2 : ∀ a b c : F, brk a (b + c) = brk a b + brk a c)
    (hrefl : ∀ x : F, brk x x = 0) :
    ∀ x y : F, brk x y = -brk y x := by
  intro x y
  have h0 := hrefl (x + y)
  rw [hadd1, hadd2, hadd2, hrefl x, hrefl y] at h0
  -- h0 : 0 + brk x y + (brk y x + 0) = 0
  rw [zero_add, add_zero] at h0
  -- h0 : brk x y + brk y x = 0   (kein Ordnungssatz noetig, daher kein linarith)
  exact eq_neg_of_add_eq_zero_left h0

/-- Die durch ein zweites-Klasse-Paar korrigierte Klammer ist schiefsymmetrisch.
    Benutzt nur Schiefsymmetrie von {.,.} und Kommutativitaet des Produkts. -/
theorem dirac_schief (brk : F → F → F)
    (hschief : ∀ x y : F, brk x y = -brk y x)
    (C1 C2 : F) (hK : brk C1 C2 ≠ 0) :
    ∀ f g : F,
      brk f g + (brk f C1 * brk C2 g - brk f C2 * brk C1 g) / brk C1 C2
        = -(brk g f + (brk g C1 * brk C2 f - brk g C2 * brk C1 f) / brk C1 C2) := by
  intro f g
  -- Alle Klammern der rechten Seite auf die gleiche Argumentordnung bringen.
  have e1 : brk g f = -brk f g := hschief g f
  have e2 : brk g C1 = -brk C1 g := hschief g C1
  have e3 : brk g C2 = -brk C2 g := hschief g C2
  have e4 : brk C2 f = -brk f C2 := hschief C2 f
  have e5 : brk C1 f = -brk f C1 := hschief C1 f
  rw [e1, e2, e3, e4, e5]
  field_simp [hK]
  ring

/-- Hauptsatz dieser Datei: die Dirac-Klammer mit einer Zwangsbedingung
   verschwindet identisch.  Beide Zweige zusammen sind die Aussage, dass die
   Loesungsflaeche C1 = C2 = 0 gegenueber der durch {.,.}_D gegebenen
   Fortpflanzung invariant ist.  Das Vorzeichen der Korrektur ist durch diese
   Rechnung eindeutig bestimmt. -/
theorem dirac_annihilates (brk : F → F → F)
    (hadd1 : ∀ a b c : F, brk (a + b) c = brk a c + brk b c)
    (hadd2 : ∀ a b c : F, brk a (b + c) = brk a b + brk a c)
    (hrefl : ∀ x : F, brk x x = 0)
    (C1 C2 g : F) (hK : brk C1 C2 ≠ 0) :
    brk C1 g + (brk C1 C1 * brk C2 g - brk C1 C2 * brk C1 g) / brk C1 C2 = 0 ∧
    brk C2 g + (brk C2 C1 * brk C2 g - brk C2 C2 * brk C1 g) / brk C1 C2 = 0 := by
  have hskew := skew_of_alternating brk hadd1 hadd2 hrefl
  have hc11 : brk C1 C1 = 0 := hrefl C1
  have hc22 : brk C2 C2 = 0 := hrefl C2
  have hc21 : brk C2 C1 = -brk C1 C2 := hskew C2 C1
  constructor
  · rw [hc11]
    field_simp [hK]
    ring
  · rw [hc22, hc21]
    field_simp [hK]
    ring

/-- Nichtausartung der Klammermatrix: die schiefe 2x2-Matrix zu {C1, C2} ist
   genau dann invertierbar, wenn {C1, C2} ungleich null ist.  Das ist das
   Kriterium zweiter Klasse, das im Rechenblatt fuer die Projektionen benutzt
   wird; hier wird die Inverse explizit angegeben und als beideseitige inverse
   Matrix nachgerechnet. -/
theorem klammermatrix_invertierbar (K : F) (hK : K ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F := !![0, K; -K, 0]
    let N : Matrix (Fin 2) (Fin 2) F := !![0, -K⁻¹; K⁻¹, 0]
    M * N = 1 ∧ N * M = 1 := by
  intro M N
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_succ, hK]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_succ, hK]

end Phase13Dirac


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
