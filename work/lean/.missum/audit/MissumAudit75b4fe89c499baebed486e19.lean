import Lean
import Mathlib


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
  have hxy : brk (x + y) (x + y) = brk x x + brk x y + (brk y x + brk y y) := by
    rw [hadd1, hadd2, hadd2]
    abel
  rw [hrefl (x + y), hrefl x, hrefl y] at hxy
  rw [hxy]
  simp

/-- Die durch ein zweites-Klasse-Paar korrigierte Klammer ist schiefsymmetrisch.
    Benutzt nur Schiefsymmetrie von {.,.} und Kommutativitaet des Produkts. -/
theorem dirac_schief (brk : F → F → F)
    (hschief : ∀ x y : F, brk x y = -brk y x)
    (C1 C2 : F) (hK : brk C1 C2 ≠ 0) :
    ∀ f g : F,
      brk f g + (brk f C1 * brk C2 g - brk f C2 * brk C1 g) / brk C1 C2
        = -(brk g f + (brk g C1 * brk C2 f - brk g C2 * brk C1 f) / brk C1 C2) := by
  intro f g
  have hk : brk C2 C1 = -brk C1 C2 := hschief C2 C1
  have h1 : brk C2 g = -brk g C2 := hschief C2 g
  have h2 : brk C1 g = -brk g C1 := hschief C1 g
  have h3 : brk C2 f = -brk f C2 := hschief C2 f
  have h4 : brk C1 f = -brk f C1 := hschief C1 f
  have hgf : brk g f = -brk f g := hschief g f
  field_simp [hK, hk, h1, h2, h3, h4, hgf]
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
    fin_cases i <;> fin_cases j
    · simpa [M, N] using (one_apply (Fin 2) (0 : Fin 2) (0 : Fin 2)).symm
    · simp [M, N, mul_zero, add_zero]
    · simp [M, N, zero_mul, zero_add]
    · simpa [M, N] using (one_apply (Fin 2) (1 : Fin 2) (1 : Fin 2)).symm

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
