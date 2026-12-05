import Lean
import Mathlib
/-
Beweis: Algebraischer Kern der Dirac-Klassifikation
Kapitel: 19
Baut auf: GeometrieFeld/ADM/ADMConstraintLegendre
Aussage: Für eine Poisson-Klammer und ein Zweitklassenpaar mit invertierbarer Klammer annulliert die Dirac-Klammer die Zwänge und ist schiefsymmetrisch.
-/



/-
  Algebraischer Kern der Dirac-Klassifikation, wie sie in Abschnitt 19.8 des Manuskripts
  verwendet wird.

  Voraussetzungen. R ist ein Koerpoer, k ist eine Poisson-Klammer auf R (bilinear,
  schiefsymmetrisch, alternierend, Produktregel im zweiten Argument). Chi1 und chi2 sind
  die beiden zweiten Klass constraints C_c und D mit Klammer W = {chi1, chi2}, die als
  Element des Koerpers invertierbar angenommen wird (im Modell: W ungleich null auf der
  alpha_c-Scheibe). H ist die projizierte Hamilton-Constraint, S die Cos-Komponente
  C_s, D der Sekundaerconstraint, B = {D, H}.

  Getestet werden genau die Identitaeten, die Abschnitt 19.8 benutzt:
    (1) die Dirac-Klammer haelt chi1 und chi2 stark auf null (definierende Eigenschaft),
    (2) die totale Hamilton-Funktion H + u*C mit u = {D,H}/W hat mit allen vier
        constraints Klammern, die im von den constraints erzeugten Ideal liegen,
    (3) H allein erfuellt das nicht, sobald B ungleich null ist - das ist die
        Kernaussage, dass H nicht erstklassig ist,
    (4) die exakte Identitaet zwischen Dirac-Entwicklung und Entwicklung mit der totalen
        Hamilton-Funkung einschliesslich der Korrekturglieder, und ihre Konsequenz auf
        der Constraintflaeche.

  Nicht behauptet wird nichts Numerisches: die Range von W, {H,D} und u sind Messwerte
  und stehen im Manuskript bei den Zahlen.
-/

/-- Poisson-Klammer als Struktur: bilinear, schiefsymmetrisch, alternierend,
Produktregel im zweiten Argument. Die Produktregel im ersten Argument folgt aus der
Schiefsymmetrie und wird unten als eigenener Hilfssatz nachgewiesen. -/
structure PoissonKlammer (R : Type*) [CommRing R] where
  pb : R → R → R
  add_left : ∀ x y z, pb (x + y) z = pb x z + pb y z
  add_right : ∀ x y z, pb x (y + z) = pb x y + pb x z
  antisym : ∀ x y, pb x y = -pb y x
  leibniz_right : ∀ x y z, pb x (y * z) = y * pb x z + z * pb x y
  self_vanish : ∀ x, pb x x = 0

namespace DiracKern

/-- Dirac-Klammer zum Paar (chi1, chi2) mit Poisson-Matrix
omega = [[0, W], [-W, 0]], also
{F,G}_D = {F,G} + ({F,chi2}{G,chi1} - {F,chi1}{G,chi2}) / W. -/
def diracKlammer {R : Type*} [Field R] (k : PoissonKlammer R) (chi1 chi2 W : R) :
    R → R → R :=
  fun F G => k.pb F G + (k.pb F chi2 * k.pb G chi1 - k.pb F chi1 * k.pb G chi2) / W

/-- Produktregel im ersten Argument, gefolgert aus Schiefsymmetrie und rechter
Produktregel. -/
lemma produkt_erstes_argument {R : Type*} [CommRing R] (k : PoissonKlammer R)
    (u C z : R) : k.pb (u * C) z = u * k.pb C z + C * k.pb u z := by
  rw [k.antisym, k.leibniz_right z u C, k.antisym z C, k.antisym z u]
  ring

theorem dirac_halierung_chi1 {R : Type*} [Field R] (k : PoissonKlammer R)
    (chi1 chi2 W G : R) (hCD : k.pb chi1 chi2 = W) (hW : W ≠ 0) :
    diracKlammer k chi1 chi2 W chi1 G = 0 := by
  unfold diracKlammer
  rw [hCD, k.self_vanish, k.antisym chi1 G]
  field_simp [hW]
  ring

theorem dirac_halierung_chi2 {R : Type*} [Field R] (k : PoissonKlammer R)
    (chi1 chi2 W G : R) (hCD : k.pb chi1 chi2 = W) (hW : W ≠ 0) :
    diracKlammer k chi1 chi2 W chi2 G = 0 := by
  unfold diracKlammer
  rw [k.self_vanish, k.antisym chi2 chi1, hCD, k.antisym chi2 G]
  field_simp [hW]
  ring

theorem dirac_antisymsymmetrisch {R : Type*} [Field R] (k : PoissonKlammer R)
    (chi1 chi2 W F G : R) (hW : W ≠ 0) :
    diracKlammer k chi1 chi2 W F G = -diracKlammer k chi1 chi2 W G F := by
  unfold diracKlammer
  rw [k.antisym F G]
  field_simp [hW]
  ring

/-- Der Zweitklassenblock ist genau dann aufloesbar, wenn W ungleich null ist. Die
zwei zugeoerigen Halierungen der Dirac-Klammer sind dirac_halierung_chi1 und
dirac_halierung_chi2. Die Rangaussage der Poisson-Matrix ist numerisch geprueft
(work/phase4_dirac_klaerung.py) und wird hier nicht formal behauptet. -/
theorem zweitklassenblock_aufloesbar {R : Type*} [Field R] (W : R) (hW : W ≠ 0) :
    ∃ s : R, s * W = 1 := by
  refine ⟨W⁻¹, ?_⟩
  field_simp [hW]

/-- Totale Hamilton-Funktion: Klammer mit D. Das Ergebnis liegt im Ideal der constraints. -/
theorem ht_klammer_D {R : Type*} [Field R] (k : PoissonKlammer R)
    (H C D W u : R) (hCD : k.pb C D = W) (hW : W ≠ 0) (hu : u = k.pb D H / W) :
    k.pb (H + u * C) D = C * k.pb u D := by
  have huW : k.pb D H = u * W := by
    rw [hu]
    field_simp [hW]
  rw [k.add_left, produkt_erstes_argument k u C D, k.antisym H D, hCD, huW]
  ring

/-- Totale Hamilton-Funktion: Klammer mit C. -/
theorem ht_klammer_C {R : Type*} [Field R] (k : PoissonKlammer R)
    (H C D u : R) (hCH : k.pb C H = D) :
    k.pb (H + u * C) C = -D + C * k.pb u C := by
  rw [k.add_left, produkt_erstes_argument k u C C, k.self_vanish, k.antisym H C, hCH]
  ring

/-- Totale Hamilton-Funktion: Klammer mit S. -/
theorem ht_klammer_S {R : Type*} [Field R] (k : PoissonKlammer R)
    (H S C u : R) (hHS : k.pb H S = 0) (hCS : k.pb C S = 0) :
    k.pb (H + u * C) S = C * k.pb u S := by
  rw [k.add_left, produkt_erstes_argument k u C S, hHS, hCS]
  ring

/-- Totale Hamilton-Funktion: Klammer mit H selbst. -/
theorem ht_klammer_H {R : Type*} [Field R] (k : PoissonKlammer R)
    (H C D u : R) (hCH : k.pb C H = D) :
    k.pb (H + u * C) H = u * D + C * k.pb u H := by
  rw [k.add_left, produkt_erstes_argument k u C H, k.self_vanish, hCH]
  ring

/-- Auf der Constraintflaeche (dort sind C und D null) verschwinden alle vier Klammern
der totalen Hamilton-Funktion: sie ist erstklassig. -/
theorem ht_erstklassig_auf_flaeche {R : Type*} [Field R] (k : PoissonKlammer R)
    (H S C D W u : R) (hCD : k.pb C D = W) (hW : W ≠ 0) (hu : u = k.pb D H / W)
    (hHS : k.pb H S = 0) (hCS : k.pb C S = 0) (hCH : k.pb C H = D)
    (hC : C = 0) (hD : D = 0) :
    k.pb (H + u * C) C = 0 ∧ k.pb (H + u * C) D = 0 ∧ k.pb (H + u * C) S = 0 ∧
      k.pb (H + u * C) H = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht_klammer_C k H C D u hCH, hD, hC]
    ring
  · rw [ht_klammer_D k H C D W u hCD hW hu, hC]
    ring
  · rw [ht_klammer_S k H S C u hHS hCS, hC]
    ring
  · rw [ht_klammer_H k H C D u hCH, hD, hC]
    ring

/-- H allein ist nicht erstklassig, sobald B = {D,H} ungleich null ist - genau der im
Modell gemessene Fall. -/
theorem H_allein_nicht_erstklassig {R : Type*} [Field R] (k : PoissonKlammer R)
    (H D : R) (hB : k.pb D H ≠ 0) : k.pb H D ≠ 0 := by
  intro h
  apply hB
  have := k.antisym D H
  rw [this, h]
  ring

/-- Exakte Identitaet zwischen Dirac-Entwicklung und Entwicklung mit der totalen
Hamilton-Funktion: die Korrekturglieder sind explizit. -/
theorem dirac_entspricht_total {R : Type*} [Field R] (k : PoissonKlammer R)
    (H C D W u : R) (hCH : k.pb C H = D) (hW : W ≠ 0)
    (hu : u = k.pb D H / W) (F : R) :
    diracKlammer k C D W F H =
      k.pb F (H + u * C) - k.pb F D * (D / W) - C * k.pb F u := by
  have huW : k.pb D H = u * W := by
    rw [hu]
    field_simp [hW]
  unfold diracKlammer
  rw [k.antisym H C, hCH, k.antisym H D, huW, k.add_right, k.leibniz_right F u C,
    k.antisym F C]
  field_simp [hW]
  ring

/-- Auf der Constraintflaeche fallen beide Entwicklungen zusammen: das ist der im
Manuskript gemessene Feldvergleich. -/
theorem dirac_entspricht_total_auf_flaeche {R : Type*} [Field R] (k : PoissonKlammer R)
    (H C D W u : R) (hCH : k.pb C H = D) (hW : W ≠ 0)
    (hu : u = k.pb D H / W) (hC : C = 0) (hD : D = 0) (F : R) :
    diracKlammer k C D W F H = k.pb F (H + u * C) := by
  rw [dirac_entspricht_total k H C D W u hCH hW hu F, hD, hC]
  ring

end DiracKern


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
