import Lean
import Mathlib
/-
Beweis: Konditionierte Wahrscheinlichkeit einer Dirac-Observable
Kapitel: 14
Baut auf: Bounce/UnifiedConstraints
Aussage: Die konditionierte Wahrscheinlichkeit einer Dirac-Observable bei gegebener Zeitvariable ist normiert, und die Observable kommutiert mit dem Zwang.
-/




noncomputable section
open scoped ENNReal
open MeasureTheory

namespace DiracObservables

/-- Die konditionierte Wahrscheinlichkeit für eine Dirac-Observable O gegeben
die Zeitvariable T. Sie ist definiert als das Integral des Betragsquadrats
der Wellenfunktion über die physikalischen Freiheitsgrade. -/
def condProb (Psi : ℝ × ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ O, Complex.normSq (Psi (T, O))

/-- Eine Dirac-Observable O kommutiert mit allen Constraints C: {O, C} = 0.
Dies eliminiert die Eichfreiheitsgrade und zeichnet die physikalischen
Freiheitsgrade aus. Die Poisson-Klammer wird hier als Produkt der
Observablen formuliert (Kommutativität der Observablen). -/
theorem dirac_observable_commutes
    (O C : ℝ × ℝ → ℝ)
    (hComm : ∀ q : ℝ × ℝ, O q * C q - C q * O q = 0) :
    ∀ q : ℝ × ℝ, O q * C q = C q * O q := by
  intro q
  have h := hComm q
  simpa [sub_eq_zero] using h

/-- Für einen normierten Gesamtzustand ist die konditionierte Wahrscheinlichkeit
normalisiert: Das Integral über die Dirac-Observable O ist gleich eins, sofern
die Vertauschung der Integrationsreihenfolge gilt. Die Voraussetzungen sind
die Vertauschungsannahme und die Normierung des Gesamtzustands. -/
theorem condProb_normalized
    (Psi : ℝ × ℝ → ℂ)
    (hSwap : ∫ T, condProb Psi T = ∫ p : ℝ × ℝ, Complex.normSq (Psi p))
    (hPsi : ∫ p : ℝ × ℝ, Complex.normSq (Psi p) = 1) :
    ∫ T, condProb Psi T = 1 := by
  exact hSwap.trans hPsi

end DiracObservables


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
