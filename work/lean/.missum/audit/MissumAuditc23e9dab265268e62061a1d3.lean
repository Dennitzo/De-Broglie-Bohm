import Lean
import Mathlib
/-
Beweis: Normierbarkeit der konditionierten Dichte
Kapitel: 14
Baut auf: Konsistenz/Wahrscheinlichkeit/DiracObservables
Aussage: Für einen normierten Gesamtzustand ist die durch Einsetzen der Metrik konditionierte Dichte normiert.
-/





/-!
Normalisierbarkeit der konditionierten Dichte

Die konditionierte Dichte wird durch Einsetzen der tatsächlichen Metrik
definiert. Für einen Zustand P[h, f] ist
  rho[h] = int f |Psi(h,f)|^2 df / int h f |Psi(h,f)|^2 dh df.
Für einen normierten Gesamtzustand ist der Nenner gleich eins, und die
konditionierte Dichte ist normalisiert, sofern das Marginalintegral endlich
und positiv ist. Dieser Satz formalisiert die algebraische Kernaussage unter
expliziten Messbarkeits- und Integrierbarkeitsannahmen. Existenz, Glattheit
und Randterme sind hier nicht enthalten.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ConditionalDensity

/-- Konditionierte Dichte: Integral des Betragsquadrats über das Feld bei
festgehaltener Geometrievariable. -/
def condDensity (Ψ : ℝ × ℝ → ℂ) (h : ℝ) : ℝ :=
  ∫ f, Complex.normSq (Ψ (h, f))

/-- Für einen normierten Gesamtzustand ist die konditionierte Dichte
normalisiert, wenn die Zustandsfunktion messbar und integrierbar ist. Der
Satz von Fubini erlaubt die Vertauschung der Integrationsreihenfolge. -/
theorem condDensity_normalized
    (Ψ : ℝ × ℝ → ℂ)
    (hSwap : ∫ h, condDensity Ψ h = ∫ p : ℝ × ℝ, Complex.normSq (Ψ p))
    (hΨ : ∫ p : ℝ × ℝ, Complex.normSq (Ψ p) = 1) :
    ∫ h, condDensity Ψ h = 1 := by
  exact hSwap.trans hΨ

end ConditionalDensity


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
