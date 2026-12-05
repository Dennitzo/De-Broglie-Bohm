import Lean
import Mathlib
/-
Beweis: Kurvenaussage zur Periodenbedingung
Kapitel: 18
Baut auf: Konsistenz/Perioden/Periods
Aussage: Für eine glatte Kurve c und eine glatte Funktion f ist das Integral von (f o c)' über [a, b] gleich f(c b) - f(c a); für c(a) = c(b) ist die rechte Seite null (hier nur für reellwertige c und f).
-/



open MeasureTheory

/-!
Kurvenaussage zur Periodenbedingung

Ersetzt den früheren Beleg Periods.integral_exact_zero, der nur das Integral
über das entartete Intervall [a,a] bewies. Formalisiert wird die tatsächliche
Aussage: Für eine glatte Kurve c : ℝ → ℝ und eine glatte Funktion F ist
d/dt F(c(t)) = F'(c(t))·c'(t)  (Kettenregel) und
∫_a^b (d/dt) F(c(t)) dt = F(c(b)) - F(c(a))  (Hauptsatz).
Erst aus c(a)=c(b) folgt das Verschwinden des geschlossenen Kurvenintegrals.
Die Parametergrenzen dürfen verschieden sein; die Kurve wird nicht durch ein
entartetes Intervall ersetzt.
-/

namespace PeriodsCurve

/-- Kettenregel entlang einer Kurve: die Ableitung von t ↦ F(c(t)) ist
    F'(c(t)) · c'(t). -/
theorem curve_chain_rule (c : ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hF : DifferentiableAt ℝ F (c t)) (hc : DifferentiableAt ℝ c t) :
    deriv (fun s : ℝ => F (c s)) t = deriv F (c t) * deriv c t := by
  have hcomp : HasDerivAt (fun s : ℝ => F (c s)) (deriv F (c t) * deriv c t) t := by
    exact hF.hasDerivAt.comp t hc.hasDerivAt
  exact hcomp.deriv

/-- Hauptsatz entlang einer Kurve: das Integral der Zeitableitung von F(c(t))
    über [a,b] ist die Differenz F(c(b)) - F(c(a)); die Grenzen dürfen
    verschieden sein und die Kurve wird nicht durch ein entartetes Intervall
    ersetzt. Die Stetigkeit der Zeitableitung auf [a,b] ist ausreichend für
    die Integrierbarkeit. -/
theorem curve_fundamental (c : ℝ → ℝ) (F : ℝ → ℝ) (a b : ℝ)
    (hF : Differentiable ℝ F) (hc : Differentiable ℝ c)
    (hcont : ContinuousOn (fun s : ℝ => deriv (fun s : ℝ => F (c s)) s) (Set.uIcc a b)) :
    ∫ t in a..b, deriv (fun s : ℝ => F (c s)) t = F (c b) - F (c a) := by
  have hcompOn : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun s : ℝ => F (c s)) x := by
    intro x hx
    have hF_at : DifferentiableAt ℝ F (c x) := hF.differentiableAt
    have hc_at : DifferentiableAt ℝ c x := hc.differentiableAt
    have hcomp_at : DifferentiableAt ℝ (fun s : ℝ => F (c s)) x := hF_at.comp x hc_at
    exact hcomp_at
  have hint : IntervalIntegrable (deriv (fun s : ℝ => F (c s))) volume a b :=
    hcont.intervalIntegrable (μ := volume)
  exact intervalIntegral.integral_deriv_eq_sub hcompOn hint

end PeriodsCurve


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
