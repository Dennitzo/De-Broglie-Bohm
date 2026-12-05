import Lean
import Mathlib
/-
Beweis: Kettenregel und Hauptsatz für Kurven im Konfigurationsraum
Kapitel: 18
Baut auf: Konsistenz/Perioden/PeriodsCurve
Aussage: Ist F auf einer offenen Menge U eines normierten Raums (etwa Q' in ℝ^(n+1)) differenzierbar mit Differential dF und verläuft eine differenzierbare Kurve c auf [a, b] in U mit integrierbarem Integranden dF_c(t)[c'(t)], so gilt die Kettenregel dF_c(t)[c'(t)] = d/dt F(c(t)) und der Hauptsatz ∫_a^b dF_c(t)[c'(t)] dt = F(c(b)) - F(c(a)); aus c(a) = c(b) folgt das Verschwinden des geschlossenen Kurvenintegrals der exakten Form dF, ohne dass a = b gesetzt wird.
-/



open MeasureTheory

/-!
Mehrdimensionale Fassung der Kurvenaussage zur Periodenbedingung

Die Kurve c nimmt Werte in einem beliebigen reellen normierten Raum E an
(z. B. E = Fin (n+1) → ℝ für den Konfigurationsraum); F : E → ℝ ist dort
differenzierbar, wo die Kurve verläuft. Die Kettenregel ist die mehrvariable
Kettenregel, die in PeriodsCurve nicht formalisiert ist.
-/

namespace PeriodenKurveMehrdim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mehrvariable Kettenregel entlang einer Kurve: d/dt F(c(t)) = dF_c(t)[c'(t)]. -/
theorem kettenregel (F : E → ℝ) (dF : E →L[ℝ] ℝ) (c : ℝ → E) (c' : E) (t : ℝ)
    (hF : HasFDerivAt F dF (c t)) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => F (c s)) (dF c') t :=
  hF.comp_hasDerivAt t hc

/-- Hauptsatz entlang einer Kurve im offenen Teilraum U (etwa Q'): das Integral
    von dF_c(t)[c'(t)] über [a, b] ist F(c(b)) - F(c(a)). -/
theorem hauptsatz (F : E → ℝ) (dF : E → E →L[ℝ] ℝ) (U : Set E)
    (hF : ∀ x ∈ U, HasFDerivAt F (dF x) x)
    (c c' : ℝ → E) (a b : ℝ)
    (hcU : ∀ t ∈ Set.uIcc a b, c t ∈ U)
    (hc : ∀ t ∈ Set.uIcc a b, HasDerivAt c (c' t) t)
    (hint : IntervalIntegrable (fun t => dF (c t) (c' t)) volume a b) :
    ∫ t in a..b, dF (c t) (c' t) = F (c b) - F (c a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (c s)) _ hint
  intro t ht
  exact (hF (c t) (hcU t ht)).comp_hasDerivAt t (hc t ht)

/-- Periodenbedingung für exakte Formen: längs einer geschlossenen Kurve
    (c(a) = c(b), die Grenzen a, b beliebig) verschwindet das Kurvenintegral von dF. -/
theorem geschlossen_null (F : E → ℝ) (dF : E → E →L[ℝ] ℝ) (U : Set E)
    (hF : ∀ x ∈ U, HasFDerivAt F (dF x) x)
    (c c' : ℝ → E) (a b : ℝ)
    (hcU : ∀ t ∈ Set.uIcc a b, c t ∈ U)
    (hc : ∀ t ∈ Set.uIcc a b, HasDerivAt c (c' t) t)
    (hint : IntervalIntegrable (fun t => dF (c t) (c' t)) volume a b)
    (hclosed : c a = c b) :
    ∫ t in a..b, dF (c t) (c' t) = 0 := by
  rw [hauptsatz F dF U hF c c' a b hcU hc hint, hclosed, sub_self]

/-- Kontraposition: hat eine Form ω längs einer geschlossenen Kurve in U eine
    nichtverschwindende Periode, so besitzt sie auf U kein Potential F mit dF = ω. -/
theorem keine_stammfunktion (ω : E → E →L[ℝ] ℝ) (U : Set E)
    (c c' : ℝ → E) (a b : ℝ)
    (hcU : ∀ t ∈ Set.uIcc a b, c t ∈ U)
    (hc : ∀ t ∈ Set.uIcc a b, HasDerivAt c (c' t) t)
    (hint : IntervalIntegrable (fun t => ω (c t) (c' t)) volume a b)
    (hclosed : c a = c b)
    (hper : ∫ t in a..b, ω (c t) (c' t) ≠ 0) :
    ¬ ∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  rintro ⟨F, hF⟩
  exact hper (geschlossen_null F ω U hF c c' a b hcU hc hint hclosed)

end PeriodenKurveMehrdim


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
