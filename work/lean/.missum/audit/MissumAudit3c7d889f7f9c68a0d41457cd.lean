import Lean
import Mathlib
/-
Beweis: Universalität des Kausalitätslemmas, Dirac-Intervall und Konventionswechsel
Kapitel: 21
Baut auf: Relativistisch/Kausalitaet/KausalitaetsLemma; Relativistisch/Dirac/DiracKausalitaet
Aussage: Für eine beliebige Indexmenge von Konfigurationen (gleich welcher Feldart) mit strikt positiver Dichte ρ und zukunftskausalem Strom J in der Signatur (-,+,+,+) ist die Führung J/ρ überall zukunftskausal; ist die Dirac-Geschwindigkeit w = ψ†αψ/ψ†ψ betragsmäßig durch 1 beschränkt, so liegt die Führung dr/dT = -v + w im Intervall [-1-v, 1-v]; in der Signatur (+,-,-,-) wechselt nur das Vorzeichen der Norm, so dass v = (0,6; 0,15; 0,15; 0,3) dort die Norm +0,225 hat und zeitartig bleibt; die Produkt-Gaußdichte endlich vieler Moden ist strikt positiv.
-/



noncomputable section

namespace KausalitaetUniversalitaet

open Finset

/-- Minkowski-Norm in der Signatur `(-,+,+,+)`. -/
def mnorm (J : Fin 4 → ℝ) : ℝ := -J 0 ^ 2 + J 1 ^ 2 + J 2 ^ 2 + J 3 ^ 2

/-- Minkowski-Norm in der Signatur `(+,-,-,-)`. -/
def mnormEast (J : Fin 4 → ℝ) : ℝ := J 0 ^ 2 - J 1 ^ 2 - J 2 ^ 2 - J 3 ^ 2

/-- Zukunftskausal: `J^μ J_μ ≤ 0` und `J^0 > 0`. -/
def futureCausal (J : Fin 4 → ℝ) : Prop := mnorm J ≤ 0 ∧ 0 < J 0

/-- **Universalität:** Auf einer beliebigen Konfigurationsmenge `C` ist die Führung
`J/ρ` überall zukunftskausal, sobald `ρ > 0` und `J` zukunftskausal ist; die Feldart
(der Typ `C`) geht nicht ein. -/
theorem universal_guidance {C : Type*} (ρ : C → ℝ) (J : C → Fin 4 → ℝ)
    (hρ : ∀ c, 0 < ρ c) (hJ : ∀ c, futureCausal (J c)) (c : C) :
    futureCausal (fun μ => J c μ / ρ c) := by
  obtain ⟨h1, h2⟩ := hJ c
  have hp := hρ c
  constructor
  · have e : mnorm (fun μ => J c μ / ρ c) = mnorm (J c) / ρ c ^ 2 := by
      unfold mnorm
      field_simp
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
  · exact div_pos h2 hp

/-- **Dirac-Intervall (B.3):** aus `|w| ≤ 1` folgt `-1-v ≤ -v + w ≤ 1-v`. -/
theorem dirac_interval (v w : ℝ) (hw : |w| ≤ 1) : -1 - v ≤ -v + w ∧ -v + w ≤ 1 - v := by
  obtain ⟨h1, h2⟩ := abs_le.mp hw
  constructor <;> linarith

/-- Das Intervall ist genau das kausale: Randwerte werden für `w = ±1` erreicht. -/
theorem dirac_interval_sharp (v : ℝ) : -v + (-1) = -1 - v ∧ -v + 1 = 1 - v := by
  constructor <;> ring

/-- Konventionswechsel: die Norm wechselt nur das Vorzeichen. -/
theorem convention_flip (J : Fin 4 → ℝ) : mnormEast J = -mnorm J := by
  unfold mnormEast mnorm
  ring

/-- Zahlenkontrolle: `v = (0,6; 0,15; 0,15; 0,3)` hat in `(+,-,-,-)` die Norm `+0,225`. -/
theorem control_east (v : Fin 4 → ℝ) (h0 : v 0 = 3 / 5) (h1 : v 1 = 3 / 20) (h2 : v 2 = 3 / 20)
    (h3 : v 3 = 3 / 10) : mnormEast v = 9 / 40 ∧ mnorm v = -9 / 40 := by
  unfold mnormEast mnorm
  rw [h0, h1, h2, h3]
  constructor <;> norm_num

/-- Gaußfaktor einer Mode. -/
def gaussDens (σ c x : ℝ) : ℝ := Real.exp (-(x - c) ^ 2 / σ ^ 2) / Real.sqrt (Real.pi * σ ^ 2)

/-- **Strikte Positivität** der Produkt-Gaußdichte endlich vieler Moden (keine Knoten). -/
theorem product_gauss_pos {ι : Type*} (s : Finset ι) (σ c φ : ι → ℝ) (hσ : ∀ n, σ n ≠ 0) :
    0 < ∏ n ∈ s, gaussDens (σ n) (c n) (φ n) := by
  apply prod_pos
  intro n _
  unfold gaussDens
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.mpr
  have := hσ n
  positivity

end KausalitaetUniversalitaet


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
