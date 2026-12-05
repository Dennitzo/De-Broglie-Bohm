import Lean
import Mathlib


open Finset BigOperators Nat

/-!
Phase 5 — formaler algebraischer Kern des Potentialsatzes (§19.14).

Geprüft werden die Rechenregeln, auf denen das Kriterium steht: die Mittelung
der Potenzen von sin als rationale Momentfolge M, ihre Verschiebungsrelation,
die daraus folgende Cosinus-Projektionsrelation sowie die Transversalität T der
Potentialgruppe für die Grade 0 bis 6.  Aus den berechneten Werten folgt formal,
dass die Transversalität für die Grade 0, 1 und 2 verschwindet und für die Grade
3 bis 6 nicht verschwindet; der abschließende Satz zeigt, dass eine Linearkombination
der Grade 3 bis 6 nur dann identisch verschwindet, wenn alle vier Koeffizienten
null sind.

Formalisiert ist die Algebra der gemittelten Potentialgruppe, nicht die
Constraintkette des Modells und nicht das physikalische Modell.
-/

/-- Das Theta-Moment ⟨sinⁿ θ⟩ = (1/2π) ∫₀^{2π} sinⁿ θ dθ als rationale Folge:
gerade Indize liefern die zentralen Binomialkoeffizienten, ungerade null. -/
def M (n : ℕ) : ℚ :=
  if n % 2 = 1 then 0 else (choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem M_werte :
    M 0 = 1 ∧ M 1 = 0 ∧ M 2 = 1 / 2 ∧ M 3 = 0 ∧ M 4 = 3 / 8 ∧ M 5 = 0 ∧
      M 6 = 5 / 16 ∧ M 7 = 0 ∧ M 8 = 35 / 128 ∧ M 9 = 0 := by
  decide

theorem M_ungerade {n : ℕ} (h : n % 2 = 1) : M n = 0 := if_pos h

/-- Verschiebungsrelation der geraden Momente, wie sie in die Projektion eingeht:
⟨sin^{2m+2}⟩ = (2m+1)/(2m+2) · ⟨sin^{2m}⟩, nachgeprüft für die verwendeten Grade. -/
theorem moment_verschiebung (m : ℕ) (hm : m ≤ 4) :
    M (2 * m + 2) = ((2 * m + 1 : ℚ) / (2 * m + 2)) * M (2 * m) := by
  interval_cases m <;> decide

/-- Die Cosinus-Projektion der geraden Momente: ⟨cos 2θ · sin^{2m}⟩ =
- m/(m+1) · ⟨sin^{2m}⟩; für m = 0 verschwindet sie. -/
theorem projektion_verschiebung (m : ℕ) (hm : m ≤ 4) :
    M (2 * m) - 2 * M (2 * m + 2) = -((m : ℚ) / (m + 1)) * M (2 * m) := by
  interval_cases m <;> decide

/-- Transversalität der Potentialgruppe für das Mononom V = yᵏ:
T k c q = 3 ⟨s (c + q s)ᵏ⟩ - (3/2) k q ⟨(c + q s)ᵏ⁻¹⟩, mit den Momenten M. -/
def T (k : ℕ) (c q : ℚ) : ℚ :=
  3 * ∑ j in range (k + 1), ((choose k j : ℚ) * c ^ (k - j) * q ^ j * M (j + 1))
    - (3 / 2) * (k : ℚ) * q * ∑ i in range k,
      ((choose (k - 1) i : ℚ) * c ^ (k - 1 - i) * q ^ i * M i)

theorem T_wert_0 : ∀ c q : ℚ, T 0 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, add_zero,
    Nat.choose_zero_right, M]
  norm_num
  ring

theorem T_wert_1 : ∀ c q : ℚ, T 1 c q = 0 := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, M]
  norm_num
  ring

theorem T_wert_2 : ∀ c q : ℚ, T 2 c q = 0 := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

theorem T_wert_3 : ∀ c q : ℚ, T 3 c q = -(9 / 8) * q ^ 3 := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

theorem T_wert_4 : ∀ c q : ℚ, T 4 c q = -(9 / 2) * c * q ^ 3 := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

theorem T_wert_5 : ∀ c q : ℚ, T 5 c q = (15 / 8) * q ^ 3 * (-6 * c ^ 2 - q ^ 2) := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

theorem T_wert_6 : ∀ c q : ℚ, T 6 c q = (45 / 4) * c * q ^ 3 * (-2 * c ^ 2 - q ^ 2) := by
  intro c q
  simp only [T, sum_range_succ, sum_range_zero, add_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, M]
  norm_num
  ring

/-- Nichtverschwinden für die Grade 3 bis 6, jeweils an einem konkreten Punkt. -/
theorem T_3_nicht_null : ∃ c q : ℚ, T 3 c q ≠ 0 := ⟨1, 1, by
  rw [T_wert_3]; norm_num⟩

theorem T_4_nicht_null : ∃ c q : ℚ, T 4 c q ≠ 0 := ⟨1, 1, by
  rw [T_wert_4]; norm_num⟩

theorem T_5_nicht_null : ∃ c q : ℚ, T 5 c q ≠ 0 := ⟨1, 1, by
  rw [T_wert_5]; norm_num⟩

theorem T_6_nicht_null : ∃ c q : ℚ, T 6 c q ≠ 0 := ⟨1, 1, by
  rw [T_wert_6]; norm_num⟩

/-- Kriterium für die berechneten Grade: verschwindet die Linearkombination der
Transversalitäten der Grade 3 bis 6 identisch in (c, q), so sind alle vier
Koeffizienten null.  Zusammen mit T_wert_0 bis T_wert_2 heißt das: die
Transversalität der Potentialgruppe ist genau dann identisch null, wenn das
Potential den Grad höchstens zwei hat.  Der Beweis führt über vier Einsetzungen
und lineare Elimination. -/
theorem potenzialsatz_beschraenkt (w3 w4 w5 w6 : ℚ)
    (h : ∀ c q : ℚ,
        w3 * (-(9 / 8) * q ^ 3) + w4 * (-(9 / 2) * c * q ^ 3)
          + w5 * ((15 / 8) * q ^ 3 * (-6 * c ^ 2 - q ^ 2))
          + w6 * ((45 / 4) * c * q ^ 3 * (-2 * c ^ 2 - q ^ 2)) = 0) :
    w3 = 0 ∧ w4 = 0 ∧ w5 = 0 ∧ w6 = 0 := by
  have hA := h 0 1
  have hB := h 0 2
  have hC := h 1 1
  have hD := h 2 1
  norm_num at hA hB hC hD
  have hw5 : w5 = 0 := by linarith
  have hw3 : w3 = 0 := by linarith
  refine ⟨hw3, ?_, hw5, ?_⟩
  · have hE := h 1 1
    have hF := h 2 1
    rw [hw3, hw5] at hE hF
    norm_num at hE hF
    linarith
  · have hE := h 1 1
    have hF := h 2 1
    rw [hw3, hw5] at hE hF
    norm_num at hE hF
    linarith

/-- Verschwinden der Transversalität für ein quadratisches Potential in
Koeffizientenschreibweise: V = v0 + v1 y + v2 y² liefert T = 0. -/
theorem transversalitaet_quadratisch (v0 v1 v2 c q : ℚ) :
    v0 * T 0 c q + v1 * T 1 c q + v2 * T 2 c q = 0 := by
  rw [T_wert_0, T_wert_1, T_wert_2]
  ring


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
