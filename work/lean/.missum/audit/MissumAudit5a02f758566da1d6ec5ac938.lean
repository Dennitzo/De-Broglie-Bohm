import Lean
import Mathlib
/-
Beweis: Algebraischer Kern des Potentialsatzes
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KorrigierteKette
Aussage: Die Transversalität der Potentialgruppe verschwindet für die Grade 0 bis 2 und nicht für 3 bis 6; eine Kombination der Grade 3 bis 6 verschwindet nur trivial.
-/



open Finset Nat

/-!
Formaler algebraischer Kern des Potentialsatzes (§19.14).

Geprüft werden die Rechenregeln, auf denen das Kriterium steht: die Mittelung
der Potenzen von sin als rationale Momentfolge M, ihre Verschiebungsrelation, die
Cosinus-Projektionsrelation sowie die Transversalität T der Potentialgruppe für
die Grade 0 bis 6.  Formal folgt, dass die Transversalität für die Grade 0, 1 und
2 verschwindet und für die Grade 3 bis 6 nicht verschwindet.  Der Satz
`potentialsatz_beschraenkt` zeigt, dass eine Linearkombination der
Transversalitäten der Grade 3 bis 6 genau dann identisch in (c, q) verschwindet,
wenn alle vier Koeffizienten null sind.  Zusammen mit den Werten für die Grade
0, 1 und 2 heißt das: Die Transversalität der Potentialgruppe ist für Polynome
vom Grad höchstens sechs genau dann identisch null, wenn das Potential den Grad
höchstens zwei hat; beliebige Grade sind hier nicht erfasst.

Formalisiert ist die Algebra der gemittelten Potentialgruppe — nicht die
Constraintkette des Modells, nicht das physikalische Modell und nicht die
Maßwahl.
-/

theorem choose_2_1 : Nat.choose 2 1 = 2 := by decide
theorem choose_3_1 : Nat.choose 3 1 = 3 := by decide
theorem choose_3_2 : Nat.choose 3 2 = 3 := by decide
theorem choose_4_1 : Nat.choose 4 1 = 4 := by decide
theorem choose_4_2 : Nat.choose 4 2 = 6 := by decide
theorem choose_4_3 : Nat.choose 4 3 = 4 := by decide
theorem choose_5_1 : Nat.choose 5 1 = 5 := by decide
theorem choose_5_2 : Nat.choose 5 2 = 10 := by decide
theorem choose_5_3 : Nat.choose 5 3 = 10 := by decide
theorem choose_5_4 : Nat.choose 5 4 = 5 := by decide
theorem choose_6_1 : Nat.choose 6 1 = 6 := by decide
theorem choose_6_2 : Nat.choose 6 2 = 15 := by decide
theorem choose_6_3 : Nat.choose 6 3 = 20 := by decide
theorem choose_6_4 : Nat.choose 6 4 = 15 := by decide
theorem choose_6_5 : Nat.choose 6 5 = 6 := by decide
theorem choose_8_4 : Nat.choose 8 4 = 70 := by decide
theorem choose_10_5 : Nat.choose 10 5 = 252 := by decide

/-- Das Theta-Moment ⟨sinⁿ θ⟩ = (1/2π) ∫₀^{2π} sinⁿ θ dθ als rationale Folge:
gerade Indize liefern die zentralen Binomialkoeffizienten geteilt durch 4^(n/2),
ungerade verschwinden. -/
def M (n : ℕ) : ℚ :=
  if n % 2 = 1 then 0 else (Nat.choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem M_0 : M 0 = 1 := by rw [M]; norm_num
theorem M_1 : M 1 = 0 := by rw [M]; norm_num
theorem M_2 : M 2 = 1 / 2 := by rw [M]; norm_num [choose_2_1]
theorem M_3 : M 3 = 0 := by rw [M]; norm_num
theorem M_4 : M 4 = 3 / 8 := by rw [M]; norm_num [choose_4_2]
theorem M_5 : M 5 = 0 := by rw [M]; norm_num
theorem M_6 : M 6 = 5 / 16 := by rw [M]; norm_num [choose_6_3]
theorem M_7 : M 7 = 0 := by rw [M]; norm_num
theorem M_8 : M 8 = 35 / 128 := by rw [M]; norm_num [choose_8_4]
theorem M_9 : M 9 = 0 := by rw [M]; norm_num
theorem M_10 : M 10 = 63 / 256 := by rw [M]; norm_num [choose_10_5]

theorem M_werte :
    M 0 = 1 ∧ M 1 = 0 ∧ M 2 = 1 / 2 ∧ M 3 = 0 ∧ M 4 = 3 / 8 ∧ M 5 = 0 ∧
      M 6 = 5 / 16 ∧ M 7 = 0 ∧ M 8 = 35 / 128 ∧ M 9 = 0 :=
  ⟨M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, M_8, M_9⟩

theorem M_ungerade {n : ℕ} (h : n % 2 = 1) : M n = 0 := if_pos h

/-- Verschiebungsrelation der geraden Momente:
⟨sin^{2m+2} θ⟩ = (2m+1)/(2m+2) · ⟨sin^{2m} θ⟩, für die verwendeten Grade. -/
theorem moment_verschiebung (m : ℕ) (hm : m ≤ 4) :
    M (2 * m + 2) = ((2 * m + 1 : ℚ) / (2 * m + 2)) * M (2 * m) := by
  interval_cases m
  · rw [M_2, M_0]; norm_num
  · rw [M_4, M_2]; norm_num
  · rw [M_6, M_4]; norm_num
  · rw [M_8, M_6]; norm_num
  · rw [M_10, M_8]; norm_num

/-- Die Cosinus-Projektion der geraden Momente.  Links steht
⟨cos 2θ · sin^{2m} θ⟩ = ⟨sin^{2m} θ⟩ - 2⟨sin^{2m+2} θ⟩; die behauptete Form ist
- m/(m+1) · ⟨sin^{2m} θ⟩.  Für m = 0 verschwindet die Projektion. -/
theorem projektion_verschiebung (m : ℕ) (hm : m ≤ 4) :
    M (2 * m) - 2 * M (2 * m + 2) = -((m : ℚ) / (m + 1)) * M (2 * m) := by
  interval_cases m
  · rw [M_0, M_2]; norm_num
  · rw [M_2, M_4]; norm_num
  · rw [M_4, M_6]; norm_num
  · rw [M_6, M_8]; norm_num
  · rw [M_8, M_10]; norm_num

/-- Transversalität der Potentialgruppe für das Mononom V = yᵏ:
T k c q = 3 ⟨s (c + q s)ᵏ⟩ - (3/2) k q ⟨(c + q s)ᵏ⁻¹⟩, eingesetzt mit den
Momenten M aus der Definition. -/
def T (k : ℕ) (c q : ℚ) : ℚ :=
  (3 * Finset.sum (range (k + 1)) fun j =>
      (Nat.choose k j : ℚ) * c ^ (k - j) * q ^ j * M (j + 1))
    - ((3 / 2) * (k : ℚ) * q * Finset.sum (range k) fun i =>
        (Nat.choose (k - 1) i : ℚ) * c ^ (k - 1 - i) * q ^ i * M i)

theorem T_wert_0 : ∀ c q : ℚ, T 0 c q = 0 := by
  intro c q
  simp only [T, Nat.cast_zero, Finset.sum_range_succ, Nat.choose_zero_right,
    Finset.sum_range_zero]
  norm_num [M_1]

theorem T_wert_1 : ∀ c q : ℚ, T 1 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, zero_add]
  norm_num [M_1, M_2, M_0, M_3, Nat.cast_one]
  ring

theorem T_wert_2 : ∀ c q : ℚ, T 2 c q = 0 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_1, M_2, M_0, M_3, M_4, M_5, choose_2_1, Nat.cast_one, Nat.cast_add]
  ring

theorem T_wert_3 : ∀ c q : ℚ, T 3 c q = -(9 / 8) * q ^ 3 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_1, M_2, M_0, M_3, M_4, M_5, M_6, M_7, choose_2_1, choose_3_1,
    choose_3_2]
  ring

theorem T_wert_4 : ∀ c q : ℚ, T 4 c q = -(9 / 2) * c * q ^ 3 := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, M_8, choose_2_1, choose_3_1,
    choose_3_2, choose_4_1, choose_4_2, choose_4_3]
  ring

theorem T_wert_5 : ∀ c q : ℚ, T 5 c q = (15 / 8) * q ^ 3 * (-6 * c ^ 2 - q ^ 2) := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, M_8, choose_2_1, choose_3_1,
    choose_3_2, choose_4_1, choose_4_2, choose_4_3, choose_5_1, choose_5_2,
    choose_5_3, choose_5_4]
  ring

theorem T_wert_6 : ∀ c q : ℚ, T 6 c q = (45 / 4) * c * q ^ 3 * (-2 * c ^ 2 - q ^ 2) := by
  intro c q
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, choose_2_1, choose_3_1,
    choose_3_2, choose_4_1, choose_4_2, choose_4_3, choose_5_1, choose_5_2,
    choose_5_3, choose_5_4, choose_6_1, choose_6_2, choose_6_3, choose_6_4,
    choose_6_5]
  ring

/-- Nichtverschwinden für die Grade 3 bis 6, jeweils an einem konkreten Punkt. -/
theorem T_3_nicht_null : ∃ c q : ℚ, T 3 c q ≠ 0 :=
  ⟨1, 1, by rw [T_wert_3]; norm_num⟩

theorem T_4_nicht_null : ∃ c q : ℚ, T 4 c q ≠ 0 :=
  ⟨1, 1, by rw [T_wert_4]; norm_num⟩

theorem T_5_nicht_null : ∃ c q : ℚ, T 5 c q ≠ 0 :=
  ⟨1, 1, by rw [T_wert_5]; norm_num⟩

theorem T_6_nicht_null : ∃ c q : ℚ, T 6 c q ≠ 0 :=
  ⟨1, 1, by rw [T_wert_6]; norm_num⟩

/-- Kriterium für die berechneten Grade: verschwindet die Linearkombination der
Transversalitäten der Grade 3 bis 6 identisch in (c, q), so sind alle vier
Koeffizienten null.  Der Beweis führt über die vier Einsetzungen (c, q) gleich
(0, 1), (0, 2), (1, 1) und (2, 1) sowie lineare Elimination. -/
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
  ring_nf at hA hB hC hD
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Verschwinden der Transversalität für ein Potential vom Grad höchstens zwei in
Koeffizientenschreibweise: V = v0 + v1 y + v2 y² liefert T = 0.  Zusammen mit
`potentialsatz_beschraenkt` ist das die formale Seite des Kriteriums: die
Transversalität der Potentialgruppe ist genau dann identisch null, wenn das
Potential den Grad höchstens zwei hat. -/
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
