import Lean
import Mathlib
/-
Beweis: Zustandsquelle der Moden, exakte ħ^2-Korrektur und renormierte Modenkraft
Kapitel: 21
Baut auf: GeometrieFeld/Quelle/DeSitterQuellenbilanz; Funktional/Modenturm/GaussFamilieSkalierung
Aussage: Für eine Gaußmode mit Varianz σ^2 > 0 und M ≠ 0 ist der Gaußmittelwert des Quantenpotentials Q = -(ħ^2/(2M))(q^2/(4σ^4) - 1/(2σ^2)) gleich ħ^2/(8Mσ^2), also δ = E[Q]/M = ħ^2/(8M^2σ^2), und mit ⟨π^2⟩ = M^2σ'^2 + ħ^2/(4σ^2) gilt ⟨ρ⟩ = E ρ_B + δ; ist σ^2 = ħ s^2, so sind δ und E ρ_B beide linear in ħ; die Summe der Modenquellen ist die Summe der Bahnanteile plus die Summe der Korrekturen; für die de-Sitter-Mode mit H = 1/10, k = 1, a = exp(Ht), M = a^3 und ħ = 1 ist δ = 1/(a^6/25 + 4a^4), bei t = 0 exakt 25/101 und bei t = 0, 1, 3 auf sechs Stellen 0,247525; 0,165558; 0,073951; die renormierte Modenkraft ħ^(2-2b)(q-c)/L^4 verschwindet am Referenzpunkt q = c und hat für ħ = 1/100, b = -1, L_1 = 1, L_2 = 2 und die Auslenkungen 1/2 und -3/10 die Werte 5·10^(-9) und -1,875·10^(-10).
-/



noncomputable section

namespace ZustandsquelleModen

open MeasureTheory ProbabilityTheory Finset Real

/-- Gaußmaß der Mode mit Varianz `σ^2`. -/
abbrev gμ (σ : ℝ) : Measure ℝ := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

theorem integrable_sq (σ : ℝ) : Integrable (fun x : ℝ => x ^ 2) (gμ σ) :=
  (memLp_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) 2).integrable_sq

theorem second_moment (σ : ℝ) : ∫ x, x ^ 2 ∂(gμ σ) = σ ^ 2 := by
  have h := variance_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [gμ, integral_id_gaussianReal] using h

/-- Quantenpotential der Gaußmode (Dichtevarianz `σ^2`, Masse `M`). -/
def Q (ħ M σ x : ℝ) : ℝ := -(ħ ^ 2 / (2 * M)) * (x ^ 2 / (4 * σ ^ 4) - 1 / (2 * σ ^ 2))

/-- **Mittel des Quantenpotentials:** `E[Q] = ħ^2/(8Mσ^2)`. -/
theorem mean_Q (ħ M σ : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    ∫ x, Q ħ M σ x ∂(gμ σ) = ħ ^ 2 / (8 * M * σ ^ 2) := by
  have hf : (fun x => Q ħ M σ x) =
      fun x => (-(ħ ^ 2 / (2 * M)) / (4 * σ ^ 4)) * x ^ 2 + ħ ^ 2 / (4 * M * σ ^ 2) := by
    funext x
    unfold Q
    field_simp
    ring
  rw [hf, integral_add ((integrable_sq σ).const_mul _) (integrable_const _),
    integral_const_mul, second_moment, integral_const]
  have : (gμ σ).real Set.univ = 1 := by
    unfold gμ
    simp
  rw [this, smul_eq_mul, one_mul]
  field_simp
  ring

/-- **Zustandsanteil:** `δ = E[Q]/M = ħ^2/(8M^2σ^2)`. -/
theorem delta_eq_meanQ (ħ M σ : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    (∫ x, Q ħ M σ x ∂(gμ σ)) / M = ħ ^ 2 / (8 * M ^ 2 * σ ^ 2) := by
  rw [mean_Q ħ M σ hσ hM]
  field_simp

/-- **Exakte ħ^2-Korrektur:** mit `⟨π^2⟩ = M^2σ'^2 + ħ^2/(4σ^2)` ist
`⟨ρ⟩ = E ρ_B + ħ^2/(8M^2σ^2)`. -/
theorem operator_density (ħ σ sd Ω2 M : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    ((M ^ 2 * sd ^ 2 + ħ ^ 2 / (4 * σ ^ 2)) / M ^ 2 + Ω2 * σ ^ 2) / 2
      = (sd ^ 2 + Ω2 * σ ^ 2) / 2 + ħ ^ 2 / (8 * M ^ 2 * σ ^ 2) := by
  field_simp
  ring

/-- Bahnmittel `E ρ_B = (b^2 + Ω^2)σ^2/2` bei der Führung `q' = bq`. -/
theorem bohm_mean (σ b Ω2 : ℝ) :
    ∫ x, ((b * x) ^ 2 + Ω2 * x ^ 2) / 2 ∂(gμ σ) = (b ^ 2 + Ω2) * σ ^ 2 / 2 := by
  have h : (fun x : ℝ => ((b * x) ^ 2 + Ω2 * x ^ 2) / 2) = fun x => ((b ^ 2 + Ω2) / 2) * x ^ 2 := by
    funext x
    ring
  rw [h, integral_const_mul, second_moment]
  ring

/-- **Ordnung in ħ:** bei `σ^2 = ħ s^2` sind Bahn- und Zustandsanteil beide linear in `ħ`. -/
theorem both_order_hbar (ħ s b Ω2 M : ℝ) (hħ : ħ ≠ 0) (hs : s ≠ 0) (hM : M ≠ 0) :
    (b ^ 2 + Ω2) * (ħ * s ^ 2) / 2 = ħ * ((b ^ 2 + Ω2) * s ^ 2 / 2) ∧
      ħ ^ 2 / (8 * M ^ 2 * (ħ * s ^ 2)) = ħ * (1 / (8 * M ^ 2 * s ^ 2)) := by
  constructor
  · ring
  · field_simp

/-- **Modensumme:** die Quelle ist die Summe der Modenquellen. -/
theorem mode_sum {ι : Type*} (s : Finset ι) (Eρ δ : ι → ℝ) :
    ∑ n ∈ s, (Eρ n + δ n) = ∑ n ∈ s, Eρ n + ∑ n ∈ s, δ n :=
  sum_add_distrib

/-- de-Sitter-Varianz `σ^2 = H^2/(2k^3) + 1/(2ka^2)`. -/
def sig2 (H k a : ℝ) : ℝ := H ^ 2 / (2 * k ^ 3) + 1 / (2 * k * a ^ 2)

/-- Korrektur `δ = 1/(8M^2σ^2)` mit `M = a^3` und `ħ = 1`. -/
def deltaDS (H k a : ℝ) : ℝ := 1 / (8 * (a ^ 3) ^ 2 * sig2 H k a)

/-- Geschlossene Form für `H = 1/10`, `k = 1`. -/
theorem delta_closed (a : ℝ) (ha : 0 < a) :
    deltaDS (1 / 10) 1 a = 1 / (a ^ 6 / 25 + 4 * a ^ 4) := by
  unfold deltaDS sig2
  field_simp
  ring

/-- Kontrolle H1 bei `t = 0`: `δ = 25/101 = 0,2475247...`. -/
theorem delta_t0 : deltaDS (1 / 10) 1 (exp ((1 / 10) * 0)) = 25 / 101 := by
  rw [delta_closed _ (exp_pos _)]
  norm_num

theorem delta_t0_round : |(25 / 101 : ℝ) - 247525 / 10 ^ 6| < 1 / (2 * 10 ^ 6) := by
  rw [abs_lt]
  constructor <;> norm_num

/-- Monotonie: Schranken für `a` liefern Schranken für `δ`. -/
theorem delta_bounds (a l u : ℝ) (hl : 0 < l) (hla : l ≤ a) (hau : a ≤ u) :
    1 / (u ^ 6 / 25 + 4 * u ^ 4) ≤ 1 / (a ^ 6 / 25 + 4 * a ^ 4) ∧
      1 / (a ^ 6 / 25 + 4 * a ^ 4) ≤ 1 / (l ^ 6 / 25 + 4 * l ^ 4) := by
  have ha : 0 < a := lt_of_lt_of_le hl hla
  have p6 : a ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ ha.le hau 6
  have p4 : a ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ ha.le hau 4
  have q6 : l ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ hl.le hla 6
  have q4 : l ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hl.le hla 4
  have pa : 0 < a ^ 6 / 25 + 4 * a ^ 4 := by positivity
  have pl : 0 < l ^ 6 / 25 + 4 * l ^ 4 := by positivity
  constructor
  · apply one_div_le_one_div_of_le pa
    linarith
  · apply one_div_le_one_div_of_le pl
    linarith

/-- Rundungskriterium aus den Schranken von `a`. -/
theorem round_of_bounds (a l u v ε : ℝ) (hl : 0 < l) (hla : l ≤ a) (hau : a ≤ u)
    (h1 : v - ε < 1 / (u ^ 6 / 25 + 4 * u ^ 4)) (h2 : 1 / (l ^ 6 / 25 + 4 * l ^ 4) < v + ε) :
    |1 / (a ^ 6 / 25 + 4 * a ^ 4) - v| < ε := by
  obtain ⟨b1, b2⟩ := delta_bounds a l u hl hla hau
  rw [abs_lt]
  constructor <;> linarith

/-- Schranke für `exp x` aus der Taylor-Abschätzung. -/
theorem exp_sandwich (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ range n, x ^ m / m.factorial - |x| ^ n * (n.succ / (n.factorial * n)) ≤ exp x ∧
      exp x ≤ ∑ m ∈ range n, x ^ m / m.factorial + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound hx hn
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Kontrolle H1 bei `t = 1`: `δ = 0,165558` auf sechs Stellen. -/
theorem delta_t1_round :
    |deltaDS (1 / 10) 1 (exp ((1 / 10) * 1)) - 165558 / 10 ^ 6| < 1 / (2 * 10 ^ 6) := by
  rw [show ((1 : ℝ) / 10) * 1 = 1 / 10 by norm_num, delta_closed _ (exp_pos _)]
  have hx : |(1 / 10 : ℝ)| ≤ 1 := by norm_num [abs_of_pos]
  obtain ⟨hl, hu⟩ := exp_sandwich _ hx 8 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hl hu
  norm_num [abs_of_pos] at hl hu
  exact round_of_bounds _ _ _ _ _ (by norm_num) hl hu (by norm_num) (by norm_num)

/-- Kontrolle H1 bei `t = 3`: `δ = 0,073951` auf sechs Stellen. -/
theorem delta_t3_round :
    |deltaDS (1 / 10) 1 (exp ((1 / 10) * 3)) - 73951 / 10 ^ 6| < 1 / (2 * 10 ^ 6) := by
  rw [show ((1 : ℝ) / 10) * 3 = 3 / 10 by norm_num, delta_closed _ (exp_pos _)]
  have hx : |(3 / 10 : ℝ)| ≤ 1 := by norm_num [abs_of_pos]
  obtain ⟨hl, hu⟩ := exp_sandwich _ hx 10 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hl hu
  norm_num [abs_of_pos] at hl hu
  exact round_of_bounds _ _ _ _ _ (by norm_num) hl hu (by norm_num) (by norm_num)

/-- Renormierte Modenkraft `F = ħ^(2-2b)(q-c)/L^4`. -/
def Fren (ħ b L c q : ℝ) : ℝ := ħ ^ (2 - 2 * b) * (q - c) / L ^ 4

/-- Kontrolle V7: die Kraft verschwindet am Referenzpunkt für jedes `b`. -/
theorem Fren_center (ħ b L c : ℝ) : Fren ħ b L c c = 0 := by
  unfold Fren
  simp

/-- Die Kraftpotenz ist modenunabhängig: der Quotient zweier Modenkräfte hängt nicht von `ħ` ab. -/
theorem Fren_ratio (ħ b L1 L2 c1 c2 q1 q2 : ℝ) (hħ : 0 < ħ) (hL2 : L2 ≠ 0) (hq : q2 ≠ c2) :
    Fren ħ b L1 c1 q1 / Fren ħ b L2 c2 q2 = ((q1 - c1) / L1 ^ 4) / ((q2 - c2) / L2 ^ 4) := by
  unfold Fren
  have hp : ħ ^ (2 - 2 * b) ≠ 0 := (rpow_pos_of_pos hħ _).ne'
  have hq' : q2 - c2 ≠ 0 := sub_ne_zero.mpr hq
  field_simp

/-- Kontrolle H3: `ħ = 1/100`, `b = -1`, Auslenkungen `1/2` und `-3/10`. -/
theorem control_H3 :
    Fren (1 / 100) (-1) 1 0 (1 / 2) = 5 / 10 ^ 9 ∧
      Fren (1 / 100) (-1) 2 0 (-3 / 10) = -1875 / 10 ^ 13 := by
  have e : ((1 : ℝ) / 100) ^ ((2 : ℝ) - 2 * (-1)) = (1 / 100) ^ (4 : ℕ) := by
    rw [← rpow_natCast]
    norm_num
  unfold Fren
  rw [e]
  constructor <;> norm_num

end ZustandsquelleModen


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
