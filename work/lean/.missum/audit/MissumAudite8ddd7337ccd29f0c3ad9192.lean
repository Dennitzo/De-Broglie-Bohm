import Lean
import Mathlib
/-
Beweis: Quellenbilanz einer de-Sitter-Feldmode und Friedmann-Drift
Kapitel: 5
Baut auf: GeometrieFeld/Quelle/GravitySource; Quantenfeld/Hintergrund/GravityDeSitter
Aussage: Für eine Mode mit H, k, a > 0 und σ^2 = H^2/(2k^3) + 1/(2ka^2) löst q(t) = q(t0)σ(t)/σ(t0) die Führung q' = (σ'/σ)q, die Bilanzableitung q'·(-Q_q/M) mit q' = bq, b = -H/(2ka^2σ^2) und -Q_q/M = q/(4a^6σ^4) ist -H^3q^2z^8/(1+z^2)^3 mit z = k/(aH) und für q ≠ 0 negativ; im Gaußzustand gilt E q^2 = σ^2, E ρ_B = (b^2+Ω^2)σ^2/2 und mit ⟨π^2⟩ = M^2σ'^2 + 1/(4σ^2) ist ⟨ρ⟩ = E ρ_B + 1/(8M^2σ^2); für C = H^2 - c_G ρ - Λ/3 mit κ = 3c_G liefert die Variationsgleichung 2H' + 3H^2 - Λ + κp = 0 die Drift C' = -3HC - c_G[ρ' + 3H(ρ+p)], und sie stimmt mit der Evolution H' = -3c_G(ρ+p)/2 genau auf C = 0 überein.
-/



/-!
de-Sitter-Beispiel und Friedmann-Drift (Abschnitt 5.3)

Ergänzt `GravitySource` (Bilanz in der Form `-Hq^2/(8ka^8σ^6)`,
Erhaltung der Operatormittelquelle, Drift bei gesetzter Evolutionsgleichung
`H' = -3c_G(ρ+p)/2`) um die geschlossene `z`-Form, den Lösungsansatz der
Führung, die Gaußmomente und die Driftformel mit der Variationsgleichung.
Die Impulsvarianz wird als `E[(∂S)^2] + E[(R'/R)^2]` im Gaußzustand berechnet;
die Zerlegung `|ψ'|^2 = R'^2 + R^2 S'^2` ist punktweise mitbewiesen.
-/

namespace DeSitterQuellenbilanz

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Führung `q' = (σ'/σ)q`: der Ansatz `q(t) = q0 σ(t)/σ(t0)` ist Lösung. -/
theorem guidance_solution (sigma : ℝ → ℝ) (q0 t0 t sd : ℝ) (hs : HasDerivAt sigma sd t)
    (hs0 : sigma t ≠ 0) :
    HasDerivAt (fun u => q0 * sigma u / sigma t0)
      ((sd / sigma t) * (q0 * sigma t / sigma t0)) t := by
  convert (hs.const_mul q0).div_const (sigma t0) using 1
  field_simp

/-- Die Bilanzableitung in der geschlossenen `z`-Form. -/
theorem balance_z_form (H k a sigma q : ℝ) (hH : 0 < H) (hk : 0 < k) (ha : 0 < a)
    (hs : 0 < sigma) (hr : sigma ^ 2 = H ^ 2 / (2 * k ^ 3) + 1 / (2 * k * a ^ 2)) :
    (-H / (2 * k * a ^ 2 * sigma ^ 2) * q) * (q / (4 * a ^ 6 * sigma ^ 4))
      = -(H ^ 3 * q ^ 2 * (k / (a * H)) ^ 8 / (1 + (k / (a * H)) ^ 2) ^ 3) := by
  have hz : 1 + (k / (a * H)) ^ 2 = 2 * k ^ 3 * sigma ^ 2 / H ^ 2 := by
    rw [hr]
    field_simp
    ring
  rw [hz]
  have hs4 : sigma ^ 4 = (sigma ^ 2) ^ 2 := by ring
  field_simp
  rw [show sigma ^ 6 = (sigma ^ 2) ^ 3 by ring, hs4]
  ring

/-- Die nackte klassische Quelle verletzt die Bilanz: für `q ≠ 0` ist der Rest negativ. -/
theorem balance_negative (H k a q : ℝ) (hH : 0 < H) (hk : 0 < k) (ha : 0 < a) (hq : q ≠ 0) :
    -(H ^ 3 * q ^ 2 * (k / (a * H)) ^ 8 / (1 + (k / (a * H)) ^ 2) ^ 3) < 0 := by
  have hz : 0 < k / (a * H) := by positivity
  have hq2 : 0 < q ^ 2 := by positivity
  have h : 0 < H ^ 3 * q ^ 2 * (k / (a * H)) ^ 8 / (1 + (k / (a * H)) ^ 2) ^ 3 := by
    positivity
  linarith

/-- Zweites Gaußmoment: `E q^2 = σ^2` für die Bornsche Verteilung `N(0, σ^2)`. -/
theorem gauss_second_moment (sigma : ℝ) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) = sigma ^ 2 := by
  have h := variance_id_gaussianReal (μ := 0) (v := ⟨sigma ^ 2, sq_nonneg sigma⟩)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

/-- Mittel einer Funktion `c·q^2` im Gaußzustand. -/
theorem gauss_quadratic (sigma c : ℝ) :
    ∫ x, c * x ^ 2 ∂(gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩) = c * sigma ^ 2 := by
  rw [integral_const_mul, gauss_second_moment]

/-- Bohmscher Mittelwert der Modenenergie `ρ_B = (q'^2 + Ω^2 q^2)/2` bei `q' = bq`. -/
theorem bohm_mean_energy (sigma b Ω2 : ℝ) :
    ∫ x, ((b * x) ^ 2 + Ω2 * x ^ 2) / 2 ∂(gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩)
      = (b ^ 2 + Ω2) * sigma ^ 2 / 2 := by
  have h : (fun x : ℝ => ((b * x) ^ 2 + Ω2 * x ^ 2) / 2) = fun x => ((b ^ 2 + Ω2) / 2) * x ^ 2 := by
    funext x
    ring
  rw [h, gauss_quadratic]
  ring

/-- Punktweise: `|(R' + iRS')e^{iS}|^2 = R'^2 + R^2 S'^2`. -/
theorem polar_momentum_density (R dR dS S : ℝ) :
    Complex.normSq (((dR : ℂ) + Complex.I * (R : ℂ) * (dS : ℂ)) * Complex.exp (Complex.I * S))
      = dR ^ 2 + R ^ 2 * dS ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I
    |>.symm.trans (by rw [mul_comm]) |>.symm]
  rw [Complex.normSq_apply]
  simp
  ring

/-- Impulsvarianz im Gaußzustand: `E[(M b q)^2] + E[(q/(2σ^2))^2] = M^2(bσ)^2 + 1/(4σ^2)`,
also mit `σ' = bσ` gerade `⟨π^2⟩ = M^2σ'^2 + 1/(4σ^2)`. -/
theorem gauss_momentum_square (sigma b M : ℝ) (hs : sigma ≠ 0) :
    ∫ x, (M * b * x) ^ 2 ∂(gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩)
      + ∫ x, (x / (2 * sigma ^ 2)) ^ 2 ∂(gaussianReal 0 ⟨sigma ^ 2, sq_nonneg sigma⟩)
      = M ^ 2 * (b * sigma) ^ 2 + 1 / (4 * sigma ^ 2) := by
  have h1 : (fun x : ℝ => (M * b * x) ^ 2) = fun x => (M * b) ^ 2 * x ^ 2 := by
    funext x
    ring
  have h2 : (fun x : ℝ => (x / (2 * sigma ^ 2)) ^ 2) = fun x => (1 / (2 * sigma ^ 2)) ^ 2 * x ^ 2 := by
    funext x
    ring
  rw [h1, h2, gauss_quadratic, gauss_quadratic]
  field_simp
  ring

/-- **Quantenkorrektur der Energiedichte:** `⟨ρ⟩ = (⟨π^2⟩/M^2 + Ω^2σ^2)/2` mit
`⟨π^2⟩ = M^2σ'^2 + 1/(4σ^2)` ist `E ρ_B + 1/(8M^2σ^2)`. -/
theorem operator_energy_correction (sigma sd Ω2 M : ℝ) (hs : sigma ≠ 0) (hM : M ≠ 0) :
    ((M ^ 2 * sd ^ 2 + 1 / (4 * sigma ^ 2)) / M ^ 2 + Ω2 * sigma ^ 2) / 2
      = (sd ^ 2 + Ω2 * sigma ^ 2) / 2 + 1 / (8 * M ^ 2 * sigma ^ 2) := by
  field_simp
  ring

/-- Der Friedmann-Rest `C = H^2 - c_G ρ - Λ/3`. -/
def constraint (c Λ H ρ : ℝ) : ℝ := H ^ 2 - c * ρ - Λ / 3

/-- **Drift mit der Variationsgleichung:** aus `2H' + 3H^2 - Λ + κp = 0` und `κ = 3c_G`
folgt `C' = -3HC - c_G[ρ' + 3H(ρ+p)]`. -/
theorem drift_variation (H ρ : ℝ → ℝ) (t c Λ κ p dH dρ : ℝ) (hκ : κ = 3 * c)
    (hvar : 2 * dH + 3 * (H t) ^ 2 - Λ + κ * p = 0)
    (hH : HasDerivAt H dH t) (hρ : HasDerivAt ρ dρ t) :
    HasDerivAt (fun u => constraint c Λ (H u) (ρ u))
      (-3 * H t * constraint c Λ (H t) (ρ t) - c * (dρ + 3 * H t * (ρ t + p))) t := by
  have h := ((hH.pow 2).sub (hρ.const_mul c)).sub_const (Λ / 3)
  convert h using 1
  unfold constraint
  have hdH : dH = -(3 * (H t) ^ 2 - Λ + κ * p) / 2 := by linarith
  rw [hdH, hκ]
  ring

/-- Quellenkontinuität und Variationsgleichung erhalten einen anfänglich erfüllten Zwang:
die Drift ist dann `-3HC`. -/
theorem drift_variation_continuity (H ρ : ℝ → ℝ) (t c Λ κ p dH : ℝ) (hκ : κ = 3 * c)
    (hvar : 2 * dH + 3 * (H t) ^ 2 - Λ + κ * p = 0)
    (hH : HasDerivAt H dH t) (hρ : HasDerivAt ρ (-3 * H t * (ρ t + p)) t) :
    HasDerivAt (fun u => constraint c Λ (H u) (ρ u))
      (-3 * H t * constraint c Λ (H t) (ρ t)) t := by
  convert drift_variation H ρ t c Λ κ p dH _ hκ hvar hH hρ using 1
  ring

/-- Die Evolution `H' = -3c_G(ρ+p)/2` und die Variationsgleichung unterscheiden sich
um `-(3/2)C`; sie stimmen genau auf `C = 0` überein. -/
theorem evolution_difference (c Λ κ H ρ p : ℝ) (hκ : κ = 3 * c) :
    -(3 * H ^ 2 - Λ + κ * p) / 2 - (-(3 * c / 2) * (ρ + p))
      = -(3 / 2) * constraint c Λ H ρ := by
  unfold constraint
  rw [hκ]
  ring

theorem evolution_agree_iff (c Λ κ H ρ p : ℝ) (hκ : κ = 3 * c) :
    -(3 * H ^ 2 - Λ + κ * p) / 2 = -(3 * c / 2) * (ρ + p) ↔ constraint c Λ H ρ = 0 := by
  have h := evolution_difference c Λ κ H ρ p hκ
  constructor
  · intro he
    linarith
  · intro hc
    rw [hc] at h
    linarith

end
end DeSitterQuellenbilanz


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
