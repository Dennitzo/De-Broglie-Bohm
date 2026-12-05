import Lean
import Mathlib
/-
Beweis: Störungsgleichung, Rest zweiter Ordnung und Äquivalenz zur Integralgleichung
Kapitel: 12
Baut auf: keine
Aussage: Für lineare Operatoren D (Wellenoperator), P (Multiplikation mit dem Potential) und T (Duhamel-Operator) auf einem reellen Vektorraum gilt: aus D Psi_0 = 0 und (hbar^2/2) D Psi_1 + P Psi_0 = 0 folgt (hbar^2/2) D(Psi_0 + lam Psi_1) + lam P(Psi_0 + lam Psi_1) = lam^2 P Psi_1; für hbar ungleich 0 ist die Gleichung erster Ordnung äquivalent zu D Psi_1 = -(2/hbar^2) P Psi_0; löst Psi die gestörte Gleichung D Psi = -(2 lam/hbar^2) P Psi und gilt D Psi_0 = 0 sowie D(T Psi) = -(2/hbar^2) P Psi, so löst W = Psi - Psi_0 - lam T Psi die freie Gleichung D W = 0; umgekehrt löst jeder Fixpunkt Psi = Psi_0 + lam T Psi die gestörte Gleichung.
-/



namespace StoerungsGleichung

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Einsetzrest des abgeschnittenen Ansatzes: exakt lam^2 P Psi_1. -/
theorem rest_zweiter_ordnung (D Pm : V →ₗ[ℝ] V) (ħ lam : ℝ) (Ψ₀ Ψ₁ : V)
    (h0 : D Ψ₀ = 0) (h1 : (ħ ^ 2 / 2) • D Ψ₁ + Pm Ψ₀ = 0) :
    (ħ ^ 2 / 2) • D (Ψ₀ + lam • Ψ₁) + lam • Pm (Ψ₀ + lam • Ψ₁) = lam ^ 2 • Pm Ψ₁ := by
  rw [map_add, map_add, map_smul, map_smul, h0, smul_add, smul_add, smul_zero, zero_add,
    smul_smul, smul_smul]
  have : (ħ ^ 2 / 2 * lam) • D Ψ₁ + lam • Pm Ψ₀ = lam • ((ħ ^ 2 / 2) • D Ψ₁ + Pm Ψ₀) := by
    rw [smul_add, smul_smul, mul_comm]
  rw [← add_assoc, this, h1, smul_zero, zero_add, sq]

/-- Koeffizientenvergleich erster Ordnung: D Psi_1 = -(2/hbar^2) P Psi_0 =: f. -/
theorem erste_ordnung_iff (D Pm : V →ₗ[ℝ] V) (ħ : ℝ) (hħ : ħ ≠ 0) (Ψ₀ Ψ₁ : V) :
    (ħ ^ 2 / 2) • D Ψ₁ + Pm Ψ₀ = 0 ↔ D Ψ₁ = (-2 / ħ ^ 2) • Pm Ψ₀ := by
  have hc : ħ ^ 2 / 2 ≠ 0 := by positivity
  constructor
  · intro h
    have : D Ψ₁ = (ħ ^ 2 / 2)⁻¹ • (-(Pm Ψ₀)) := by
      rw [← eq_neg_iff_add_eq_zero.mpr h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this, smul_neg, ← neg_smul]
    congr 1
    field_simp
  · intro h
    rw [h, smul_smul]
    have : ħ ^ 2 / 2 * (-2 / ħ ^ 2) = -1 := by field_simp
    rw [this, neg_one_smul, neg_add_cancel]

/-- Die explizite Größe W = Psi - Psi_0 - lam T Psi löst die freie Gleichung. -/
theorem W_frei (D Pm Tm : V →ₗ[ℝ] V) (ħ lam : ℝ) (Ψ Ψ₀ : V)
    (hΨ : D Ψ = (-2 * lam / ħ ^ 2) • Pm Ψ) (h0 : D Ψ₀ = 0)
    (hT : D (Tm Ψ) = (-2 / ħ ^ 2) • Pm Ψ) :
    D (Ψ - Ψ₀ - lam • Tm Ψ) = 0 := by
  rw [map_sub, map_sub, map_smul, hΨ, h0, hT, sub_zero, smul_smul, sub_eq_zero]
  congr 1
  ring

/-- Ein Fixpunkt der Integralgleichung löst die gestörte Differentialgleichung. -/
theorem integral_gibt_loesung (D Pm Tm : V →ₗ[ℝ] V) (ħ lam : ℝ) (hħ : ħ ≠ 0) (Ψ Ψ₀ : V)
    (hfix : Ψ = Ψ₀ + lam • Tm Ψ) (h0 : D Ψ₀ = 0)
    (hT : D (Tm Ψ) = (-2 / ħ ^ 2) • Pm Ψ) :
    (ħ ^ 2 / 2) • D Ψ + lam • Pm Ψ = 0 := by
  have hD : D Ψ = (lam * (-2 / ħ ^ 2)) • Pm Ψ := by
    conv_lhs => rw [hfix]
    rw [map_add, map_smul, h0, hT, zero_add, smul_smul]
  rw [hD, smul_smul, ← add_smul]
  have : ħ ^ 2 / 2 * (lam * (-2 / ħ ^ 2)) + lam = 0 := by field_simp; ring
  rw [this, zero_smul]

end StoerungsGleichung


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
