import Lean
import Mathlib
/-
Beweis: Reduzierte Lagrange-Funktion des homogenen Potentialmodells in den Variablen alpha und phi
Kapitel: 7
Baut auf: GeometrieFeld/FLRW/ReduzierteWirkung
Aussage: Für den flachen homogenen Ansatz h_{ij} = e^{2α}δ_{ij} mit Lapse N ≠ 0, Shift null, β = κ/6 > 0 und φ = √β Φ gilt ḣ_{ij} = 2e^{2α}α̇δ_{ij}, K_{ij} = ḣ_{ij}/(2N) = (e^{2α}α̇/N)δ_{ij}, K = 3α̇/N und K_{ij}K^{ij} - K^2 = -6α̇^2/N^2; der Gravitationsteil (Ne^{3α}/(2κ))(K_{ij}K^{ij} - K^2 - 2Λ) ist -(3e^{3α}/(κN))α̇^2 - Ne^{3α}Λ/κ = -(e^{3α}/(2βN))α̇^2 - Ne^{3α}Λ/κ, der Skalarfeldteil (N/(2√h))Π_Φ^2 - N√h U mit Π_Φ = √hΦ'/N ist (e^{3α}/(2βN))φ̇^2 - Ne^{3α}U(φ/√β), und die reduzierte Lagrange-Funktion des Kapitels 5 bei k = 0, a = e^α ist genau L_cl = (e^{3α}/(2βN))(-α̇^2 + φ̇^2) - Ne^{3α}𝒰(φ) mit 𝒰(φ) = U(φ/√β) + Λ/κ.
-/



/-!
Reduzierte Lagrange-Funktion mit Potential und kosmologischer Konstante (Abschnitt 7.1)

Die Raummetrik ist `h = e^{2α} · 1` als 3×3-Matrix, ihre Inverse `e^{-2α} · 1`.
Die Kontraktionen werden als Spuren von Matrixprodukten gerechnet.
Der Gravitationsanteil enthält den räumlichen Ricci-Skalar nicht, weil er im
flachen Fall verschwindet; das wird hier vorausgesetzt.
-/

namespace PotentialLagrange

open Matrix

noncomputable section

/-- Kombinierte Potentialfunktion `𝒰(φ) = U(φ/√β) + Λ/κ`. -/
def calU (U : ℝ → ℝ) (β Λ κ φ : ℝ) : ℝ := U (φ / Real.sqrt β) + Λ / κ

lemma exp_three (α : ℝ) : Real.exp α ^ 3 = Real.exp (3 * α) := by
  rw [← Real.exp_nat_mul]
  norm_num

lemma exp_two (α : ℝ) : Real.exp α ^ 2 = Real.exp (2 * α) := by
  rw [← Real.exp_nat_mul]
  norm_num

/-- Zeitableitung der homogenen Metrikkomponente: `∂_t e^{2α} = 2e^{2α}α̇`. -/
theorem metric_hasDerivAt (α : ℝ → ℝ) (t dα : ℝ) (h : HasDerivAt α dα t) :
    HasDerivAt (fun s => Real.exp (α s) ^ 2) (2 * Real.exp (α t) ^ 2 * dα) t := by
  convert (h.exp).pow 2 using 1
  push_cast
  ring

/-- Extrinsische Krümmung `K = ḣ/(2N)` mit `ḣ = 2e^{2α}α̇ · 1`. -/
def extK (N α dα : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (2 * N)) • ((2 * Real.exp α ^ 2 * dα) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Inverse Raummetrik `h^{ij} = e^{-2α}δ^{ij}`. -/
def hInv (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.exp α ^ 2)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- `K_{ij} = +(e^{2α}α̇/N) δ_{ij}`. -/
theorem extK_eq (N α dα : ℝ) (hN : N ≠ 0) :
    extK N α dα = (Real.exp α ^ 2 * dα / N) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold extK
  rw [smul_smul]
  congr 1
  field_simp

/-- Die inverse Metrik ist invers zur Metrik `e^{2α} · 1`. -/
theorem hInv_mul (α : ℝ) :
    hInv α * ((Real.exp α ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
  unfold hInv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Spur `K = h^{ij}K_{ij} = 3α̇/N`. -/
theorem trace_K (N α dα : ℝ) (hN : N ≠ 0) :
    Matrix.trace (hInv α * extK N α dα) = 3 * dα / N := by
  rw [extK_eq N α dα hN]
  unfold hInv
  rw [smul_mul_smul_comm, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one]
  have : Real.exp α ≠ 0 := Real.exp_ne_zero α
  simp only [Fintype.card_fin, smul_eq_mul]
  field_simp
  norm_num

/-- `K_{ij}K^{ij} - K^2 = -6α̇^2/N^2` mit `K^{ij} = h^{ik}h^{jl}K_{kl}`. -/
theorem kinetic_combination (N α dα : ℝ) (hN : N ≠ 0) :
    Matrix.trace (hInv α * extK N α dα * (hInv α * extK N α dα))
      - Matrix.trace (hInv α * extK N α dα) ^ 2 = -6 * dα ^ 2 / N ^ 2 := by
  rw [trace_K N α dα hN, extK_eq N α dα hN]
  unfold hInv
  rw [smul_mul_smul_comm, Matrix.one_mul, smul_mul_smul_comm, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_one]
  have : Real.exp α ≠ 0 := Real.exp_ne_zero α
  simp only [Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- Gravitationsteil: `(Ne^{3α}/(2κ))(K_{ij}K^{ij} - K^2) - (Ne^{3α}/(2κ))(2Λ)` ist
`-(3e^{3α}/(κN))α̇^2 - Ne^{3α}Λ/κ`; der Vorfaktor ist `3/κ`. -/
theorem grav_lagrangian (κ Λ N α dα : ℝ) (hN : N ≠ 0) :
    N * Real.exp (3 * α) / (2 * κ) * (-6 * dα ^ 2 / N ^ 2)
        - N * Real.exp (3 * α) / (2 * κ) * (2 * Λ)
      = -(3 * Real.exp (3 * α) / (κ * N)) * dα ^ 2 - N * Real.exp (3 * α) * Λ / κ := by
  rcases eq_or_ne κ 0 with hκ | hκ
  · subst hκ
    simp
  · field_simp
    ring

/-- Mit `κ = 6β` ist `3/κ = 1/(2β)`, der Gravitationsteil also
`-(e^{3α}/(2βN))α̇^2 - Ne^{3α}Λ/κ`. -/
theorem grav_lagrangian_beta (β Λ N α dα : ℝ) (hN : N ≠ 0) (hβ : β ≠ 0) :
    -(3 * Real.exp (3 * α) / (6 * β * N)) * dα ^ 2 - N * Real.exp (3 * α) * Λ / (6 * β)
      = -(Real.exp (3 * α) / (2 * β * N)) * dα ^ 2
          - N * Real.exp (3 * α) * (Λ / (6 * β)) := by
  field_simp
  ring

/-- Skalarfeldteil in Impulsform: mit `Π_Φ = √h Φ'/N` ist
`(N/(2√h))Π_Φ^2 - N√h U = (√h/(2N))Φ'^2 - N√h U`. -/
theorem scalar_momentum_form (N sh dΦ U : ℝ) (hN : N ≠ 0) (hsh : sh ≠ 0) :
    N / (2 * sh) * (sh * dΦ / N) ^ 2 - sh * N * U = sh / (2 * N) * dΦ ^ 2 - N * sh * U := by
  field_simp
  ring

/-- Skalarfeldteil in `φ = √β Φ`: mit `√h = e^{3α}` und `Φ' = φ̇/√β` ist
`(√h/(2N))Φ'^2 - N√h U(Φ) = (e^{3α}/(2Nβ))φ̇^2 - Ne^{3α}U(φ/√β)`. -/
theorem scalar_lagrangian (U : ℝ → ℝ) (β N α φ dφ : ℝ) (hβ : 0 < β) (hN : N ≠ 0) :
    Real.exp (3 * α) / (2 * N) * (dφ / Real.sqrt β) ^ 2
        - N * Real.exp (3 * α) * U (φ / Real.sqrt β)
      = Real.exp (3 * α) / (2 * N * β) * dφ ^ 2 - N * Real.exp (3 * α) * U (φ / Real.sqrt β) := by
  have hs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hs0 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  field_simp
  rw [hs]

/-- Die reduzierte Lagrange-Funktion des Kapitels 5 (Referenzvolumen eins). -/
def lag5 (κ Λ k N a da dΦ U : ℝ) : ℝ :=
  1 / (2 * κ) * (6 * N * k * a - 2 * N * a ^ 3 * Λ - 6 * a * da ^ 2 / N)
    + a ^ 3 / 2 * (dΦ ^ 2 / N - 2 * N * U)

/-- Die reduzierte Lagrange-Funktion des Potentialmodells. -/
def lagCl (β N α dα dφ Uc : ℝ) : ℝ :=
  Real.exp (3 * α) / (2 * β * N) * (-dα ^ 2 + dφ ^ 2) - N * Real.exp (3 * α) * Uc

/-- **Reduzierte Lagrange-Funktion.** Bei `k = 0`, `a = e^α`, `ȧ = e^α α̇`,
`Φ' = φ̇/√β`, `κ = 6β` und `U = U(φ/√β)` ist die Lagrange-Funktion des Kapitels 5
genau `L_cl` mit dem kombinierten Potential `𝒰 = U(φ/√β) + Λ/κ`. -/
theorem reduced_lagrangian (U : ℝ → ℝ) (β Λ N α dα φ dφ : ℝ) (hβ : 0 < β) (hN : N ≠ 0) :
    lag5 (6 * β) Λ 0 N (Real.exp α) (Real.exp α * dα) (dφ / Real.sqrt β) (U (φ / Real.sqrt β))
      = lagCl β N α dα dφ (calU U β Λ (6 * β) φ) := by
  have hs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hs0 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have h3 := exp_three α
  unfold lag5 lagCl calU
  rw [← h3]
  field_simp
  rw [hs]
  ring

/-- Alle drei Terme tragen dasselbe Volumengewicht: `L_cl = e^{3α} · L_cl(α = 0)`. -/
theorem common_weight (β N α dα dφ Uc : ℝ) :
    lagCl β N α dα dφ Uc = Real.exp (3 * α) * lagCl β N 0 dα dφ Uc := by
  unfold lagCl
  simp only [mul_zero, Real.exp_zero]
  ring

end

end PotentialLagrange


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
