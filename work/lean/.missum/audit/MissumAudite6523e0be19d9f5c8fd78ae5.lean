import Lean
import Mathlib
/-
Beweis: Referenzmetrik, Krümmungskontraktionen und reduzierte FLRW-Wirkung
Kapitel: 5
Baut auf: GeometrieFeld/ADM/ADMKovariantLegendre; GeometrieFeld/ADM/ADMMetrikDeterminante
Aussage: Für eine symmetrische invertierbare Referenzmetrik γ in drei Dimensionen mit Riemann-Tensor R_{ijkl} = k(γ_{ik}γ_{jl} - γ_{il}γ_{jk}) gilt R_{jl} = 2kγ_{jl} und R = 6k; ist der Ricci-Tensor unter konstanter Skalierung h = a^2γ invariant, so ist der Ricci-Skalar von h gleich 6k/a^2, und es gilt det h = a^6 det γ sowie √h = a^3√γ für a > 0; mit ḣ = 2aȧγ und K = ḣ/(2N) ist K_{ij} = (ȧ/(Na))h_{ij}, und mit √h = a^3 (Referenzvolumen eins) ergibt die ADM-Dichte (N√h/(2κ))(R - 2Λ + K_{ij}K^{ij} - K^2) + N√h((1/2)(Φ'/N)^2 - U) genau die reduzierte Lagrange-Funktion (1/(2κ))(6Nka - 2Na^3Λ - 6aȧ^2/N) + (a^3/2)(Φ'^2/N - 2NU).
-/



/-!
Reduktion (Abschnitt 5.11)

Die Invarianz der Christoffel-Symbole und damit des Ricci-Tensors unter
konstanter Skalierung der Metrik ist Differentialgeometrie und geht als
Hypothese ein; die Kontraktionen, Determinanten und die Einsetzung in die
ADM-Dichte sind bewiesen. Für die kinetische Form `K_{ij}K^{ij} - K^2 = -6H^2`
bei `K = Hh` siehe `ADMKovariantLegendre.kinForm_homogeneous`; hier wird der
Wert in die Dichte eingesetzt.
-/

namespace ReduzierteWirkung

open Matrix

noncomputable section

/-- Riemann-Tensor konstanter Krümmung. -/
def riemann (k : ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) (i j l m : Fin 3) : ℝ :=
  k * (γ i l * γ j m - γ i m * γ j l)

/-- Ricci-Kontraktion `R_{jm} = γ^{il}R_{ijlm}`. -/
def ricci (k : ℝ) (γ γi : Matrix (Fin 3) (Fin 3) ℝ) (j m : Fin 3) : ℝ :=
  ∑ i, ∑ l, γi i l * riemann k γ i j l m

/-- **`R_{jm} = 2kγ_{jm}`.** -/
theorem ricci_eq (k : ℝ) (γ γi : Matrix (Fin 3) (Fin 3) ℝ) (hγ : γ.IsSymm) (hγi : γi.IsSymm)
    (h1 : γi * γ = 1) (j m : Fin 3) : ricci k γ γi j m = 2 * k * γ j m := by
  have htr : ∑ i, ∑ l, γi i l * γ i l = 3 := by
    have h := congrArg Matrix.trace h1
    rw [Matrix.trace_one, Fintype.card_fin] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at h
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hγ.apply i l]
  have hmix : ∑ i, ∑ l, γi i l * (γ i m * γ j l) = γ j m := by
    have hrow : ∀ l, ∑ i, γi i l * γ i m = if l = m then 1 else 0 := by
      intro l
      have h := congrFun (congrFun h1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hγi.apply i l]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, γi i l * (γ i m * γ j l) = γ j l * ∑ i, γi i l * γ i m := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    simp only [this, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  unfold ricci riemann
  have hsplit : ∑ i, ∑ l, γi i l * (k * (γ i l * γ j m - γ i m * γ j l))
      = k * γ j m * (∑ i, ∑ l, γi i l * γ i l) - k * ∑ i, ∑ l, γi i l * (γ i m * γ j l) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hsplit, htr, hmix]
  ring

/-- Kontraktion von `2kγ` mit einer zu `γ` inversen Metrik der Skala `c`:
`Σ (c γ^{jm})(2kγ_{jm}) = 6kc`. Für `c = 1` ist das `R = 6k`, für `c = a^{-2}` der
Ricci-Skalar `6k/a^2` von `h = a^2γ`. -/
theorem scalar_contraction (k c : ℝ) (γ γi : Matrix (Fin 3) (Fin 3) ℝ) (hγ : γ.IsSymm)
    (h1 : γi * γ = 1) :
    ∑ j, ∑ m, (c * γi j m) * (2 * k * γ j m) = 6 * k * c := by
  have htr : ∑ j, ∑ m, γi j m * γ j m = 3 := by
    have h := congrArg Matrix.trace h1
    rw [Matrix.trace_one, Fintype.card_fin] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at h
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hγ.apply i l]
  have e : ∑ j, ∑ m, (c * γi j m) * (2 * k * γ j m)
      = (2 * k * c) * ∑ j, ∑ m, γi j m * γ j m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  rw [e, htr]
  ring

/-- **Ricci-Skalar der skalierten Metrik:** ist `R_{jm}[h] = R_{jm}[γ] = 2kγ_{jm}` und
`h^{-1} = a^{-2}γ^{-1}`, so ist `R[h] = 6k/a^2`. -/
theorem scaled_scalar (k a : ℝ) (γ γi : Matrix (Fin 3) (Fin 3) ℝ) (hγ : γ.IsSymm)
    (hγi : γi.IsSymm) (h1 : γi * γ = 1) (Ric : Fin 3 → Fin 3 → ℝ)
    (hRic : ∀ j m, Ric j m = ricci k γ γi j m) :
    ∑ j, ∑ m, ((a ^ 2)⁻¹ * γi j m) * Ric j m = 6 * k / a ^ 2 := by
  simp only [hRic, ricci_eq k γ γi hγ hγi h1]
  rw [scalar_contraction k (a ^ 2)⁻¹ γ γi hγ h1]
  ring

/-- Die skalierte Inverse ist tatsächlich invers zu `a^2γ`. -/
theorem scaled_inverse (a : ℝ) (ha : a ≠ 0) (γ γi : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : γi * γ = 1) : ((a ^ 2)⁻¹ • γi) * (a ^ 2 • γ) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha),
    one_smul]

/-- **Volumendichte:** `det(a^2γ) = a^6 det γ` und `√h = a^3√γ` für `a > 0`. -/
theorem det_scaled (a : ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (a ^ 2 • γ).det = a ^ 6 * γ.det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  ring

theorem sqrt_det_scaled (a : ℝ) (ha : 0 < a) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt (a ^ 2 • γ).det = a ^ 3 * Real.sqrt γ.det := by
  rw [det_scaled, show a ^ 6 = (a ^ 3) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-- **Extrinsische Krümmung im homogenen Ansatz:** `ḣ = 2aȧγ`, `K = ḣ/(2N)` ergibt
`K_{ij} = (ȧ/(Na)) h_{ij}` mit `h = a^2γ`. -/
theorem extrinsic_homogeneous (a da N : ℝ) (ha : a ≠ 0) (hN : N ≠ 0)
    (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / (2 * N)) • ((2 * a * da) • γ) = (da / (N * a)) • (a ^ 2 • γ) := by
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- `√h N (K_{ij}K^{ij} - K^2) = -6aȧ^2√γ/N` mit `√h = a^3√γ` und
`K_{ij}K^{ij} - K^2 = -6(ȧ/(Na))^2`. -/
theorem kinetic_density (a da N sγ : ℝ) (ha : a ≠ 0) (hN : N ≠ 0) :
    a ^ 3 * sγ * N * (-6 * (da / (N * a)) ^ 2) = -6 * a * da ^ 2 / N * sγ := by
  field_simp
  ring

/-- Die reduzierte Lagrange-Funktion pro Einheitsreferenzvolumen. -/
def reducedLagrangian (κ Λ k N a da dΦ U : ℝ) : ℝ :=
  1 / (2 * κ) * (6 * N * k * a - 2 * N * a ^ 3 * Λ - 6 * a * da ^ 2 / N)
    + a ^ 3 / 2 * (dΦ ^ 2 / N - 2 * N * U)

/-- **Reduzierte Wirkung:** Einsetzen von `√h = a^3`, `R = 6k/a^2` und
`K_{ij}K^{ij} - K^2 = -6(ȧ/(Na))^2` in die ADM-Dichte ergibt die reduzierte Lagrange-Funktion;
der kinetische Term trägt den Faktor `a`, nicht `a^3`. -/
theorem reduced_lagrangian (κ Λ k N a da dΦ U : ℝ) (ha : a ≠ 0) (hN : N ≠ 0) :
    N * a ^ 3 / (2 * κ) * (6 * k / a ^ 2 - 2 * Λ + (-6 * (da / (N * a)) ^ 2))
      + N * a ^ 3 * ((1 / 2) * (dΦ / N) ^ 2 - U)
      = reducedLagrangian κ Λ k N a da dΦ U := by
  unfold reducedLagrangian
  field_simp
  ring

end
end ReduzierteWirkung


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
