import Lean
import Mathlib
/-
Beweis: Metrikvariation von Volumendichte und Skalarfeldwirkung
Kapitel: 5
Baut auf: keine
Aussage: Für eine invertierbare inverse Metrik g^{μν} mit negativer Determinante gilt δ√-g = -(1/2)√-g g_{μν} δg^{μν}, die Variation der Skalarfeld-Lagrange-Dichte -√-g[(1/2)g^{αβ}∂_αΦ∂_βΦ + U] in einer symmetrischen Richtung δg^{μν} ist -(1/2)√-g T_{μν} δg^{μν} mit T_{μν} = ∂_μΦ∂_νΦ - g_{μν}[(1/2)(∂Φ)^2 + U], der kosmologische Term liefert δ(-2Λ√-g) = +Λ√-g g_{μν}δg^{μν}, und für eine homogene Konfiguration mit √-g = a^3 und g^{tt} = -1 ist der d'Alembert-Operator -(Φ'' + 3HΦ'), sodass Box Φ - U'(Φ) = 0 genau die FLRW-Gleichung Φ'' + 3HΦ' + U'(Φ) = 0 ist.
-/



/-!
Metrikvariation (Abschnitt 5.2)

Die Variation wird punktweise geführt: Die Metrik an einem Punkt ist eine
4x4-Matrix, die Variation eine Richtung `δ` in der inversen Metrik, und die
erste Variation ist die gewöhnliche Ableitung nach dem Scharparameter `s` an
der Stelle `s = 0`. Die Jacobi-Formel für die Determinante wird aus der
Entwicklung `det(1 + sM) = 1 + s·tr M + O(s²)` gewonnen. Nicht formalisiert
sind die Krümmungsvariation `δ(√-g R)` (Einstein-Tensor und Randterm) und die
partielle Integration im Raumzeitintegral.
-/

namespace MetrikVariation

open Matrix Polynomial

noncomputable section

/-- Ableitung von `det(1 + sM)` an der Stelle `0` ist die Spur von `M`. -/
theorem det_one_add_hasDerivAt (M : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun s : ℝ => (1 + s • M).det) M.trace 0 := by
  set P := (1 + (X : ℝ[X]) • M.map (C : ℝ → ℝ[X])).det.divX.divX
  have hf : (fun s : ℝ => (1 + s • M).det) = fun s => 1 + M.trace * s + eval s P * s ^ 2 := by
    funext s
    exact det_one_add_smul s M
  rw [hf]
  have h1 : HasDerivAt (fun s : ℝ => M.trace * s) M.trace 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul M.trace
  have h2 := (P.hasDerivAt 0).mul ((hasDerivAt_id (0:ℝ)).pow 2)
  have h3 := (h1.const_add 1).add h2
  convert h3 using 1
  simp

/-- Jacobi-Formel: Variation der Determinante der inversen Metrik `gi` in Richtung `δ`;
`g` ist die Metrik mit `gi * g = 1`. -/
theorem det_variation (gi g δ : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1) :
    HasDerivAt (fun s : ℝ => (gi + s • δ).det) (gi.det * (g * δ).trace) 0 := by
  have hf : (fun s : ℝ => (gi + s • δ).det) = fun s => gi.det * (1 + s • (g * δ)).det := by
    funext s
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hg,
      Matrix.one_mul]
  rw [hf]
  exact (det_one_add_hasDerivAt (g * δ)).const_mul gi.det

/-- Die Volumendichte `√-g`, geschrieben durch die inverse Metrik:
`det g = 1/det(g^{-1})`, also `√-g = 1/√(-det g^{-1})`. -/
def sqrtNegDet (gi : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := 1 / Real.sqrt (-gi.det)

/-- Die Schreibweise über die inverse Metrik ist tatsächlich `√(-det g)`. -/
theorem sqrtNegDet_eq (gi g : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1) :
    sqrtNegDet gi = Real.sqrt (-g.det) := by
  have hd : gi.det * g.det = 1 := by rw [← Matrix.det_mul, hg, Matrix.det_one]
  have hgi : gi.det ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have he : -g.det = (-gi.det)⁻¹ := by
    field_simp
    linarith
  unfold sqrtNegDet
  rw [he, Real.sqrt_inv, one_div]

/-- `δ√-g = -(1/2)√-g g_{μν} δg^{μν}`; die Kontraktion `g_{μν}δg^{μν}` ist `tr(g δ)`. -/
theorem sqrt_variation (gi g δ : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hneg : gi.det < 0) :
    HasDerivAt (fun s : ℝ => sqrtNegDet (gi + s • δ))
      (-(1/2) * sqrtNegDet gi * (g * δ).trace) 0 := by
  have hd := det_variation gi g δ hg
  have hpos : 0 < -(gi + (0:ℝ) • δ).det := by simpa using hneg
  have hs := (hd.neg).sqrt (ne_of_gt (by simpa using hpos))
  have hsq : Real.sqrt (-(gi + (0:ℝ) • δ).det) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).div hs (by simpa using hsq)
  unfold sqrtNegDet
  convert h using 1
  simp only [Pi.neg_apply, zero_smul, add_zero]
  have hp : 0 < -gi.det := by linarith
  have hr := Real.sq_sqrt hp.le
  have hr0 : Real.sqrt (-gi.det) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  set r := Real.sqrt (-gi.det)
  have hd' : gi.det = -r ^ 2 := by linarith
  rw [hd']
  field_simp
  ring

/-- Der kosmologische Term: `δ(-2Λ√-g) = +Λ√-g g_{μν}δg^{μν}`. -/
theorem lambda_variation (gi g δ : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hneg : gi.det < 0) (Λ : ℝ) :
    HasDerivAt (fun s : ℝ => -2 * Λ * sqrtNegDet (gi + s • δ))
      (Λ * sqrtNegDet gi * (g * δ).trace) 0 := by
  convert (sqrt_variation gi g δ hg hneg).const_mul (-2 * Λ) using 1
  ring

/-- Der kinetische Skalar `(∂Φ)^2 = g^{αβ}∂_αΦ∂_βΦ`; `d` sind die Komponenten von `∂Φ`. -/
def kin (gi : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) : ℝ :=
  ∑ α, ∑ β, gi α β * d α * d β

/-- Die Skalarfeld-Lagrange-Dichte `-√-g[(1/2)(∂Φ)^2 + U]`. -/
def lagrangeDichte (gi : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (U : ℝ) : ℝ :=
  -sqrtNegDet gi * (kin gi d / 2 + U)

/-- Der Energie-Impuls-Tensor `T_{μν} = ∂_μΦ∂_νΦ - g_{μν}[(1/2)(∂Φ)^2 + U]`. -/
def emTensor (gi g : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (U : ℝ) (μ ν : Fin 4) : ℝ :=
  d μ * d ν - g μ ν * (kin gi d / 2 + U)

theorem kin_line (gi δ : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (s : ℝ) :
    kin (gi + s • δ) d = kin gi d + s * kin δ d := by
  unfold kin
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  ring

/-- Kontraktion des Energie-Impuls-Tensors mit einer symmetrischen Variationsrichtung. -/
theorem emTensor_contract (gi g δ : Matrix (Fin 4) (Fin 4) ℝ) (hδ : δ.IsSymm)
    (d : Fin 4 → ℝ) (U : ℝ) :
    ∑ μ, ∑ ν, emTensor gi g d U μ ν * δ μ ν
      = kin δ d - (g * δ).trace * (kin gi d / 2 + U) := by
  have htr : (g * δ).trace = ∑ μ, ∑ ν, g μ ν * δ μ ν := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
    rw [hδ.apply μ ν]
  rw [htr]
  unfold emTensor kin
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
  ring

/-- **Energie-Impuls-Tensor aus der Metrikvariation:** die erste Variation der
Lagrange-Dichte in einer symmetrischen Richtung `δg^{μν}` ist
`-(1/2)√-g T_{μν}δg^{μν}`, also `T_{μν} = -(2/√-g) δS_Φ/δg^{μν}`. -/
theorem lagrangeDichte_variation (gi g δ : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hneg : gi.det < 0) (hδ : δ.IsSymm) (d : Fin 4 → ℝ) (U : ℝ) :
    HasDerivAt (fun s : ℝ => lagrangeDichte (gi + s • δ) d U)
      (-(1/2) * sqrtNegDet gi * ∑ μ, ∑ ν, emTensor gi g d U μ ν * δ μ ν) 0 := by
  rw [emTensor_contract gi g δ hδ d U]
  have hk : HasDerivAt (fun s : ℝ => kin (gi + s • δ) d / 2 + U) (kin δ d / 2) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul (kin δ d)).const_add (kin gi d)).div_const 2
    have h2 := h.add_const U
    convert h2 using 1
    · funext s
      rw [kin_line]
      simp only [id]
      ring
    · ring
  have hsv := (sqrt_variation gi g δ hg hneg).neg.mul hk
  unfold lagrangeDichte
  convert hsv using 1
  · funext s
    simp only [Pi.neg_apply]
  · simp only [zero_smul, add_zero]
    ring

/-- Homogener d'Alembert-Operator: mit `√-g = a^3` und `g^{tt} = -1` ist
`(1/√-g) ∂_t(√-g g^{tt} ∂_tΦ) = -(Φ'' + 3HΦ')`, `H = a'/a`. -/
theorem box_homogen (a da Φ dΦ : ℝ → ℝ) (t dda ddΦ : ℝ)
    (ha : HasDerivAt a (da t) t) (hΦ : HasDerivAt dΦ ddΦ t) (ha0 : a t ≠ 0) :
    HasDerivAt (fun u => (a u) ^ 3 * (-1) * dΦ u)
      ((a t) ^ 3 * (-(ddΦ + 3 * (da t / a t) * dΦ t))) t := by
  convert ((ha.pow 3).mul_const (-1)).mul hΦ using 1
  field_simp
  ring

/-- Feldgleichung im homogenen Fall: `Box Φ - U'(Φ) = 0` mit `Box Φ = -(Φ'' + 3HΦ')`
ist äquivalent zu `Φ'' + 3HΦ' + U'(Φ) = 0`. -/
theorem kleinGordon_flrw (H dΦ ddΦ U' : ℝ) :
    (-(ddΦ + 3 * H * dΦ) - U' = 0) ↔ ddΦ + 3 * H * dΦ + U' = 0 := by
  constructor <;> intro h <;> linarith

end
end MetrikVariation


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
