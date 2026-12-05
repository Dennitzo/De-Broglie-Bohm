import Lean
import Mathlib
/-
Beweis: Off-shell-Quellenidentität und Bianchi-Bedingung des Skalarfelds
Kapitel: 5
Baut auf: GeometrieFeld/Quelle/MetrikVariation
Aussage: Ist an einem Punkt g_{μν} die Metrik mit symmetrischer Inverse g^{μν}, sind ∇_λ∇_μΦ symmetrisch (Skalarfeld) und wird ∇_λ T_{μν} mit Produktregel und metrischer Verträglichkeit gebildet, so gilt ∇^μ T_{μν} = (Box Φ - U'(Φ))∇_νΦ für beliebiges Potential; mit Einstein-Gleichung und Bianchi-Identität verschwindet daher die Divergenz, wo ∇Φ ≠ 0 ist, erzwingt das die Feldgleichung, und die Umkehrung gilt nicht allgemein (konstantes Φ mit U' ≠ 0).
-/



/-!
Quellenidentität (Abschnitt 5.3)

Die Rechnung wird punktweise geführt: `d λ = ∇_λΦ`, `D λ μ = ∇_λ∇_μΦ`,
`U1 = U'(Φ)`. Wegen `∇g = 0` gilt für die kovariante Ableitung des
Energie-Impuls-Tensors die Produktregel
`∇_λT_{μν} = D_{λμ}d_ν + d_μD_{λν} - g_{μν}[(1/2)∇_λ(g^{αβ}d_αd_β) + U1 d_λ]`.
Dass zweite kovariante Ableitungen eines Skalars vertauschen
(torsionsfreier Zusammenhang), geht als Symmetrie von `D` ein.
-/

namespace QuellenIdentitaet

open Matrix

noncomputable section

/-- `∇_λ(g^{αβ}∇_αΦ∇_βΦ)` nach Produktregel bei `∇g^{-1} = 0`. -/
def dKin (gi D : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (l : Fin 4) : ℝ :=
  ∑ α, ∑ β, gi α β * (D l α * d β + d α * D l β)

/-- `∇_λT_{μν}` nach Produktregel und metrischer Verträglichkeit. -/
def dT (gi g D : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (U1 : ℝ) (l μ ν : Fin 4) : ℝ :=
  D l μ * d ν + d μ * D l ν - g μ ν * (dKin gi D d l / 2 + U1 * d l)

/-- Die Divergenz `∇^μT_{μν} = g^{λμ}∇_λT_{μν}`. -/
def divT (gi g D : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) (U1 : ℝ) (ν : Fin 4) : ℝ :=
  ∑ l, ∑ μ, gi l μ * dT gi g D d U1 l μ ν

/-- `Box Φ = g^{λμ}∇_λ∇_μΦ`. -/
def box (gi D : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ l, ∑ μ, gi l μ * D l μ

theorem dKin_symm (gi D : Matrix (Fin 4) (Fin 4) ℝ) (hgi : gi.IsSymm) (d : Fin 4 → ℝ)
    (l : Fin 4) : dKin gi D d l = 2 * ∑ α, ∑ β, gi α β * D l α * d β := by
  unfold dKin
  have hsw : ∑ α, ∑ β, gi α β * (d α * D l β) = ∑ α, ∑ β, gi α β * D l α * d β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    rw [hgi.apply α β]
    ring
  have h1 : dKin gi D d l = ∑ α, ∑ β, gi α β * D l α * d β
      + ∑ α, ∑ β, gi α β * (d α * D l β) := by
    unfold dKin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    ring
  rw [h1, hsw]
  ring

/-- **Off-shell-Identität:** `∇^μT_{μν} = (Box Φ - U'(Φ))∇_νΦ`. -/
theorem divergence_identity (gi g D : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hgi : gi.IsSymm) (hD : D.IsSymm) (d : Fin 4 → ℝ) (U1 : ℝ) (ν : Fin 4) :
    divT gi g D d U1 ν = (box gi D - U1) * d ν := by
  -- Kontraktion g^{λμ} g_{μν} = δ^λ_ν
  have hdelta : ∀ l : Fin 4, ∑ μ, gi l μ * g μ ν = if l = ν then 1 else 0 := by
    intro l
    have h := congrFun (congrFun hg l) ν
    rw [Matrix.mul_apply] at h
    rw [h, Matrix.one_apply]
  have hA : ∀ l μ : Fin 4, gi l μ * dT gi g D d U1 l μ ν
      = gi l μ * D l μ * d ν + gi l μ * d μ * D l ν
        - (gi l μ * g μ ν) * (dKin gi D d l / 2 + U1 * d l) := by
    intro l μ
    unfold dT
    ring
  have hsplit : divT gi g D d U1 ν = (∑ l, ∑ μ, gi l μ * D l μ) * d ν
      + ∑ l, ∑ μ, gi l μ * d μ * D l ν
      - ∑ l, (∑ μ, gi l μ * g μ ν) * (dKin gi D d l / 2 + U1 * d l) := by
    unfold divT
    simp only [hA]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsplit]
  simp only [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [dKin_symm gi D hgi d ν]
  have hmid : ∑ l, ∑ μ, gi l μ * d μ * D l ν = ∑ α, ∑ β, gi α β * D ν α * d β := by
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    rw [hD.apply ν α]
    ring
  rw [hmid]
  unfold box
  ring

/-- Die Feldgleichung ist hinreichend für verschwindende Divergenz. -/
theorem divergence_zero_on_shell (gi g D : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hgi : gi.IsSymm) (hD : D.IsSymm) (d : Fin 4 → ℝ) (U1 : ℝ) (hKG : box gi D = U1)
    (ν : Fin 4) : divT gi g D d U1 ν = 0 := by
  rw [divergence_identity gi g D hg hgi hD d U1 ν, hKG, sub_self, zero_mul]

/-- **Bianchi-Bedingung:** Gilt die Einstein-Gleichung `G + Λg = κT` in einer Umgebung,
so ist (wegen `∇g = 0`) `∇_λG_{μν} = κ∇_λT_{μν}`; mit `∇^μG_{μν} = 0` und `κ ≠ 0` folgt
`∇^μT_{μν} = 0`. -/
theorem bianchi_divergence (gi : Matrix (Fin 4) (Fin 4) ℝ) (dG dTv : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (κ : ℝ) (hκ : κ ≠ 0) (hE : ∀ l μ ν, dG l μ ν = κ * dTv l μ ν)
    (hB : ∀ ν, ∑ l, ∑ μ, gi l μ * dG l μ ν = 0) (ν : Fin 4) :
    ∑ l, ∑ μ, gi l μ * dTv l μ ν = 0 := by
  have h := hB ν
  simp only [hE] at h
  have h2 : κ * ∑ l, ∑ μ, gi l μ * dTv l μ ν = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hκ
  · exact h3

/-- **Einstein-Gleichung mit nackter Skalarquelle erzwingt die Feldgleichung**, wo
`∇_νΦ ≠ 0`: eine Konfiguration mit `Box Φ ≠ U'(Φ)` (etwa eine Bohmsche Feldkonfiguration
mit Quantenterm) ist dort keine zulässige Einstein-Quelle. -/
theorem einstein_forces_field_equation (gi g D : Matrix (Fin 4) (Fin 4) ℝ) (hg : gi * g = 1)
    (hgi : gi.IsSymm) (hD : D.IsSymm) (d : Fin 4 → ℝ) (U1 : ℝ)
    (dG : Fin 4 → Fin 4 → Fin 4 → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (hE : ∀ l μ ν, dG l μ ν = κ * dT gi g D d U1 l μ ν)
    (hB : ∀ ν, ∑ l, ∑ μ, gi l μ * dG l μ ν = 0) (ν : Fin 4) (hν : d ν ≠ 0) :
    box gi D = U1 := by
  have h := bianchi_divergence gi dG (dT gi g D d U1) κ hκ hE hB ν
  have h2 : divT gi g D d U1 ν = 0 := h
  rw [divergence_identity gi g D hg hgi hD d U1 ν] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hν

/-- **Umkehrung gilt nicht allgemein:** bei konstantem Feld (`∇Φ = 0`, `∇∇Φ = 0`) und
`U'(Φ) = 1` verschwindet die Divergenz, obwohl `Box Φ - U'(Φ) = -1 ≠ 0`. -/
theorem converse_fails (gi g : Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ ν, divT gi g 0 (fun _ => 0) 1 ν = 0) ∧ box gi 0 - 1 ≠ 0 := by
  constructor
  · intro ν
    simp [divT, dT, dKin]
  · simp [box]

end
end QuellenIdentitaet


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
