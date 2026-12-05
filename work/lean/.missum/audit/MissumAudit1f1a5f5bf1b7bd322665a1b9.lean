import Lean
import Mathlib
/-
Beweis: DeWitt-Spurprojektion, Kettenregel der eingeschränkten Phase und reduzierte Legendre-Relation
Kapitel: 19
Baut auf: GeometrieFeld/ADM/ADMConstraintLegendre; GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung
Aussage: Für symmetrische h und pi in drei Dimensionen und s = sqrt h ungleich 0 ist G_ijkl pi^kl mit G_ijkl = (h_ik h_jl + h_il h_jk - h_ij h_kl)/(2s) gleich (pi_ij - h_ij tau/2)/s mit pi_ij = (h pi h)_ij und tau = h_kl pi^kl, also gleich (pi^TF_ij - h_ij tau/6)/s; ist S auf den Metrikkoeffizienten in e^{2 alpha} delta differenzierbar mit Gradient pi, so hat die eingeschränkte Phase S_red(alpha) = S(e^{2 alpha} delta) die Ableitung 2 e^{2 alpha} sum_i pi_ii; die Legendre-Relation p_alpha = -e^{3 alpha} alpha-Punkt/(beta N) ist für beta N ungleich 0 äquivalent zur Führung alpha-Punkt = -beta N e^{-3 alpha} p_alpha, also alpha-Punkt = -beta N e^{-3 alpha} 2 a^2 sum_i pi_ii, und die inverse induzierte Metrik von beta^{-1} e^{3 alpha} diag(-1, 1) ist beta e^{-3 alpha} diag(-1, 1).
-/



noncomputable section

open Real

namespace SupermetrikReduktion

/-- DeWitt-Supermetrik mit Dichtegewicht `1/s`, `s = sqrt h`. -/
def G (h : Fin 3 → Fin 3 → ℝ) (s : ℝ) (i j k l : Fin 3) : ℝ :=
  (h i k * h j l + h i l * h j k - h i j * h k l) / (2 * s)

/-- Spurprojektion `G_ijkl pi^kl = (pi_ij - h_ij tau/2)/s`. -/
theorem dewitt_kontraktion (h Pm : Fin 3 → Fin 3 → ℝ) (s : ℝ) (hs : s ≠ 0)
    (hh : ∀ a b, h a b = h b a) (hPm : ∀ a b, Pm a b = Pm b a) (i j : Fin 3) :
    ∑ k, ∑ l, G h s i j k l * Pm k l
      = ((∑ k, ∑ l, h i k * Pm k l * h l j) - h i j * (∑ k, ∑ l, h k l * Pm k l) / 2) / s := by
  unfold G
  have e1 := hh 1 0
  have e2 := hh 2 0
  have e3 := hh 2 1
  have f1 := hPm 1 0
  have f2 := hPm 2 0
  have f3 := hPm 2 1
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e1, e2, e3, f1, f2, f3] <;>
    field_simp <;> ring

/-- Umgewichtung des Spuranteils: `pi_ij - h_ij tau/2 = pi^TF_ij - h_ij tau/6` mit
`pi^TF_ij = pi_ij - h_ij tau/3`. -/
theorem spurfrei_form (pij hij τ : ℝ) : pij - hij * τ / 2 = (pij - hij * τ / 3) - hij * τ / 6 := by
  ring

/-- Kettenregel der eingeschraenkten Phase: `d S_red/d alpha = 2 e^{2 alpha} sum_i pi_ii`. -/
theorem kettenregel (S : (Fin 3 → Fin 3 → ℝ) → ℝ) (L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ)
    (Pm : Fin 3 → Fin 3 → ℝ) (α : ℝ)
    (hS : HasFDerivAt S L (fun i j => exp (2 * α) * (if i = j then 1 else 0)))
    (hL : ∀ H, L H = ∑ i, ∑ j, Pm i j * H i j) :
    HasDerivAt (fun a => S (fun i j => exp (2 * a) * (if i = j then 1 else 0)))
      (2 * exp (2 * α) * ∑ i, Pm i i) α := by
  have hh : HasDerivAt (fun a => fun (i j : Fin 3) => exp (2 * a) * (if i = j then (1 : ℝ) else 0))
      (fun i j => 2 * exp (2 * α) * (if i = j then 1 else 0)) α := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    have h := ((hasDerivAt_id α).const_mul 2).exp.mul_const (if i = j then (1 : ℝ) else 0)
    convert h using 1
    simp only [id]
    ring
  have hc := hS.comp_hasDerivAt α hh
  convert hc using 1
  rw [hL]
  simp [Fin.sum_univ_three]
  ring

/-- Legendre-Relation und reduzierte Fuehrung sind dieselbe Aussage. -/
theorem legendre_fuehrung (β N E3 v pα : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) (hE : E3 ≠ 0) :
    pα = -(E3 * v) / (β * N) ↔ v = -β * N * E3⁻¹ * pα := by
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- Mit `p_alpha = 2 a^2 sum_i pi_ii` lautet die Fuehrung
`alpha-Punkt = -beta N e^{-3 alpha} 2 a^2 sum_i pi_ii`. -/
theorem fuehrung_funktional (β N E3 a2 v trP : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) (hE : E3 ≠ 0)
    (hp : 2 * a2 * trP = -(E3 * v) / (β * N)) :
    v = -β * N * E3⁻¹ * (2 * a2 * trP) :=
  (legendre_fuehrung β N E3 v (2 * a2 * trP) hβ hN hE).mp hp

/-- Inverse der induzierten Konfigurationsmetrik `beta^{-1} e^{3 alpha} diag(-1, 1)`. -/
theorem induzierte_metrik (β E3 : ℝ) (hβ : β ≠ 0) (hE : E3 ≠ 0) :
    !![-(E3 / β), 0; 0, E3 / β] * !![-(β * E3⁻¹), 0; 0, β * E3⁻¹] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

end SupermetrikReduktion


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
