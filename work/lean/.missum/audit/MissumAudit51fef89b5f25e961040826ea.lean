import Lean
import Mathlib
/-
Beweis: Projizierte Variation der Uhrnormalen
Kapitel: 23
Baut auf: Konsistenz/Mehrzeiten/PhysikalischeUhr
Aussage: Für eine symmetrische inverse Metrik g^{mu nu} in n Dimensionen, einen Uhrgradienten p = dT mit X = -g(p, p) > 0 und u = -p/sqrt X hat u entlang der Variation p -> p + eps w (w = d delta T) bei eps = 0 die Ableitung delta u_nu = -X^(-1/2)(w_nu + u_nu u^mu w_mu) = -X^(-1/2) P_nu^mu w_mu mit P_nu^mu = delta_nu^mu + u_nu u^mu; die Variation ist zu u orthogonal, u^nu P_nu^mu w_mu = 0 wegen g(u, u) = -1.
-/



namespace UhrVariation

open Finset

noncomputable section

variable {n : ℕ}

/-- g(a, b) = sum g^{mu nu} a_mu b_nu. -/
def pair (g : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : ℝ := ∑ μ, ∑ ν, g μ ν * a μ * b ν

def X (g : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ := -pair g p p

def u (g : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (ν : Fin n) : ℝ := -p ν / Real.sqrt (X g p)

/-- Index heben: u^mu = sum g^{mu lambda} u_lambda. -/
def raise (g : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (μ : Fin n) : ℝ := ∑ l, g μ l * a l

theorem pair_symm (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) (a b : Fin n → ℝ) :
    pair g a b = pair g b a := by
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg j i]
  ring

theorem pair_expand (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) (p w : Fin n → ℝ)
    (e : ℝ) :
    pair g (p + e • w) (p + e • w) = pair g p p + 2 * e * pair g p w + e ^ 2 * pair g w w := by
  have hs := pair_symm g hg w p
  have h : pair g (p + e • w) (p + e • w)
      = pair g p p + e * pair g p w + e * pair g w p + e ^ 2 * pair g w w := by
    unfold pair
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, hs]
  ring

theorem pair_raise (g : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    ∑ μ, raise g a μ * b μ = pair g b a := by
  unfold raise pair
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_smul_right (g : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (c : ℝ) :
    pair g a (fun i => c * b i) = c * pair g a b := by
  unfold pair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Skalarer Kern: d/de [-(a + e b)/sqrt(X0 - 2eB - e^2 C)] bei e = 0. -/
theorem scalar_core (X0 B C a b : ℝ) (hX : 0 < X0) :
    HasDerivAt (fun e : ℝ => -(a + e * b) / Real.sqrt (X0 - 2 * e * B - e ^ 2 * C))
      (-b / Real.sqrt X0 - a * B / (X0 * Real.sqrt X0)) 0 := by
  have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * B)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
  have hq0 := (h1.const_sub X0).sub h2
  have hq : HasDerivAt (fun e : ℝ => X0 - 2 * e * B - e ^ 2 * C) (-2 * B) 0 := by
    convert hq0 using 1
    · funext e
      simp only [Pi.sub_apply]
      ring
    · norm_num
  have hX' : X0 - 2 * 0 * B - 0 ^ 2 * C ≠ 0 := by
    norm_num
    exact hX.ne'
  have hs := hq.sqrt hX'
  have hl0 := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hl : HasDerivAt (fun e : ℝ => -(a + e * b)) (-b) 0 := by
    convert hl0.neg using 1
    ring
  have hr : 0 < Real.sqrt X0 := Real.sqrt_pos.mpr hX
  have hsq : Real.sqrt (X0 - 2 * 0 * B - 0 ^ 2 * C) ≠ 0 := by
    norm_num
    exact hr.ne'
  have hd := hl.div hs hsq
  convert hd using 1
  have e0 : X0 - 2 * 0 * B - 0 ^ 2 * C = X0 := by ring
  rw [e0]
  have hsq2 : Real.sqrt X0 ^ 2 = X0 := Real.sq_sqrt hX.le
  field_simp
  rw [hsq2]
  ring

/-- Variation der Uhrnormalen: delta u_nu = -X^(-1/2)(w_nu + u_nu u^mu w_mu). -/
theorem clock_variation (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i)
    (p w : Fin n → ℝ) (hX : 0 < X g p) (ν : Fin n) :
    HasDerivAt (fun e : ℝ => u g (p + e • w) ν)
      (-(1 / Real.sqrt (X g p)) * (w ν + u g p ν * ∑ μ, raise g (u g p) μ * w μ)) 0 := by
  have hcore := scalar_core (X g p) (pair g p w) (pair g w w) (p ν) (w ν) hX
  have hfun : (fun e : ℝ => u g (p + e • w) ν)
      = fun e : ℝ => -(p ν + e * w ν) /
          Real.sqrt (X g p - 2 * e * pair g p w - e ^ 2 * pair g w w) := by
    funext e
    unfold u X
    rw [pair_expand g hg p w e]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    ring
  rw [hfun]
  convert hcore using 1
  rw [pair_raise]
  have hu : u g p = fun i => (-1 / Real.sqrt (X g p)) * p i := by
    funext i
    unfold u
    ring
  rw [hu, pair_smul_right]
  simp only
  have hr : 0 < Real.sqrt (X g p) := Real.sqrt_pos.mpr hX
  have hsq2 : Real.sqrt (X g p) ^ 2 = X g p := Real.sq_sqrt hX.le
  rw [pair_symm g hg w p]
  rw [show X g p * Real.sqrt (X g p) = Real.sqrt (X g p) ^ 3 by
    linear_combination (-(Real.sqrt (X g p))) * hsq2]
  generalize Real.sqrt (X g p) = s at hr ⊢
  field_simp
  ring

/-- g(u, u) = -1 und Orthogonalität der projizierten Variation. -/
theorem projector_orthogonal (g : Fin n → Fin n → ℝ) (p w : Fin n → ℝ) (hX : 0 < X g p) :
    pair g (u g p) (u g p) = -1 ∧
      pair g (u g p) w + pair g (u g p) (u g p) * pair g (u g p) w = 0 := by
  have hr : 0 < Real.sqrt (X g p) := Real.sqrt_pos.mpr hX
  have hsq2 : Real.sqrt (X g p) ^ 2 = X g p := Real.sq_sqrt hX.le
  have huu : pair g (u g p) (u g p) = -1 := by
    have e : pair g (u g p) (u g p) = pair g p p / Real.sqrt (X g p) ^ 2 := by
      unfold pair u
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    rw [e, hsq2]
    unfold X
    have hX' : pair g p p ≠ 0 := by
      unfold X at hX
      linarith
    field_simp
  refine ⟨huu, ?_⟩
  rw [huu]
  ring

end

end UhrVariation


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
