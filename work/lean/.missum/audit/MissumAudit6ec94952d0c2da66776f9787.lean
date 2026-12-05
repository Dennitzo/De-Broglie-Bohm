import Lean
import Mathlib
/-
Beweis: Schwache Konsistenz mehrerer Constraints auf dem Führungsgraphen
Kapitel: 6
Baut auf: GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung; Bounce/UnifiedConstraints
Aussage: Verschwinden zwei Constraints H und K identisch auf dem Graphen p = dS, so gilt nach der Kettenregel d_{q^A}H = -Sum_B d_{p_B}H S_{AB} und ebenso für K, und ihre Poisson-Klammer Sum_A (d_{q^A}H d_{p_A}K - d_{p_A}H d_{q^A}K) ist auf dem Graphen gleich Sum_{A,B} d_{p_A}H d_{p_B}K (S_{AB} - S_{BA}) für jede endliche Dimension n; bei symmetrischem S_{AB} = d_A d_B S verschwindet sie, und ohne Symmetrie der zweiten Ableitungen gibt es Beispiele mit von null verschiedener Klammer.
-/



namespace SchwacheKonsistenz

variable {n : ℕ}

/-- Poisson-Klammer aus den partiellen Ableitungen an einem Punkt:
`{H,K} = Σ_A (d_{q^A}H d_{p_A}K - d_{p_A}H d_{q^A}K)`. -/
def bracket (Hq Hp Kq Kp : Fin n → ℝ) : ℝ := ∑ A, (Hq A * Kp A - Hp A * Kq A)

/-- **Klammer auf dem Graphen.** Mit den Kettenregel-Identitäten
`Hq A + Σ_B Hp B T A B = 0` und `Kq A + Σ_B Kp B T A B = 0` (`T A B = d_A d_B S`) ist
`{H,K} = Σ_{A,B} Hp A Kp B (T A B - T B A)`. -/
theorem bracket_on_graph (Hq Hp Kq Kp : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (hH : ∀ A, Hq A + ∑ B, Hp B * T A B = 0) (hK : ∀ A, Kq A + ∑ B, Kp B * T A B = 0) :
    bracket Hq Hp Kq Kp = ∑ A, ∑ B, Hp A * Kp B * (T A B - T B A) := by
  have eH : ∀ A, Hq A = -∑ B, Hp B * T A B := fun A => by linarith [hH A]
  have eK : ∀ A, Kq A = -∑ B, Kp B * T A B := fun A => by linarith [hK A]
  unfold bracket
  simp only [eH, eK]
  have e1 : ∑ A, (-∑ B, Hp B * T A B) * Kp A = -∑ A, ∑ B, Hp A * Kp B * T B A := by
    rw [Finset.sum_comm (f := fun A B => Hp A * Kp B * T B A), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun B _ => by ring)
  have e2 : ∑ A, Hp A * (-∑ B, Kp B * T A B) = -∑ A, ∑ B, Hp A * Kp B * T A B := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun B _ => by ring)
  have e3 : ∑ A, ∑ B, Hp A * Kp B * (T A B - T B A)
      = ∑ A, ∑ B, Hp A * Kp B * T A B - ∑ A, ∑ B, Hp A * Kp B * T B A := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun B _ => by ring)
  rw [Finset.sum_sub_distrib, e1, e2, e3]
  ring

/-- **Schwache Konsistenz:** bei symmetrischen zweiten Ableitungen verschwindet die Klammer
auf dem Graphen. -/
theorem weak_consistency (Hq Hp Kq Kp : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (hT : ∀ A B, T A B = T B A)
    (hH : ∀ A, Hq A + ∑ B, Hp B * T A B = 0) (hK : ∀ A, Kq A + ∑ B, Kp B * T A B = 0) :
    bracket Hq Hp Kq Kp = 0 := by
  rw [bracket_on_graph Hq Hp Kq Kp T hH hK]
  refine Finset.sum_eq_zero (fun A _ => Finset.sum_eq_zero (fun B _ => ?_))
  rw [hT A B, sub_self, mul_zero]

/-- **Kettenregel-Identität aus dem identischen Verschwinden.** Ist `y ↦ H(q(y), dS(q(y)))`
entlang der Linie `A` identisch null und hat dort die Ableitung
`Hq A + Σ_B Hp B T A B`, so verschwindet diese. -/
theorem chain_identity (F : ℝ → ℝ) (t : ℝ) (Hq : ℝ) (Hp T : Fin n → ℝ)
    (hF : HasDerivAt F (Hq + ∑ B, Hp B * T B) t) (hzero : ∀ y, F y = 0) :
    Hq + ∑ B, Hp B * T B = 0 := by
  have hz : F = fun _ => (0 : ℝ) := funext hzero
  rw [hz] at hF
  exact hF.unique (hasDerivAt_const t (0 : ℝ))

/-- **Die Symmetrie ist nötig.** Für `n = 2`, `H = p_1`, `K = p_2` auf einem Graphen mit
nicht symmetrischer Matrix `T` (`T 0 1 = 1`, sonst null) gelten die Kettenregel-Identitäten,
aber die Klammer ist `1`. -/
theorem symmetry_needed :
    let Hp : Fin 2 → ℝ := ![1, 0]
    let Kp : Fin 2 → ℝ := ![0, 1]
    let T : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, 0]]
    let Hq : Fin 2 → ℝ := fun A => -∑ B, Hp B * T A B
    let Kq : Fin 2 → ℝ := fun A => -∑ B, Kp B * T A B
    (∀ A, Hq A + ∑ B, Hp B * T A B = 0) ∧ (∀ A, Kq A + ∑ B, Kp B * T A B = 0) ∧
      bracket Hq Hp Kq Kp = 1 := by
  intro Hp Kp T Hq Kq
  refine ⟨fun A => by simp [Hq], fun A => by simp [Kq], ?_⟩
  simp [bracket, Hq, Kq, Hp, Kp, T, Fin.sum_univ_two]

end SchwacheKonsistenz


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
