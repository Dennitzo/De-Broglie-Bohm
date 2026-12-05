import Lean
import Mathlib
/-
Beweis: Strukturfunktion der Gowdy-Klammeralgebra
Kapitel: 19
Baut auf: Funktional/Modenturm/PotentialKriterium
Aussage: Die Strukturfunktion e^(-2a) der Gowdy-Klammer {H[N], H[M]} ist positiv mit Ableitung -2 e^(-2a); homogene Gradienten führen auf Bianchi I zurück. Die Schließung der Klammeralgebra selbst ist hier nicht formalisiert.
-/



/-
Gowdy-T3-Midisuperspace: Strukturfunktion der Klammer {H[N], H[M]} = D[e^(-2a)(N M' - N' M)].
Formalisiert sind nur Eigenschaften der Strukturfunktion und die homogene Rückführung auf
Bianchi I. Die Schließung der Klammeralgebra erster Klasse wird im Text analytisch begründet
und ist hier nicht als formaler Satz enthalten.
-/

namespace GowdyAlgebra

/-- Strukturfunktion q^(theta theta) = e^(-2a). -/
noncomputable def structureFunction (a : ℝ) : ℝ := Real.exp (-2 * a)

/-- Die Strukturfunktion ist positiv. -/
theorem structureFunction_pos (a : ℝ) : 0 < structureFunction a := Real.exp_pos _

/-- Ableitung der Strukturfunktion nach a. -/
theorem structureFunction_hasDerivAt (a : ℝ) :
    HasDerivAt structureFunction (-2 * structureFunction a) a := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * a) * (-2 * 1)) a :=
    ((hasDerivAt_id a).const_mul (-2 : ℝ)).exp
  have e : Real.exp (-2 * a) * (-2 * 1) = -2 * structureFunction a := by
    unfold structureFunction
    ring
  rw [e] at h
  exact h

/-- Die Strukturfunktion fällt streng in a. -/
theorem structureFunction_strictAnti : StrictAnti structureFunction := by
  intro x y hxy
  unfold structureFunction
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Form des Klammerkoeffizienten {H[N], H[M]}: e^(-2a)(N M' - N' M). -/
theorem H_bracket_structure (a N M N' M' : ℝ) :
    structureFunction a * (N * M' - N' * M) = Real.exp (-2 * a) * (N * M' - N' * M) := rfl

/-- Der Klammerkoeffizient ist antisymmetrisch in (N, M). -/
theorem H_bracket_antisymm (a N M N' M' : ℝ) :
    structureFunction a * (M * N' - M' * N) = -(structureFunction a * (N * M' - N' * M)) := by
  ring

/-- Der Klammerkoeffizient verschwindet genau dann, wenn N M' = N' M. -/
theorem H_bracket_eq_zero_iff (a N M N' M' : ℝ) :
    structureFunction a * (N * M' - N' * M) = 0 ↔ N * M' = N' * M := by
  rw [mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_left (structureFunction_pos a).ne', Or.inr⟩

/-- Homogene Rückführung auf Bianchi I: verschwindende Gradienten geben eine verschwindende
Gradientenenergie, und umgekehrt. -/
theorem bianchi_reduction (b' c' Phi' : ℝ) :
    b' ^ 2 + c' ^ 2 + Phi' ^ 2 = 0 ↔ b' = 0 ∧ c' = 0 ∧ Phi' = 0 := by
  constructor
  · intro h
    have hb : b' ^ 2 = 0 := by nlinarith [sq_nonneg b', sq_nonneg c', sq_nonneg Phi']
    have hc : c' ^ 2 = 0 := by nlinarith [sq_nonneg b', sq_nonneg c', sq_nonneg Phi']
    have hp : Phi' ^ 2 = 0 := by nlinarith [sq_nonneg b', sq_nonneg c', sq_nonneg Phi']
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb,
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hc, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hp⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end GowdyAlgebra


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
