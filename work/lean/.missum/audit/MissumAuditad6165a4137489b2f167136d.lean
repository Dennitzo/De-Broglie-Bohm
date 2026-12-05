import Lean
import Mathlib
/-
Beweis: Exakte Zerlegung des gemittelten kinetischen Terms in den Uhrimpuls auf dem freien Schnitt
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/ZweiModenDynamik
Aussage: Ein stetiges, 2pi-periodisches und ungerades f hat über [0, 2pi] das Integral null; für alpha = b cos 2theta - 3b^2/4 und P = pi (1 + 3b cos 2theta) + (4/3) e^(-3b/4) sin theta ist daher das Periodenmittel von e^(-3 alpha) P^2 exakt gleich pi^2 E(b) + (16/9) e^(-3b/2) <e^(-3 alpha) sin^2>, mit E(b) = <e^(-3 alpha)(1 + 3b cos 2theta)^2>, weil der Kreuzterm unter theta -> -theta das Vorzeichen wechselt; insbesondere hängt der kinetische Mittelwert vom Uhrimpuls nur über pi^2 E(b) ab.
-/



namespace MittelungsZerlegung

open Real

noncomputable def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

/-- Ungerade periodische Funktionen haben über eine Periode das Integral null. -/
theorem ungerade_null (f : ℝ → ℝ) (hper : ∀ θ, f (θ + 2 * π) = f θ)
    (hodd : ∀ θ, f (-θ) = -f θ) : ∫ θ in (0:ℝ)..2 * π, f θ = 0 := by
  have hP : Function.Periodic f (2 * π) := hper
  have e1 : ∫ θ in (0:ℝ)..2 * π, f θ = ∫ θ in (-π)..π, f θ := by
    have := hP.intervalIntegral_add_eq 0 (-π)
    simp only [zero_add] at this
    rw [this]
    congr 1
    ring
  have e2 : ∫ θ in (-π)..π, f (-θ) = ∫ θ in (-π)..π, f θ := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have e3 : ∫ θ in (-π)..π, f (-θ) = -∫ θ in (-π)..π, f θ := by
    simp only [hodd]
    exact intervalIntegral.integral_neg
  rw [e1]
  linarith

/-- Der Kreuzterm e^(-3 alpha)(1 + 3b cos 2theta) sin theta hat Periodenmittel null. -/
theorem kreuzterm_null (b : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, Real.exp (-3 * (b * Real.cos (2 * θ) - 3 * b ^ 2 / 4))
      * (1 + 3 * b * Real.cos (2 * θ)) * Real.sin θ = 0 := by
  apply ungerade_null
  · intro θ
    have h1 : Real.cos (2 * (θ + 2 * π)) = Real.cos (2 * θ) := by
      rw [show 2 * (θ + 2 * π) = 2 * θ + (2:ℕ) * (2 * π) by push_cast; ring]
      exact Real.cos_add_nat_mul_two_pi _ _
    rw [h1, Real.sin_add_two_pi]
  · intro θ
    rw [show 2 * -θ = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg]
    ring

/-- Exakte Zerlegung des kinetischen Mittelwerts in den Uhrimpuls. -/
theorem zerlegung (b pp : ℝ) :
    mittel (fun θ => Real.exp (-3 * (b * Real.cos (2 * θ) - 3 * b ^ 2 / 4))
      * (pp * (1 + 3 * b * Real.cos (2 * θ)) + 4 / 3 * Real.exp (-(3 * b / 4)) * Real.sin θ) ^ 2)
    = pp ^ 2 * mittel (fun θ => Real.exp (-3 * (b * Real.cos (2 * θ) - 3 * b ^ 2 / 4))
        * (1 + 3 * b * Real.cos (2 * θ)) ^ 2)
      + 16 / 9 * Real.exp (-(3 * b / 2)) * mittel (fun θ =>
        Real.exp (-3 * (b * Real.cos (2 * θ) - 3 * b ^ 2 / 4)) * Real.sin θ ^ 2) := by
  set w : ℝ → ℝ := fun θ => Real.exp (-3 * (b * Real.cos (2 * θ) - 3 * b ^ 2 / 4)) with hw
  have ee : Real.exp (-(3 * b / 4)) ^ 2 = Real.exp (-(3 * b / 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpt : (fun θ => w θ * (pp * (1 + 3 * b * Real.cos (2 * θ))
      + 4 / 3 * Real.exp (-(3 * b / 4)) * Real.sin θ) ^ 2)
      = fun θ => (pp ^ 2 * (w θ * (1 + 3 * b * Real.cos (2 * θ)) ^ 2)
        + 8 / 3 * pp * Real.exp (-(3 * b / 4)) * (w θ * (1 + 3 * b * Real.cos (2 * θ)) * Real.sin θ))
        + 16 / 9 * Real.exp (-(3 * b / 2)) * (w θ * Real.sin θ ^ 2) := by
    funext θ
    rw [← ee]
    ring
  have cw : Continuous w := by
    rw [hw]
    fun_prop
  have c1 : Continuous fun θ => w θ * (1 + 3 * b * Real.cos (2 * θ)) ^ 2 := by fun_prop
  have c2 : Continuous fun θ => w θ * (1 + 3 * b * Real.cos (2 * θ)) * Real.sin θ := by fun_prop
  have c3 : Continuous fun θ => w θ * Real.sin θ ^ 2 := by fun_prop
  have k0 : ∫ θ in (0:ℝ)..2 * π, w θ * (1 + 3 * b * Real.cos (2 * θ)) * Real.sin θ = 0 :=
    kreuzterm_null b
  unfold mittel
  rw [hpt, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, k0]
  · ring
  · exact (c1.const_smul (pp ^ 2)).intervalIntegrable _ _
  · exact (c2.const_smul (8 / 3 * pp * Real.exp (-(3 * b / 4)))).intervalIntegrable _ _
  · exact ((c1.const_smul (pp ^ 2)).add
      (c2.const_smul (8 / 3 * pp * Real.exp (-(3 * b / 4))))).intervalIntegrable _ _
  · exact (c3.const_smul (16 / 9 * Real.exp (-(3 * b / 2)))).intervalIntegrable _ _

end MittelungsZerlegung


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
