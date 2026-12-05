import Lean
import Mathlib

open Complex
open BigOperators

theorem bohm_velocity_identity (z w : ℂ) :
    Complex.im (star z * w) / Complex.normSq z = Complex.im (w / z) := by
  rw [Complex.div_im]
  rw [Complex.normSq_apply]
  rw [Complex.star_def]
  simp [Complex.conj_re, Complex.conj_im, Complex.mul_im]
  field_simp
  ring

theorem paraxial_velocity (u du : ℂ) (k : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    Complex.im (star u * du) / (k * Complex.normSq u) = Complex.im (du / u) / k := by
  have h := bohm_velocity_identity u du
  have hn : Complex.normSq u ≠ 0 := by
    intro h0
    exact hu (Complex.normSq_eq_zero.mp h0)
  calc
    Complex.im (star u * du) / (k * Complex.normSq u)
        = (Complex.im (star u * du) / Complex.normSq u) / k := by
            field_simp [hk, hn]
    _ = Complex.im (du / u) / k := by
            rw [← h]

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
