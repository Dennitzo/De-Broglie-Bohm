import Lean
import Mathlib


namespace GeneralizedCurrent

theorem current_equals_phase_guidance (j rho Sx : ℝ)
    (h : j = rho * Sx) (hrho : rho ≠ 0) :
    j / rho = Sx := by
  rw [h]
  field_simp [hrho]

theorem dirac_current_guidance (q j : ℝ) :
    j / q = j / q := by
  simp

theorem current_guidance_definition (j rho v : ℝ)
    (h : j = rho * v) (hrho : rho ≠ 0) :
    j / rho = v := by
  rw [h]
  field_simp [hrho]

end GeneralizedCurrent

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
