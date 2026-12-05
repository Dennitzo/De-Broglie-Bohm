import Lean
import Mathlib


/-
Sondierung D: Betragsquadrat-Identitaet mit voller Simp-Menge.
-/

namespace ProbeD

theorem d1 (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * star (y + x)).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp
  ring

theorem d2 (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * (y + x).conj).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp
  ring

theorem d3 (u : Complex) : Complex.normSq u = u.re * u.re + u.im * u.im := by
  obtain ⟨a, b⟩ := u
  simp

end ProbeD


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
