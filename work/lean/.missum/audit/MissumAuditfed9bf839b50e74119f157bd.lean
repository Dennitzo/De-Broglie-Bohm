import Lean
import Mathlib
/-
Beweis: Ausgerechnete Kontraktionsschwellen der Neumann-Reihe in C^3 und C^0
Kapitel: 16
Baut auf: Bounce/Fortsetzung/DuhamelSchranken; Bounce/Fortsetzung/NeumannBanach; Bounce/Fortsetzung/PotentialSchranken
Aussage: Mit A_3(T) = 4(T^2 + 6T + 4), den Normen |P|_{C^2} = 36 P_max = 35,321 (T = 0,05) und 158,298 (T = 0,3) sowie T^2 P_max = 0,39574 (T = 0,3) bei ħ = 1 ist die C^3-Schwelle λ_* = ħ^2/(A_3 |P|_{C^2}) gleich 1,645·10^{-3} bei T = 0,05 und 2,681·10^{-4} bei T = 0,3 (jeweils auf die angegebenen Stellen), die C^0-Schwelle ħ^2/(T^2 P_max) bei T = 0,3 ist ungefähr 2,53, und die C^3-Schwelle liegt um mehr als den Faktor 9000 darunter; die Schwelle skaliert mit ħ^2.
-/



namespace KontraktionsSchwellen

/-- Ableitungsfaktor A_3(T) = 4(T^2 + 6T + 4) der C^3-Operatorschranke. -/
def A3 (T : ℝ) : ℝ := 4 * (T ^ 2 + 6 * T + 4)

theorem A3_values : A3 (1 / 20) = 1721 / 100 ∧ A3 (3 / 10) = 2356 / 100 := by
  unfold A3
  norm_num

/-- C^3-Schwelle bei T = 0,05: 1/(17,21 · 35,321) = 1,645·10^{-3} auf vier Stellen. -/
theorem lambda_c3_small :
    |1 / (A3 (1 / 20) * 35.321) - 1.645e-3| < 1e-6 := by
  unfold A3
  norm_num [abs_lt]

/-- C^3-Schwelle bei T = 0,3: 1/(23,56 · 158,298) = 2,681·10^{-4} auf vier Stellen. -/
theorem lambda_c3_large :
    |1 / (A3 (3 / 10) * 158.298) - 2.681e-4| < 1e-7 := by
  unfold A3
  norm_num [abs_lt]

/-- C^0-Schwelle bei T = 0,3: 1/(0,3^2 · 4,39716) liegt bei 2,53. -/
theorem lambda_c0 :
    |1 / ((3 / 10 : ℝ) ^ 2 * 4.39716) - 2.53| < 0.005 := by
  norm_num [abs_lt]

/-- Die Ableitungskontrolle ist der limitierende Faktor: bei T = 0,3 ist die C^3-Schwelle
kleiner als ein Neuntausendstel der C^0-Schwelle. -/
theorem c3_limits :
    9000 * (1 / (A3 (3 / 10) * 158.298)) < 1 / ((3 / 10 : ℝ) ^ 2 * 4.39716) := by
  unfold A3
  norm_num

/-- Skalierung mit ħ^2: λ_*(ħ) = ħ^2 λ_*(1). -/
theorem hbar_scaling (ħ B : ℝ) (hB : B ≠ 0) : ħ ^ 2 / B = ħ ^ 2 * (1 / B) := by
  field_simp

end KontraktionsSchwellen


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
