import Lean
import Mathlib
/-
Beweis: Führung im Produktzustand und Nichtlokalität im verschränkten Fall
Kapitel: 2
Baut auf: Basis/BohmFuehrungsgeschwindigkeit
Aussage: Für einen Produktzustand Psi = phi1(x1) phi2(x2) ist die Führungsgeschwindigkeit des ersten Teilchens Im(conj Psi d1 Psi)/|Psi|^2 gleich der Einteilchengröße Im(conj phi1 d phi1)/|phi1|^2 und hängt nicht von x2 ab; für den nicht faktorisierenden Zustand Psi = x1 + i x2 hängt sie dagegen von x2 ab.
-/



namespace ProduktzustandFuehrung

open Complex

/-- Faktorisierung der Führung: z1, z2 sind die Werte von phi1, phi2, w1 die Ableitung von phi1;
die Ableitung des Produkts nach x1 ist w1 z2. -/
theorem product_velocity (z1 z2 w1 : ℂ) (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) :
    ((starRingEnd ℂ) (z1 * z2) * (w1 * z2)).im / Complex.normSq (z1 * z2)
      = ((starRingEnd ℂ) z1 * w1).im / Complex.normSq z1 := by
  have hn2 : Complex.normSq z2 ≠ 0 := by
    rwa [Ne, Complex.normSq_eq_zero]
  have hz : (starRingEnd ℂ) (z1 * z2) * (w1 * z2)
      = ((starRingEnd ℂ) z1 * w1) * ((Complex.normSq z2 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_mul]
    ring
  rw [hz, Complex.normSq_mul, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
  field_simp

/-- Geschwindigkeit des ersten Teilchens im Zustand Psi = x1 + i x2 (d1 Psi = 1). -/
noncomputable def v1 (x1 x2 : ℝ) : ℝ :=
  ((starRingEnd ℂ) ((x1 : ℂ) + I * (x2 : ℂ)) * 1).im / Complex.normSq ((x1 : ℂ) + I * (x2 : ℂ))

theorem v1_formula (x1 x2 : ℝ) : v1 x1 x2 = -x2 / (x1 ^ 2 + x2 ^ 2) := by
  unfold v1
  simp [Complex.normSq_apply]
  ring

/-- Nichtlokalität: bei festem x1 = 1 ändert ein Wechsel von x2 die Geschwindigkeit. -/
theorem v1_depends_on_x2 : v1 1 0 ≠ v1 1 1 := by
  rw [v1_formula, v1_formula]
  norm_num

end ProduktzustandFuehrung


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
