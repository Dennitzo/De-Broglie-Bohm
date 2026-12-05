import Lean
import Mathlib
/-
Beweis: Bohmsche Führungsgeschwindigkeit
Kapitel: 2
Baut auf: Basis/PolarDerivationKernel
Aussage: Für z ungleich 0 gilt Im(conj z * w)/|z|^2 = Im(w/z); der Imaginärteil ist antisymmetrisch, Im(conj z * w) = -Im(z * conj w), und die paraxiale Führung ist Im(du/u)/k.
-/



open Complex ComplexConjugate

namespace BohmFuehrungsgeschwindigkeit

/-- Kernidentität der Bohmschen Geschwindigkeit: conj z * w / |z|^2 = w / z für z ungleich 0. -/
theorem conj_mul_div_normSq (z w : ℂ) (hz : z ≠ 0) :
    conj z * w / (Complex.normSq z : ℂ) = w / z := by
  rw [Complex.normSq_eq_conj_mul_self]
  have hc : conj z ≠ 0 := (map_ne_zero _).mpr hz
  field_simp

/-- Führungsgeschwindigkeit: Im(conj z * w)/|z|^2 = Im(w/z) für z ungleich 0. -/
theorem bohm_velocity_identity (z w : ℂ) (hz : z ≠ 0) :
    (conj z * w).im / Complex.normSq z = (w / z).im := by
  rw [← conj_mul_div_normSq z w hz, Complex.div_ofReal_im]

/-- Antisymmetrie des Imaginärteils: Im(conj z * w) = -Im(z * conj w). -/
theorem bohm_velocity_antisymmetry (z w : ℂ) :
    (conj z * w).im = -(z * conj w).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Paraxiale Führung: Im(conj u * du)/(k |u|^2) = Im(du/u)/k für u, k ungleich 0. -/
theorem paraxial_velocity (u du : ℂ) (k : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    (conj u * du).im / (k * Complex.normSq u) = (du / u).im / k := by
  rw [← bohm_velocity_identity u du hu]
  have hn : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  field_simp

end BohmFuehrungsgeschwindigkeit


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
