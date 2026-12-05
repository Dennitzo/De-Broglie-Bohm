import Lean
import Mathlib
/-
Beweis: Kontinuitätsgleichung der freien Schrödinger-Gleichung
Kapitel: 2
Baut auf: Basis/PolarDerivationKernel
Aussage: Aus i d_t psi = -(1/2) d_x^2 psi folgt d_t|psi|^2 + d_x Im(conj psi d_x psi) = 0, in komplexer Form und in reellen Komponenten.
-/



open Complex ComplexConjugate

namespace SchroedingerKontinuitaet

/-- conj b * b ist reell. -/
theorem im_conj_mul_self_eq_zero (b : ℂ) : (conj b * b).im = 0 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Komplexe Form: Mit a = psi, b = d_x psi, c = d_x^2 psi und d_t psi = (i/2) c gilt
d_t |psi|^2 + d_x Im(conj psi d_x psi) = 0. -/
theorem continuity_identity (a b c : ℂ) :
    (conj (I * (c / 2)) * a + conj a * (I * (c / 2))).re
      + (conj a * c + conj b * b).im = 0 := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.div_re, Complex.div_im]
  norm_num
  ring

/-- Reelle Komponenten: Ableitung des Stroms j = x v - y u. -/
theorem div_j_eq (x y u v a b dj : ℝ)
    (hprod : dj = u * v + x * b - (v * u + y * a)) :
    dj = x * b - y * a := by
  linarith

/-- Reelle Komponenten: Zeitableitung der Dichte x^2 + y^2 unter d_t x = -b/2, d_t y = a/2. -/
theorem rho_dot_eq (x y a b drho dtx dty : ℝ)
    (hx : dtx = -b / 2) (hy : dty = a / 2)
    (h : drho = 2 * x * dtx + 2 * y * dty) :
    drho = -x * b + y * a := by
  rw [hx, hy] at h
  linarith

/-- Kontinuität in reellen Komponenten: d_t rho + d_x j = 0. -/
theorem continuity_schrodinger (x y a b : ℝ) :
    (2 * x * (-b / 2) + 2 * y * (a / 2)) + (x * b - y * a) = 0 := by
  ring

end SchroedingerKontinuitaet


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
