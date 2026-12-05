import Lean
import Mathlib
/-
Beweis: Äquivarianz entlang einer regulären Bahn
Kapitel: 2
Baut auf: Basis/Gleichgewicht/BellTransport
Aussage: Erfüllen die Ensembledichte rho und die Gleichgewichtsdichte |Psi|^2 > 0 entlang derselben Bahn auf einem offenen Zeitintervall dasselbe Kompressionsgesetz D_t f = -f div v, so folgt aus rho = |Psi|^2 zu einer Zeit t0 die Gleichheit zu allen Zeiten des Intervalls; ebenso ist rho J entlang der Bahn konstant, wenn der Jacobian J das Liouville-Gesetz D_t J = (div v) J erfüllt.
-/



namespace Aequivarianz

/-- Der Quotient rho/q hat entlang der Bahn die Ableitung null. -/
theorem ratio_hasDerivAt_zero (rho q θ : ℝ → ℝ) (t : ℝ) (hq : q t ≠ 0)
    (hrho : HasDerivAt rho (-(rho t) * θ t) t) (hqd : HasDerivAt q (-(q t) * θ t) t) :
    HasDerivAt (fun s => rho s / q s) 0 t := by
  convert hrho.div hqd hq using 1
  field_simp
  ring

/-- Äquivarianz entlang der Bahn: Gleichheit zu einer Zeit überträgt sich auf das ganze Intervall. -/
theorem equivariance_on_interval (rho q θ : ℝ → ℝ) (a b t0 t : ℝ)
    (hq : ∀ s ∈ Set.Ioo a b, 0 < q s)
    (hrho : ∀ s ∈ Set.Ioo a b, HasDerivAt rho (-(rho s) * θ s) s)
    (hqd : ∀ s ∈ Set.Ioo a b, HasDerivAt q (-(q s) * θ s) s)
    (ht0 : t0 ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) (hinit : rho t0 = q t0) :
    rho t = q t := by
  have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun u => rho u / q u) 0 s := fun s hs =>
    ratio_hasDerivAt_zero rho q θ s (hq s hs).ne' (hrho s hs) (hqd s hs)
  have hconst : rho t / q t = rho t0 / q t0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht ht0
  have hq0 := (hq t0 ht0).ne'
  have hqt := (hq t ht).ne'
  rw [hinit, div_self hq0] at hconst
  rw [div_eq_one_iff_eq hqt] at hconst
  exact hconst

/-- Lagrangesche Form: rho J ist entlang der Bahn konstant. -/
theorem density_jacobian_hasDerivAt_zero (rho J θ : ℝ → ℝ) (t : ℝ)
    (hrho : HasDerivAt rho (-(rho t) * θ t) t) (hJ : HasDerivAt J (θ t * J t) t) :
    HasDerivAt (fun s => rho s * J s) 0 t := by
  convert hrho.mul hJ using 1
  ring

end Aequivarianz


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
