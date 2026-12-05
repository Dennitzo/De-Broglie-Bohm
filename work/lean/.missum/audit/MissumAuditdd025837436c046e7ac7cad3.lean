import Lean
import Mathlib
/-
Beweis: Bahn, Jacobian und transportierte Dichte des freien Gaußpakets
Kapitel: 2
Baut auf: Basis/Gleichgewicht/Aequivarianz
Aussage: Für sigma0 > 0 löst X(t) = X0 sqrt(1 + t^2/sigma0^4) die Führungsgleichung dX/dt = v(X,t) mit v(x,t) = x t/(sigma0^4 + t^2); der Jacobian J(t) = sqrt(1 + t^2/sigma0^4) erfüllt s(t) = sigma0 J(t) mit s(t)^2 = sigma0^2 + t^2/sigma0^2, und für rho(x,t) = exp(-x^2/s(t)^2)/(sqrt(pi) s(t)) gilt rho(X(t),t) J(t) = rho(X0,0).
-/



namespace GausspaketBahn

open Real

noncomputable section

/-- Führungsgeschwindigkeit des Pakets (hbar = m = 1). -/
def v (σ x t : ℝ) : ℝ := x * t / (σ ^ 4 + t ^ 2)

/-- Jacobian der affinen Streckung. -/
def J (σ t : ℝ) : ℝ := sqrt (1 + t ^ 2 / σ ^ 4)

/-- Bahn mit Startpunkt X0. -/
def X (σ X0 t : ℝ) : ℝ := X0 * J σ t

/-- Breite s(t) mit s(t)^2 = sigma0^2 + t^2/sigma0^2. -/
def s (σ t : ℝ) : ℝ := sqrt (σ ^ 2 + t ^ 2 / σ ^ 2)

/-- Born-Dichte des Pakets. -/
def rho (σ x t : ℝ) : ℝ := exp (-x ^ 2 / s σ t ^ 2) / (sqrt π * s σ t)

theorem J_pos (σ t : ℝ) : 0 < J σ t := by
  unfold J
  apply sqrt_pos.mpr
  positivity

theorem s_eq_sigma_J (σ t : ℝ) (hσ : 0 < σ) : s σ t = σ * J σ t := by
  unfold s J
  have h : σ ^ 2 + t ^ 2 / σ ^ 2 = σ ^ 2 * (1 + t ^ 2 / σ ^ 4) := by
    field_simp
  rw [h, sqrt_mul (sq_nonneg σ), sqrt_sq hσ.le]

/-- Die Bahn löst die Führungsgleichung. -/
theorem trajectory_solves_guidance (σ X0 t : ℝ) (hσ : 0 < σ) :
    HasDerivAt (X σ X0) (v σ (X σ X0 t) t) t := by
  have hσ4 : 0 < σ ^ 4 := by positivity
  have hpos : 0 < 1 + t ^ 2 / σ ^ 4 := by positivity
  have hin : HasDerivAt (fun u => 1 + u ^ 2 / σ ^ 4) (2 * t / σ ^ 4) t := by
    have h := ((hasDerivAt_id t).pow 2).div_const (σ ^ 4)
    convert h.const_add 1 using 1
    simp
  have hsq := hin.sqrt hpos.ne'
  have hX : HasDerivAt (X σ X0) (X0 * (2 * t / σ ^ 4 / (2 * sqrt (1 + t ^ 2 / σ ^ 4)))) t := by
    unfold X J
    exact hsq.const_mul X0
  convert hX using 1
  unfold v X J
  have hsqrt : sqrt (1 + t ^ 2 / σ ^ 4) ^ 2 = 1 + t ^ 2 / σ ^ 4 := sq_sqrt hpos.le
  have hne : sqrt (1 + t ^ 2 / σ ^ 4) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hden : σ ^ 4 + t ^ 2 = σ ^ 4 * sqrt (1 + t ^ 2 / σ ^ 4) ^ 2 := by
    rw [hsqrt]
    field_simp
  rw [hden]
  field_simp

/-- Transport der Dichte: rho(X(t),t) J(t) = rho(X0,0). -/
theorem density_transport (σ X0 t : ℝ) (hσ : 0 < σ) :
    rho σ (X σ X0 t) t * J σ t = rho σ X0 0 := by
  have hJ := J_pos σ t
  have hs0 : s σ 0 = σ := by
    rw [s_eq_sigma_J σ 0 hσ]
    unfold J
    simp
  unfold rho
  rw [hs0, s_eq_sigma_J σ t hσ]
  unfold X
  have hexp : -(X0 * J σ t) ^ 2 / (σ * J σ t) ^ 2 = -X0 ^ 2 / σ ^ 2 := by
    field_simp
  rw [hexp]
  field_simp

end

end GausspaketBahn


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
