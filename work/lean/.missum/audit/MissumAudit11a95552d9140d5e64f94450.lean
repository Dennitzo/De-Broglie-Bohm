import Lean
import Mathlib
/-
Beweis: Legendre-Kontrolle, Maßdichte und Maßterm des homogenen Kandidaten mit endlich vielen Materiemoden
Kapitel: 19
Baut auf: Funktional/Geometriefuehrung/SupermetrikReduktion; GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung
Aussage: Für L_K = e^{3 alpha}/(2 beta N)(-alpha-Punkt^2 + sum_r q-Punkt_r^2) - N e^{3 alpha} U mit beta, N ungleich 0 sind p_alpha = -e^{3 alpha} alpha-Punkt/(beta N) und p_r = e^{3 alpha} q-Punkt_r/(beta N) die Ableitungen von L_K, und p_alpha alpha-Punkt + sum_r p_r q-Punkt_r - L_K = N C_K mit C_K = (beta e^{-3 alpha}/2)(-p_alpha^2 + sum_r p_r^2) + e^{3 alpha} U für jede Modenzahl n; die Konfigurationsmetrik beta^{-1} e^{3 alpha} diag(-1, 1, ..., 1) der Ordnung n+1 hat die Determinante -(e^{3 alpha}/beta)^{n+1}, die Maßdichte mu = (e^{3 alpha}/beta)^{(n+1)/2} hat d_alpha log mu = 3(n+1)/2, und der Driftkoeffizient von (1/mu) d_alpha(mu M^{alpha alpha} d_alpha) mit M^{alpha alpha} = -beta e^{-3 alpha} ist M^{alpha alpha} gamma_K mit gamma_K = 3(n-1)/2.
-/



noncomputable section

open Real

namespace HomogenerKandidat

variable {n : ℕ}

def lagrange (β N E3 U v : ℝ) (qd : Fin n → ℝ) : ℝ :=
  E3 / (2 * β * N) * (-v ^ 2 + ∑ r, qd r ^ 2) - N * E3 * U

def constraint (β E3 U pα : ℝ) (p : Fin n → ℝ) : ℝ :=
  β * E3⁻¹ / 2 * (-pα ^ 2 + ∑ r, p r ^ 2) + E3 * U

/-- Die Impulse sind die Geschwindigkeitsableitungen der Lagrangefunktion. -/
theorem impulse (β N E3 v w : ℝ) :
    HasDerivAt (fun x => E3 / (2 * β * N) * (-x ^ 2 + w)) (-(E3 * v) / (β * N)) v := by
  have h := (((hasDerivAt_pow 2 v).neg).add_const w).const_mul (E3 / (2 * β * N))
  convert h using 1
  push_cast
  field_simp
  ring

/-- Legendre-Kontrolle fuer beliebige Modenzahl: Rest exakt null. -/
theorem legendre (β N E3 U v : ℝ) (qd : Fin n → ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) (hE : E3 ≠ 0) :
    (-(E3 * v) / (β * N)) * v + ∑ r, (E3 * qd r / (β * N)) * qd r - lagrange β N E3 U v qd
      = N * constraint β E3 U (-(E3 * v) / (β * N)) (fun r => E3 * qd r / (β * N)) := by
  unfold lagrange constraint
  have h1 : ∑ r, (E3 * qd r / (β * N)) * qd r = E3 / (β * N) * ∑ r, qd r ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h2 : ∑ r, (E3 * qd r / (β * N)) ^ 2 = (E3 / (β * N)) ^ 2 * ∑ r, qd r ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h1, h2]
  field_simp
  ring

/-- Determinante der Konfigurationsmetrik `c diag(-1, 1, ..., 1)`. -/
theorem metrik_det (c : ℝ) (n : ℕ) :
    (Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then -c else c)).det = -c ^ (n + 1) := by
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]
  ring

/-- Massdichte `mu = sqrt |det M| = (e^{3 alpha}/beta)^{(n+1)/2}`. -/
theorem massdichte (c : ℝ) (hc : 0 < c) (n : ℕ) :
    sqrt |(Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then -c else c)).det|
      = c ^ (((n : ℝ) + 1) / 2) := by
  rw [metrik_det, abs_neg, abs_of_pos (pow_pos hc _), sqrt_eq_rpow, ← rpow_natCast,
    ← rpow_mul hc.le]
  congr 1
  push_cast
  ring

/-- Logarithmische Ableitung: `d_alpha log (e^{3 alpha}/beta)^{(n+1)/2} = 3(n+1)/2`. -/
theorem log_ableitung (β α : ℝ) (hβ : 0 < β) (n : ℕ) :
    HasDerivAt (fun a => log ((exp (3 * a) / β) ^ (((n : ℝ) + 1) / 2)))
      (3 * ((n : ℝ) + 1) / 2) α := by
  have hfun : (fun a => log ((exp (3 * a) / β) ^ (((n : ℝ) + 1) / 2)))
      = fun a => ((n : ℝ) + 1) / 2 * (3 * a - log β) := by
    funext a
    rw [log_rpow (div_pos (exp_pos _) hβ), log_div (exp_pos _).ne' hβ.ne', log_exp]
  rw [hfun]
  have h := (((hasDerivAt_id α).const_mul 3).sub_const (log β)).const_mul (((n : ℝ) + 1) / 2)
  convert h using 1
  simp only [id]
  ring

/-- Drift des Laplace-Beltrami-Operators: `(mu M)' / mu = M (d log mu - 3)` mit
`M = -beta e^{-3 alpha}`, also Massterm `gamma_K = 3(n+1)/2 - 3 = 3(n-1)/2`. -/
theorem massterm (β α : ℝ) (n : ℕ) :
    HasDerivAt (fun a => exp (((n : ℝ) + 1) / 2 * (3 * a - log β)) * (-β * exp (-3 * a)))
      (exp (((n : ℝ) + 1) / 2 * (3 * α - log β)) * ((-β * exp (-3 * α)) * (3 * ((n : ℝ) - 1) / 2)))
      α := by
  have h1 := ((((hasDerivAt_id α).const_mul 3).sub_const (log β)).const_mul (((n : ℝ) + 1) / 2)).exp
  have h2 := (((hasDerivAt_id α).const_mul (-3)).exp).const_mul (-β)
  have h := h1.mul h2
  convert h using 1
  simp only [id]
  ring

end HomogenerKandidat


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
