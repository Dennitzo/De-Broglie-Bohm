import Lean
import Mathlib
/-
Beweis: Metrische Variation des Materie-Hamiltonians
Kapitel: 23
Baut auf: GeometrieFeld/ADM/MaterieLegendre; Funktional/Geometriefuehrung/SupermetrikVariation
Aussage: Sind entlang einer Deformation mit Richtung u_{rs} die inversen Metrikkomponenten h^{kl}(t) und s(t) = sqrt h differenzierbar mit delta h^{kl} = -h^{kr} h^{ls} u_{rs} und delta s = (1/2) s Spur(u), Spur(u) = h^{rs} u_{rs}, s ungleich 0, und sind Lapse N, Impuls pi_Phi, Gradient d_k Phi, Potentialwert U und Shiftanteil c fest, so gilt delta(pi_Phi^2/s) = -pi_Phi^2 Spur(u)/(2s), und H^[m] = N[pi_Phi^2/(2s) + (s/2) h^{kl} d_kPhi d_lPhi + s U] + c hat die Ableitung -delta H^[m] = N[pi_Phi^2 Spur(u)/(4s) - (s/4) Spur(u) h^{kl} d_kPhi d_lPhi + (s/2) W - (s/2) Spur(u) U] mit W = h^{kr} h^{ls} u_{rs} d_kPhi d_lPhi; das ist die gedruckte Formel kontrahiert mit u_{ij}, insbesondere geht das Potential isotrop (proportional zu h^{ij}) mit negativem Vorzeichen ein.
-/



namespace MaterieMetrikVariation

open Finset

noncomputable section

def M (hi : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ r, ∑ s, hi a r * hi b s * u r s

def spur (hi : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ r, ∑ s, hi r s * u r s

/-- Gradientenquadrat h^{kl} d_kPhi d_lPhi. -/
def grad (hi : Fin 3 → Fin 3 → ℝ) (dphi : Fin 3 → ℝ) : ℝ :=
  ∑ k, ∑ l, hi k l * dphi k * dphi l

def Hm (N p U c : ℝ) (hi : Fin 3 → Fin 3 → ℝ) (sh : ℝ) (dphi : Fin 3 → ℝ) : ℝ :=
  N * (p ^ 2 / (2 * sh) + sh / 2 * grad hi dphi + sh * U) + c

theorem grad_variation (hi : Fin 3 → Fin 3 → ℝ → ℝ) (u : Fin 3 → Fin 3 → ℝ)
    (dphi : Fin 3 → ℝ) (t : ℝ)
    (hrule : ∀ a b, HasDerivAt (hi a b) (-M (fun x y => hi x y t) u a b) t) :
    HasDerivAt (fun τ => grad (fun x y => hi x y τ) dphi)
      (-grad (M (fun x y => hi x y t) u) dphi) t := by
  unfold grad
  have h : HasDerivAt (fun τ => ∑ k, ∑ l, hi k l τ * dphi k * dphi l)
      (∑ k, ∑ l, -M (fun x y => hi x y t) u k l * dphi k * dphi l) t := by
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro l _
    exact ((hrule k l).mul_const (dphi k)).mul_const (dphi l)
  convert h using 1
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem inv_sqrt_variation (sh : ℝ → ℝ) (p tr t : ℝ) (hs : sh t ≠ 0)
    (hsrule : HasDerivAt sh (sh t * tr / 2) t) :
    HasDerivAt (fun τ => p ^ 2 / sh τ) (-(p ^ 2 * tr / (2 * sh t))) t := by
  have h := (hasDerivAt_const t (p ^ 2)).div hsrule hs
  convert h using 1
  field_simp
  ring

/-- Die metrische Variation des Materieteils. -/
theorem matter_variation (hi : Fin 3 → Fin 3 → ℝ → ℝ) (sh : ℝ → ℝ) (u : Fin 3 → Fin 3 → ℝ)
    (dphi : Fin 3 → ℝ) (N p U c t : ℝ) (hs : sh t ≠ 0)
    (hrule : ∀ a b, HasDerivAt (hi a b) (-M (fun x y => hi x y t) u a b) t)
    (hsrule : HasDerivAt sh (sh t * spur (fun x y => hi x y t) u / 2) t) :
    HasDerivAt (fun τ => -Hm N p U c (fun x y => hi x y τ) (sh τ) dphi)
      (N * (p ^ 2 * spur (fun x y => hi x y t) u / (4 * sh t)
        - sh t / 4 * spur (fun x y => hi x y t) u * grad (fun x y => hi x y t) dphi
        + sh t / 2 * grad (M (fun x y => hi x y t) u) dphi
        - sh t / 2 * spur (fun x y => hi x y t) u * U)) t := by
  have hg := grad_variation hi u dphi t hrule
  have h1 := ((hasDerivAt_const t (p ^ 2)).div (hsrule.const_mul 2) (mul_ne_zero two_ne_zero hs))
  have h2 := (hsrule.div_const 2).mul hg
  have h3 := hsrule.mul_const U
  have hall := ((((h1.add h2).add h3).const_mul N).add_const c).neg
  unfold Hm
  convert hall using 1
  simp only [Pi.add_apply]
  field_simp
  ring

end

end MaterieMetrikVariation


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
