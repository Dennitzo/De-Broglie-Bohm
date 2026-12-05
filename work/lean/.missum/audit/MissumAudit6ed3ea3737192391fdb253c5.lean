import Lean
import Mathlib
/-
Beweis: Erste Funktionalableitung der DeWitt-Supermetrik
Kapitel: 23
Baut auf: Funktional/Geometriefuehrung/SupermetrikReduktion
Aussage: Sind entlang einer Deformation mit symmetrischer Richtung u_{rs} die inversen Metrikkomponenten h^{ik}(t) und s(t) = sqrt h differenzierbar mit den Regeln delta h^{ik} = -h^{ir} h^{ks} u_{rs} und delta s = (1/2) s Spur(u), Spur(u) = h^{rs} u_{rs}, und ist s ungleich 0, so hat G^{ijkl} = (h^{ik} h^{jl} + h^{il} h^{jk} - h^{ij} h^{kl})/(2s) die Ableitung delta G^{ijkl} = -(1/(2s))[(h^{ir} h^{ks} h^{jl} + h^{ik} h^{jr} h^{ls} + h^{ir} h^{ls} h^{jk} + h^{il} h^{jr} h^{ks}) - (h^{ir} h^{js} h^{kl} + h^{ij} h^{kr} h^{ls})] u_{rs} - (Spur(u)/2) G^{ijkl}; ferner folgt die Regel delta h^{ik} = -h^{ir} h^{ks} u_{rs} aus h h^(-1) = 1 für differenzierbare Matrixkurven.
-/



namespace SupermetrikVariation

open Finset

noncomputable section

/-- Kontraktion M^{ab} = h^{ar} h^{bs} u_{rs}. -/
def M (hi : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ r, ∑ s, hi a r * hi b s * u r s

def spur (hi : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ r, ∑ s, hi r s * u r s

def G (hi : Fin 3 → Fin 3 → ℝ) (sh : ℝ) (i j k l : Fin 3) : ℝ :=
  (hi i k * hi j l + hi i l * hi j k - hi i j * hi k l) / (2 * sh)

/-- Die Richtungsableitung der Supermetrik in der gedruckten Form. -/
theorem supermetric_variation (hi : Fin 3 → Fin 3 → ℝ → ℝ) (sh : ℝ → ℝ)
    (u : Fin 3 → Fin 3 → ℝ) (t : ℝ) (hs : sh t ≠ 0)
    (hrule : ∀ a b, HasDerivAt (hi a b) (-M (fun x y => hi x y t) u a b) t)
    (hsrule : HasDerivAt sh (sh t * spur (fun x y => hi x y t) u / 2) t)
    (i j k l : Fin 3) :
    HasDerivAt (fun τ => G (fun x y => hi x y τ) (sh τ) i j k l)
      (-(1 / (2 * sh t)) *
          ((M (fun x y => hi x y t) u i k * hi j l t + hi i k t * M (fun x y => hi x y t) u j l
            + M (fun x y => hi x y t) u i l * hi j k t + hi i l t * M (fun x y => hi x y t) u j k)
          - (M (fun x y => hi x y t) u i j * hi k l t + hi i j t * M (fun x y => hi x y t) u k l))
        - spur (fun x y => hi x y t) u / 2 * G (fun x y => hi x y t) (sh t) i j k l) t := by
  have hnum := (((hrule i k).mul (hrule j l)).add ((hrule i l).mul (hrule j k))).sub
    ((hrule i j).mul (hrule k l))
  have hden := hsrule.const_mul 2
  have hq := hnum.div hden (mul_ne_zero two_ne_zero hs)
  unfold G
  convert hq using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

/-- Die Inversenregel: aus h(t) h^(-1)(t) = 1 folgt (h^(-1))' = -h^(-1) h' h^(-1). -/
theorem inverse_rule (h hinv : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (dh dhinv : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (hd : ∀ i j, HasDerivAt (fun τ => h τ i j) (dh i j) t)
    (hdi : ∀ i j, HasDerivAt (fun τ => hinv τ i j) (dhinv i j) t)
    (hprod : ∀ τ, h τ * hinv τ = 1) (hleft : hinv t * h t = 1) :
    dhinv = -(hinv t * dh * hinv t) := by
  have h0 : dh * hinv t + h t * dhinv = 0 := by
    ext i j
    have hsum : HasDerivAt (fun τ => ∑ k, h τ i k * hinv τ k j)
        (∑ k, (dh i k * hinv t k j + h t i k * dhinv k j)) t := by
      convert HasDerivAt.sum (u := Finset.univ) (fun k _ => (hd i k).mul (hdi k j)) using 1
      funext τ
      simp only [Finset.sum_apply, Pi.mul_apply]
    have hconst : HasDerivAt (fun τ => ∑ k, h τ i k * hinv τ k j) 0 t := by
      have e : (fun τ => ∑ k, h τ i k * hinv τ k j)
          = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
        funext τ
        rw [← hprod τ, Matrix.mul_apply]
      rw [e]
      exact hasDerivAt_const t _
    have hu := hsum.unique hconst
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, hu]
    rfl
  have h1 : hinv t * (dh * hinv t + h t * dhinv) = 0 := by rw [h0, mul_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hleft, one_mul] at h1
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h1

end

end SupermetrikVariation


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
