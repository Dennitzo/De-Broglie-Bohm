import Lean
import Mathlib
/-
Beweis: Ableitungen der Polardarstellung
Kapitel: 2
Baut auf: Basis/PolarDerivationKernel
Aussage: Für psi = R exp(i S/hbar) mit differenzierbaren reellen R und S gilt in jeder Koordinatenrichtung d psi = (dR + (i/hbar) R dS) exp(i S/hbar) und d^2 psi = (d^2R + (2i/hbar) dR dS + (i/hbar) R d^2S - R (dS)^2/hbar^2) exp(i S/hbar); die Summe über die Richtungen ergibt die Formel für den Laplace-Operator aus Abschnitt 2.1.
-/



namespace PolarAbleitungen

open Complex

noncomputable section

/-- Die Polardarstellung entlang einer Koordinatenrichtung. -/
def psi (hbar : ℝ) (R S : ℝ → ℝ) (x : ℝ) : ℂ :=
  (R x : ℂ) * cexp (I * (S x : ℂ) / (hbar : ℂ))

/-- Ableitung des Phasenfaktors exp(i S/hbar). -/
theorem phase_hasDerivAt (hbar : ℝ) (S : ℝ → ℝ) (x dS : ℝ)
    (hS : HasDerivAt S dS x) :
    HasDerivAt (fun y => cexp (I * (S y : ℂ) / (hbar : ℂ)))
      (I / (hbar : ℂ) * (dS : ℂ) * cexp (I * (S x : ℂ) / (hbar : ℂ))) x := by
  have h1 : HasDerivAt (fun y => (S y : ℂ)) (dS : ℂ) x := hS.ofReal_comp
  have h2 : HasDerivAt (fun y => I * (S y : ℂ) / (hbar : ℂ)) (I * (dS : ℂ) / (hbar : ℂ)) x :=
    (h1.const_mul I).div_const (hbar : ℂ)
  convert h2.cexp using 1
  ring

/-- Erste Ableitung: d psi = (dR + (i/hbar) R dS) exp(i S/hbar). -/
theorem psi_hasDerivAt (hbar : ℝ) (R S : ℝ → ℝ) (x dR dS : ℝ)
    (hR : HasDerivAt R dR x) (hS : HasDerivAt S dS x) :
    HasDerivAt (psi hbar R S)
      (((dR : ℂ) + I / (hbar : ℂ) * (R x : ℂ) * (dS : ℂ)) *
        cexp (I * (S x : ℂ) / (hbar : ℂ))) x := by
  have hR' : HasDerivAt (fun y => (R y : ℂ)) (dR : ℂ) x := hR.ofReal_comp
  have hP := phase_hasDerivAt hbar S x dS hS
  have h := hR'.mul hP
  unfold psi
  convert h using 1
  ring

/-- Zweite Ableitung in einer Koordinatenrichtung. Die Ableitungsfunktionen dR, dS
werden als Funktionen mit eigenen Ableitungen d2R, d2S am Punkt x vorausgesetzt. -/
theorem psi_second_hasDerivAt (hbar : ℝ) (R S dR dS : ℝ → ℝ) (x d2R d2S : ℝ)
    (hR : HasDerivAt R (dR x) x) (hS : HasDerivAt S (dS x) x)
    (hdR : HasDerivAt dR d2R x) (hdS : HasDerivAt dS d2S x) :
    HasDerivAt
      (fun y => ((dR y : ℂ) + I / (hbar : ℂ) * (R y : ℂ) * (dS y : ℂ)) *
        cexp (I * (S y : ℂ) / (hbar : ℂ)))
      (((d2R : ℂ) + 2 * I / (hbar : ℂ) * (dR x : ℂ) * (dS x : ℂ)
          + I / (hbar : ℂ) * (R x : ℂ) * (d2S : ℂ)
          - (R x : ℂ) * (dS x : ℂ) ^ 2 / (hbar : ℂ) ^ 2) *
        cexp (I * (S x : ℂ) / (hbar : ℂ))) x := by
  have hR' : HasDerivAt (fun y => (R y : ℂ)) (dR x : ℂ) x := hR.ofReal_comp
  have hdR' : HasDerivAt (fun y => (dR y : ℂ)) (d2R : ℂ) x := hdR.ofReal_comp
  have hdS' : HasDerivAt (fun y => (dS y : ℂ)) (d2S : ℂ) x := hdS.ofReal_comp
  have hA : HasDerivAt (fun y => (dR y : ℂ) + I / (hbar : ℂ) * (R y : ℂ) * (dS y : ℂ))
      ((d2R : ℂ) + I / (hbar : ℂ) * ((dR x : ℂ) * (dS x : ℂ) + (R x : ℂ) * (d2S : ℂ))) x := by
    have hprod := (hR'.mul hdS').const_mul (I / (hbar : ℂ))
    convert hdR'.add hprod using 1
    · funext y
      ring
  have hP := phase_hasDerivAt hbar S x (dS x) hS
  convert hA.mul hP using 1
  by_cases hh : (hbar : ℂ) = 0
  · simp [hh]
  · field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- Summe über n Koordinatenrichtungen: aus den Richtungsformeln folgt die
Laplace-Formel mit Delta R, grad R · grad S, Delta S und |grad S|^2. -/
theorem laplace_sum {n : ℕ} (hbar : ℝ) (e : ℂ) (R : ℝ) (g s : Fin n → ℝ)
    (h2 k2 : Fin n → ℝ) (d2psi : Fin n → ℂ)
    (hdir : ∀ i, d2psi i = ((h2 i : ℂ) + 2 * I / (hbar : ℂ) * (g i : ℂ) * (s i : ℂ)
          + I / (hbar : ℂ) * (R : ℂ) * (k2 i : ℂ)
          - (R : ℂ) * (s i : ℂ) ^ 2 / (hbar : ℂ) ^ 2) * e) :
    ∑ i, d2psi i =
      ((((∑ i, h2 i : ℝ)) : ℂ) + 2 * I / (hbar : ℂ) * (((∑ i, g i * s i : ℝ)) : ℂ)
        + I / (hbar : ℂ) * (R : ℂ) * (((∑ i, k2 i : ℝ)) : ℂ)
        - (R : ℂ) * (((∑ i, s i ^ 2 : ℝ)) : ℂ) / (hbar : ℂ) ^ 2) * e := by
  simp only [hdir]
  push_cast
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun i _ => by ring)

end

end PolarAbleitungen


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
