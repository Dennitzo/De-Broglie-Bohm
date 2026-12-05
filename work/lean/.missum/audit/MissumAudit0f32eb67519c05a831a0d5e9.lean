import Lean
import Mathlib
/-
Beweis: Äquivarianzkontrolle der Gaußfamilie: Ähnlichkeitsvariable entlang der Führung
Kapitel: 19
Baut auf: GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung; Funktional/Modenturm/GaussFamilieSkalierung
Aussage: Für die Phase S(q,t) = c-Punkt (q - c) + (sigma-Punkt/(2 sigma))(q - c)^2 + f(t) einer Gaußmode mit Zentrum c(t) und Breite sigma(t) ungleich 0 ist d_q S = c-Punkt + (sigma-Punkt/sigma)(q - c); entlang der Führung q-Punkt = d_q S ist die Ähnlichkeitsvariable (q - c)/sigma konstant, bei fester Breite also q - c selbst, während q - c bei mitlaufender Breite im Allgemeinen nicht erhalten ist.
-/



noncomputable section

namespace Aehnlichkeit

/-- Impulsfeld der Gaussphase: die q-Ableitung von
`c' (q - c) + sigma'/(2 sigma) (q - c)^2 + f`. -/
theorem phase_gradient (c c' σ σ' f q : ℝ) :
    HasDerivAt (fun x => c' * (x - c) + σ' / (2 * σ) * (x - c) ^ 2 + f)
      (c' + σ' / σ * (q - c)) q := by
  have h := ((((hasDerivAt_id q).sub_const c).const_mul c').add
    ((((hasDerivAt_id q).sub_const c).pow 2).const_mul (σ' / (2 * σ)))).add_const f
  convert h using 1
  simp only [id]
  push_cast
  ring

/-- Entlang der Fuehrung `q' = c' + (sigma'/sigma)(q - c)` verschwindet die Ableitung der
Aehnlichkeitsvariable `(q - c)/sigma`. -/
theorem aehnlichkeit_ableitung (q c σ : ℝ → ℝ) (q' c' σ' t : ℝ) (hq : HasDerivAt q q' t)
    (hc : HasDerivAt c c' t) (hσ : HasDerivAt σ σ' t) (hσ0 : σ t ≠ 0)
    (hfuehr : q' = c' + σ' / σ t * (q t - c t)) :
    HasDerivAt (fun s => (q s - c s) / σ s) 0 t := by
  have h := (hq.sub hc).div hσ hσ0
  convert h using 1
  rw [hfuehr]
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Konstanz der Aehnlichkeitsvariable auf einem Zeitintervall. -/
theorem aehnlichkeit_konstant (q c σ q' c' σ' : ℝ → ℝ) (a b : ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hc : ∀ t, HasDerivAt c (c' t) t)
    (hσ : ∀ t, HasDerivAt σ (σ' t) t) (hσ0 : ∀ t, σ t ≠ 0)
    (hfuehr : ∀ t, q' t = c' t + σ' t / σ t * (q t - c t)) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, (q s - c s) / σ s = (q t - c t) / σ t := by
  intro s hs t ht
  have hd : ∀ x, HasDerivAt (fun s => (q s - c s) / σ s) 0 x := fun x =>
    aehnlichkeit_ableitung q c σ (q' x) (c' x) (σ' x) x (hq x) (hc x) (hσ x) (hσ0 x) (hfuehr x)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hd x).deriv) hs ht

/-- Ungequetschte Familie (feste Breite): dann ist `q - c` selbst entlang der Fuehrung
konstant. -/
theorem fest_breite (q c q' c' : ℝ → ℝ) (a b : ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hc : ∀ t, HasDerivAt c (c' t) t)
    (hfuehr : ∀ t, q' t = c' t) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, q s - c s = q t - c t := by
  intro s hs t ht
  have hd : ∀ x, HasDerivAt (fun s => q s - c s) 0 x := by
    intro x
    have h := (hq x).sub (hc x)
    rw [hfuehr x, sub_self] at h
    exact h
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hd x).deriv) hs ht

/-- Bei mitlaufender Breite ist `q - c` nicht erhalten: Gegenbeispiel `c = 0`,
`sigma = e^t`, `q = e^t`; die Fuehrung `q' = (sigma'/sigma) q` ist erfuellt, aber
`q - c` waechst. -/
theorem gequetscht_gegenbeispiel :
    (∀ t : ℝ, Real.exp t = 0 + Real.exp t / Real.exp t * (Real.exp t - 0)) ∧
      Real.exp 1 - 0 ≠ Real.exp 0 - 0 := by
  constructor
  · intro t
    field_simp
    ring
  · simp only [sub_zero, Real.exp_zero]
    have h : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr one_pos
    rw [Real.exp_zero] at h
    exact h.ne'

end Aehnlichkeit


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
