import Lean
import Mathlib
/-
Beweis: Erhaltung des Klein-Gordon-Stroms
Kapitel: 3
Baut auf: keine
Aussage: Ist psi zweimal differenzierbar entlang der vier Koordinatenlinien eines Punktes und erfüllt dort die Klein-Gordon-Gleichung Box psi = m^2 psi (Signatur (-,+,+,+), m reell ungleich 0), so hat der Strom j^mu = (i hbar/2m)(psi d^mu conj psi - conj psi d^mu psi) nach der Produktregel die Divergenz (i hbar/2m)(psi Box conj psi - conj psi Box psi), und diese verschwindet.
-/



namespace KleinGordonErhaltung

open Complex

/-- Diagonale Minkowski-Metrik in Signatur (-,+,+,+). -/
def eta (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1

/-- Komponente j^mu aus dem Wert psi und der Ableitung D = d_mu psi;
der Index wird mit eta gehoben. -/
noncomputable def current (hbar m : ℝ) (μ : Fin 4) (ψ D : ℂ) : ℂ :=
  I * hbar / (2 * m) * (eta μ) * (ψ * star D - star ψ * D)

/-- Produktregel entlang der Koordinatenlinie mu: f ist psi entlang der Linie,
g ist d_mu psi entlang der Linie, S ist d_mu d_mu psi im Punkt. -/
theorem current_hasDerivAt (hbar m : ℝ) (μ : Fin 4) (f g : ℝ → ℂ) (S : ℂ)
    (x : ℝ) (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g S x) :
    HasDerivAt (fun y => current hbar m μ (f y) (g y))
      (I * hbar / (2 * m) * (eta μ) * (f x * star S - star (f x) * S)) x := by
  have hgs : HasDerivAt (fun y => star (g y)) (star S) x := hg.star
  have hfs : HasDerivAt (fun y => star (f y)) (star (g x)) x := hf.star
  have h1 := hf.mul hgs
  have h2 := hfs.mul hg
  have h3 := (h1.sub h2).const_mul (I * hbar / (2 * m) * (eta μ))
  convert h3 using 1
  ring

/-- Die Divergenz der Klein-Gordon-Stromes verschwindet: die Summe der vier
Linienableitungen ist null, sobald Box psi = m^2 psi im Punkt gilt. -/
theorem divergence_zero (hbar m : ℝ) (ψ0 : ℂ) (S : Fin 4 → ℂ)
    (hKG : ∑ μ, (eta μ : ℂ) * S μ = (m : ℂ) ^ 2 * ψ0) :
    ∑ μ, I * hbar / (2 * m) * (eta μ) * (ψ0 * star (S μ) - star ψ0 * S μ) = 0 := by
  have hsplit : ∑ μ, I * hbar / (2 * m) * (eta μ) * (ψ0 * star (S μ) - star ψ0 * S μ)
      = I * hbar / (2 * m) *
          (ψ0 * star (∑ μ, (eta μ : ℂ) * S μ) - star ψ0 * ∑ μ, (eta μ : ℂ) * S μ) := by
    simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_four]
    ring
  rw [hsplit, hKG]
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Zusammengefasst: Linienableitungen des Stroms existieren und summieren sich zu null. -/
theorem kleinGordon_current_conserved (hbar m : ℝ) (f g : Fin 4 → ℝ → ℂ) (S : Fin 4 → ℂ)
    (ψ0 : ℂ) (hpt : ∀ μ, f μ 0 = ψ0)
    (hf : ∀ μ, HasDerivAt (f μ) (g μ 0) 0) (hg : ∀ μ, HasDerivAt (g μ) (S μ) 0)
    (hKG : ∑ μ, (eta μ : ℂ) * S μ = (m : ℂ) ^ 2 * ψ0) :
    (∀ μ, HasDerivAt (fun y => current hbar m μ (f μ y) (g μ y))
      (I * hbar / (2 * m) * (eta μ) * (ψ0 * star (S μ) - star ψ0 * S μ)) 0) ∧
    ∑ μ, I * hbar / (2 * m) * (eta μ) * (ψ0 * star (S μ) - star ψ0 * S μ) = 0 := by
  refine ⟨fun μ => ?_, divergence_zero hbar m ψ0 S hKG⟩
  have h := current_hasDerivAt hbar m μ (f μ) (g μ) (S μ) 0 (hf μ) (hg μ)
  rw [hpt μ] at h
  exact h

end KleinGordonErhaltung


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
