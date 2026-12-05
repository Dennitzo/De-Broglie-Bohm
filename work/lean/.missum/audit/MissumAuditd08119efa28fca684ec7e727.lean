import Lean
import Mathlib
/-
Beweis: Algebraischer Kern des verallgemeinerten Bohmschen Gleichungssystems
Kapitel: 22
Baut auf: NFelder/ExchangeBalanceCore; NFelder/GenericCurrent; Funktional/Gowdy/GowdyAlgebra
Aussage: Die Stromkontraktion verschwindet, die xi-Koeffizienten von Laplace- und Gradiententeil sind bestimmt, und die Dispersionsverschiebung hebt sich auf.
-/



/-!
Algebraischer Kern des verallgemeinerten Bohmschen Gleichungssystems (Publikation, Kapitel 22).

Formalisiert sind ausschliesslich die algebraischen Identitaeten, auf denen die Saetze 1 und 6
beruhen; Existenz-, Regularitaets- und Naturaussagen sind nicht Gegenstand dieser Datei.

* `current_contraction_vanishes`: Die Kontraktion einer symmetrischen reellen Matrix mit
  dem antisymmetrischen Ausdruck u_A w_B - w_A u_B verschwindet fuer jede endliche Indexmenge
  (Kern von Satz 1: der Realteil von conj(Psi) D^A D_A Psi ist reell bis auf die Divergenz).
* `xi_coeff_laplace`, `xi_coeff_gradient`: die beiden Koeffizientenidentitaeten der konformen
  Kopplung xi_D = (D-2)/(4(D-1)), mit denen sich der Reskalierungsrest gegen xi_D R aufhebt.
* `current_weight_balance`: Gewichtsbilanz der Stromdichte D - (D-2) - 2 = 0.
* `operator_weight_balance`: Gewichtsbilanz des Operators (D+2)/2 = (D-2)/2 + 2.
* `xi_minisuperspace`: xi_{n+1} * (9/4) n (n-1) = gamma_n^2 / 4 mit gamma_n = 3(n-1)/2.
* `dispersion_shift_cancels`: Aufhebung der Dispersionsverschiebung durch die konforme Kopplung.
-/

open BigOperators Finset

namespace GeneralizedBohmCore

/-- Kern von Satz 1: symmetrische Metrik gegen antisymmetrischen Stromausdruck. -/
theorem current_contraction_vanishes {I : Type} [Fintype I] (G : I → I → ℝ)
    (hG : ∀ a b, G a b = G b a) (u w : I → ℝ) :
    ∑ a : I, ∑ b : I, G a b * (u a * w b - w a * u b) = 0 := by
  have h : ∑ a : I, ∑ b : I, G a b * (u a * w b - w a * u b)
      = ∑ a : I, ∑ b : I, G a b * (u a * w b) - ∑ a : I, ∑ b : I, G a b * (w a * u b) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : ∑ a : I, ∑ b : I, G a b * (w a * u b) = ∑ a : I, ∑ b : I, G a b * (u a * w b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hG b a]
    ring
  rw [h, h2, sub_self]

/-- Konforme Kopplung: xi_D * 2(D-1) = (D-2)/2 (Koeffizient des Laplace-Terms von ln Omega). -/
theorem xi_coeff_laplace (D : ℝ) (hD : D ≠ 1) :
    (D - 2) / (4 * (D - 1)) * (2 * (D - 1)) = (D - 2) / 2 := by
  have h : D - 1 ≠ 0 := sub_ne_zero.mpr hD
  field_simp
  try ring

/-- Konforme Kopplung: xi_D * (D-2)(D-1) = (D-2)^2/4 (Koeffizient des Gradientenquadrats). -/
theorem xi_coeff_gradient (D : ℝ) (hD : D ≠ 1) :
    (D - 2) / (4 * (D - 1)) * ((D - 2) * (D - 1)) = (D - 2) ^ 2 / 4 := by
  have h : D - 1 ≠ 0 := sub_ne_zero.mpr hD
  field_simp
  try ring

/-- Gewichtsbilanz der Stromdichte unter G -> Omega^2 G, Psi -> Omega^{-(D-2)/2} Psi:
    sqrt|G| traegt Omega^D, R^2 traegt Omega^{-(D-2)}, G^{AB} traegt Omega^{-2}. -/
theorem current_weight_balance (D : ℝ) : D - (D - 2) - 2 = 0 := by ring

/-- Gewichtsbilanz des Operators: Omega^{-(D+2)/2} = Omega^{-2} * Omega^{-(D-2)/2}. -/
theorem operator_weight_balance (D : ℝ) : (D + 2) / 2 = (D - 2) / 2 + 2 := by ring

/-- Minisuperspace mit n Feldern (D = n+1): xi_{n+1} R_M = gamma_n^2/4 * beta e^{-3 alpha},
    hier als Identitaet der Koeffizienten, R_M = (9/4) n (n-1) beta e^{-3 alpha}. -/
theorem xi_minisuperspace (n : ℝ) (hn : n ≠ 0) :
    ((n + 1) - 2) / (4 * ((n + 1) - 1)) * (9 / 4 * n * (n - 1)) = (3 * (n - 1) / 2) ^ 2 / 4 := by
  have h1 : (n + 1) - 1 = n := by ring
  rw [h1]
  have h2 : (n + 1) - 2 = n - 1 := by ring
  rw [h2]
  have : (n - 1) / (4 * n) * (9 / 4 * n * (n - 1)) = 9 / 16 * (n - 1) ^ 2 * (n / n) := by ring
  rw [this, div_self hn]
  ring

/-- Aufhebung der Dispersionsverschiebung: Laplace-Beltrami-Ordnung liefert
    -omega^2 + k^2 - gamma^2/4, die konforme Kopplung addiert gamma^2/4. -/
theorem dispersion_shift_cancels (ω k2 γ : ℝ) :
    (-ω ^ 2 + k2 - γ ^ 2 / 4) + γ ^ 2 / 4 = -ω ^ 2 + k2 := by ring

end GeneralizedBohmCore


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
