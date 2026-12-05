import Lean
import Mathlib
/-
Beweis: Feldimpuls, Legendre-Transformation und Oszillatorsumme des Skalarfelds
Kapitel: 4
Baut auf: keine
Aussage: Für die Lagrange-Dichte L = (Phi_t^2 - |grad Phi|^2 - m^2 Phi^2)/2 ist der kanonische Impuls pi = Phi_t, die Legendre-Dichte pi Phi_t - L ist (pi^2 + |grad Phi|^2 + m^2 Phi^2)/2, die kovariante Dichte in Signatur (-,+,+,+) reduziert sich auf dieselbe Lagrange-Dichte, und sind die Modenfunktionen orthonormal mit Gradienten-Gram-Matrix |k_a|^2 delta_ab, so wird der Hamiltonian der endlichen Modenentwicklung exakt zur Oszillatorsumme (1/2) Summe (p_a^2 + omega_a^2 q_a^2) mit omega_a^2 = |k_a|^2 + m^2.
-/



namespace FeldLegendre

open MeasureTheory

noncomputable section

/-- Lagrange-Dichte des flachen Modells; g ist der räumliche Gradient. -/
def lagrangeDichte (m phi v : ℝ) (g : Fin 3 → ℝ) : ℝ :=
  (v^2 - ∑ j, (g j)^2 - m^2*phi^2)/2

/-- Der kanonische Feldimpuls ist die Ableitung nach der Zeitableitung: pi = Phi_t. -/
theorem kanonischer_impuls (m phi v : ℝ) (g : Fin 3 → ℝ) :
    HasDerivAt (fun w => lagrangeDichte m phi w g) v v := by
  have h := (((hasDerivAt_id v).pow 2).sub_const (∑ j, (g j)^2 + m^2*phi^2)).div_const 2
  convert h using 1
  · funext w; simp [lagrangeDichte]; ring
  · simp

/-- Legendre-Dichte: pi Phi_t - L mit pi = Phi_t. -/
theorem legendre_dichte (m phi v : ℝ) (g : Fin 3 → ℝ) :
    v*v - lagrangeDichte m phi v g = (v^2 + ∑ j, (g j)^2 + m^2*phi^2)/2 := by
  unfold lagrangeDichte; ring

/-- Diagonale Minkowski-Metrik in Signatur (-,+,+,+). -/
def eta (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1

/-- Die kovariante Dichte -(1/2) eta^{mu nu} d_mu Phi d_nu Phi - (1/2) m^2 Phi^2
ist auf dem flachen Hintergrund die Lagrange-Dichte des Modells; der
Zeitbeitrag erhält wegen eta^{00} = -1 das Vorzeichen +. -/
theorem kovariante_dichte (m phi : ℝ) (d : Fin 4 → ℝ) :
    -(∑ μ, eta μ * (d μ)^2)/2 - m^2*phi^2/2 =
      lagrangeDichte m phi (d 0) (fun j => d j.succ) := by
  simp [Fin.sum_univ_succ, eta, lagrangeDichte]
  ring

/-- Bilinearität des Integrals endlicher Modensummen. -/
theorem integral_bilinear {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (c d : ι → ℝ) (f h : ι → X → ℝ)
    (hi : ∀ a b, Integrable (fun x => f a x * h b x) μ) :
    ∫ x, (∑ a, c a * f a x) * (∑ b, d b * h b x) ∂μ =
      ∑ a, ∑ b, c a * d b * ∫ x, f a x * h b x ∂μ := by
  have hrw : (fun x => (∑ a, c a * f a x) * (∑ b, d b * h b x)) =
      fun x => ∑ a, ∑ b, c a * d b * (f a x * h b x) := by
    funext x
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hrw, integral_finsetSum]
  · apply Finset.sum_congr rfl; intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl; intro b _
      rw [integral_const_mul]
    · intro b _
      exact (hi a b).const_mul _
  · intro a _
    exact integrable_finsetSum _ (fun b _ => (hi a b).const_mul _)

/-- Feldhamiltonian der endlichen Modenentwicklung als Integral über die
Legendre-Dichte mit pi = Summe p_a e_a, Phi = Summe q_a e_a und
grad Phi = Summe q_a grad e_a. -/
def feldHamilton {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (m : ℝ) (e : ι → X → ℝ) (ge : ι → X → Fin 3 → ℝ)
    (q p : ι → ℝ) : ℝ :=
  (∫ x, (∑ a, p a * e a x) * (∑ b, p b * e b x) ∂μ +
    ∑ j, ∫ x, (∑ a, q a * ge a x j) * (∑ b, q b * ge b x j) ∂μ +
    m^2 * ∫ x, (∑ a, q a * e a x) * (∑ b, q b * e b x) ∂μ)/2

/-- Orthonormalität und Laplace-Eigenwerte machen den Feldhamiltonian zur
Summe unabhängiger Oszillatoren. -/
theorem oszillatorsumme {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (m : ℝ) (e : ι → X → ℝ) (ge : ι → X → Fin 3 → ℝ)
    (k2 : ι → ℝ) (q p : ι → ℝ)
    (hie : ∀ a b, Integrable (fun x => e a x * e b x) μ)
    (hig : ∀ a b j, Integrable (fun x => ge a x j * ge b x j) μ)
    (hortho : ∀ a b, ∫ x, e a x * e b x ∂μ = if a = b then 1 else 0)
    (hgrad : ∀ a b, ∑ j, ∫ x, ge a x j * ge b x j ∂μ = if a = b then k2 a else 0) :
    feldHamilton μ m e ge q p = ∑ a, ((p a)^2 + (k2 a + m^2)*(q a)^2)/2 := by
  unfold feldHamilton
  rw [integral_bilinear μ p p e e hie, integral_bilinear μ q q e e hie]
  have hg : ∑ j, ∫ x, (∑ a, q a * ge a x j) * (∑ b, q b * ge b x j) ∂μ =
      ∑ a, ∑ b, q a * q b * (∑ j, ∫ x, ge a x j * ge b x j ∂μ) := by
    have h1 : ∀ j, ∫ x, (∑ a, q a * ge a x j) * (∑ b, q b * ge b x j) ∂μ =
        ∑ a, ∑ b, q a * q b * ∫ x, ge a x j * ge b x j ∂μ := fun j =>
      integral_bilinear μ q q (fun a x => ge a x j) (fun a x => ge a x j) (fun a b => hig a b j)
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  rw [hg]
  simp_rw [hortho, hgrad]
  simp [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  ring

end

end FeldLegendre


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
