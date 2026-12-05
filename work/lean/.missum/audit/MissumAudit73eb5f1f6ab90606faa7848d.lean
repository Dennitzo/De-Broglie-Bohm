import Lean
import Mathlib
/-
Beweis: Quantenspannung und lokale Impulsbilanz in n Raumdimensionen
Kapitel: 2
Baut auf: Basis/Gleichgewicht/BellTransport
Aussage: Für R ungleich 0 mit symmetrischen zweiten und dritten Ableitungen gilt für Pi_ij = (hbar^2/2m)[d_iR d_jR - R d_i d_jR] die Identität sum_j d_j Pi_ij = rho d_i Q mit rho = R^2 und Q = -(hbar^2/2m) Delta R/R; zusammen mit Kontinuitätsgleichung und Bewegungsgleichung m D_t v_i = -d_i(V+Q) folgt die lokale Bilanz d_t(m rho v_i) + sum_j d_j(m rho v_i v_j + Pi_ij) = -rho d_i V.
-/



namespace QuantenspannungImpulsbilanz

open Finset

variable {n : ℕ}

/-- Divergenz der Quantenspannung. Eingaben: R, g i = d_i R, H i j = d_i d_j R (symmetrisch),
T i j k = d_i d_j d_k R (symmetrisch in allen Paaren). -/
noncomputable def divPi (hbar m R : ℝ) (g : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  hbar ^ 2 / (2 * m) * ∑ j, (H j i * g j + g i * H j j - g j * H i j - R * T j i j)

/-- Gradient des Quantenpotentials d_i Q mit Q = -(hbar^2/2m) Delta R / R. -/
noncomputable def gradQ (hbar m R : ℝ) (g : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  -(hbar ^ 2 / (2 * m)) * ((∑ j, T i j j) / R - g i * (∑ j, H j j) / R ^ 2)

theorem stress_divergence (hbar m R : ℝ) (g : Fin n → ℝ) (H : Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (hR : R ≠ 0)
    (hH : ∀ i j, H i j = H j i) (hT : ∀ i j, T j i j = T i j j) (i : Fin n) :
    divPi hbar m R g H T i = R ^ 2 * gradQ hbar m R g H T i := by
  unfold divPi gradQ
  have hsum : ∑ j, (H j i * g j + g i * H j j - g j * H i j - R * T j i j)
      = g i * ∑ j, H j j - R * ∑ j, T i j j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hH j i, hT i j]
    ring
  rw [hsum]
  field_simp
  ring

/-- Lokale Impulsbilanz. Eingaben am Punkt: rho, d_t rho = rt, d_j rho = gr j,
v, d_t v_i = vt i, d_j v_i = Dv i j, d_i V = gV i, d_i Q = gQ i, Divergenz der Spannung dPi i.
Voraussetzungen: Kontinuität, Bewegungsgleichung und dPi = rho gQ. -/
theorem momentum_balance (m rho rt : ℝ) (gr v vt gV gQ dPi : Fin n → ℝ)
    (Dv : Fin n → Fin n → ℝ)
    (hcont : rt + ∑ j, (gr j * v j + rho * Dv j j) = 0)
    (hmot : ∀ i, m * (vt i + ∑ j, v j * Dv i j) = -(gV i + gQ i))
    (hstress : ∀ i, dPi i = rho * gQ i) (i : Fin n) :
    m * (rt * v i + rho * vt i)
      + ∑ j, m * ((gr j * v i * v j + rho * Dv i j * v j + rho * v i * Dv j j))
      + dPi i = -(rho * gV i) := by
  have hsplit : ∑ j, m * ((gr j * v i * v j + rho * Dv i j * v j + rho * v i * Dv j j))
      = m * v i * ∑ j, (gr j * v j + rho * Dv j j) + m * rho * ∑ j, v j * Dv i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hsplit, hstress i]
  have hc : ∑ j, (gr j * v j + rho * Dv j j) = -rt := by linarith
  rw [hc]
  have hm := hmot i
  linear_combination rho * hm

end QuantenspannungImpulsbilanz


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
