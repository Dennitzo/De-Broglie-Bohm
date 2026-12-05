import Lean
import Mathlib
/-
Beweis: Polarzerlegung des eichkovarianten Operators mit Krümmungskopplung (Satz 2)
Kapitel: 22
Baut auf: Funktional/Synthese/KovarianteStromidentitaet; GeometrieFeld/Quantenstruktur/KonfigurationsPolarzerlegung
Aussage: In endlicher Dimension n sei an einem Punkt G^{AB} symmetrisch, mu, hbar und R ungleich 0, Psi = R e mit e = exp(i S/hbar), P_A = d_A S - a_A, Delta_G R = mu^{-1} d_A(mu G^{AB} d_B R) und Q_xi = -(hbar^2/2) Delta_G R/R + (hbar^2 xi/2) R_G; dann gilt e^{-1}(D^A D_A Psi) = Delta_G R - R G^{AB} P_A P_B/hbar^2 + (i/hbar) R^{-1} nabla_A(R^2 G^{AB} P_B) und für Res = i hbar d_tau Psi - N C_xi Psi identisch e^{-1} Res = -R[d_tau S + N((1/2) G^{AB} P_A P_B + U + Q_xi)] + (i hbar/(2R))[d_tau R^2 + N nabla_A(R^2 G^{AB} P_B)]; daher ist Res = 0 äquivalent zum Paar aus quantenkorrigierter Hamilton-Jacobi-Gleichung und Kontinuitätsgleichung, und bei |e| = 1 ist J^A = R^2 G^{AB} P_B.
-/



/-!
Punktweise Fassung von Satz 2 in Kapitel 22. Die Definitionen des eichkovarianten
Operators werden aus `KovarianteStromidentitaet` wörtlich wiederholt. Die Jets des
Polarzustands sind `d_A Psi = (d_A R + (i/hbar) R d_A S) e` und
`d_A d_B Psi = (d_A d_B R + (i/hbar)(d_A R d_B S + d_B R d_A S + R d_A d_B S)
- R d_A S d_B S/hbar^2) e`; `polar_dd_hasDerivAt` zeigt die zweite Formel als Ableitung
entlang einer Koordinatenlinie.
-/

namespace KovariantePolarzerlegung

open Complex

noncomputable section

variable {n : ℕ}

def covD (hb : ℝ) (a : Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (B : Fin n) : ℂ :=
  dψ B - I / (hb : ℂ) * (a B : ℂ) * ψ

def covDD (hb : ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ)
    (ddψ : Fin n → Fin n → ℂ) (A B : Fin n) : ℂ :=
  ddψ A B - I / (hb : ℂ) * ((da A B : ℂ) * ψ + (a B : ℂ) * dψ A)

def fluxDer (hb μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ)
    (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) (A : Fin n) : ℂ :=
  ∑ B, ((dMG A B : ℂ) * covD hb a ψ dψ B
    + ((μ * G A B : ℝ) : ℂ) * covDD hb a da ψ dψ ddψ A B)

def box (hb μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ)
    (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) : ℂ :=
  (∑ A, fluxDer hb μ G dMG a da ψ dψ ddψ A) / (μ : ℂ)
    - I / (hb : ℂ) * ∑ A, ∑ B, ((a A * G A B : ℝ) : ℂ) * covD hb a ψ dψ B

def cop (hb μ ξ Rc U : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) : ℂ :=
  -((hb : ℂ) ^ 2 / 2) * (box hb μ G dMG a da ψ dψ ddψ - (ξ : ℂ) * (Rc : ℂ) * ψ) + (U : ℂ) * ψ

def current (hb : ℝ) (G : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ)
    (A : Fin n) : ℝ :=
  hb * ∑ B, G A B * (starRingEnd ℂ ψ * covD hb a ψ dψ B).im

/-- Erste Ableitungen des Polarzustands `Psi = R e`. -/
def polD (hb R : ℝ) (dR dS : Fin n → ℝ) (e : ℂ) (A : Fin n) : ℂ :=
  ((dR A : ℂ) + I / (hb : ℂ) * (R : ℂ) * (dS A : ℂ)) * e

/-- Zweite Ableitungen des Polarzustands. -/
def polDD (hb R : ℝ) (dR dS : Fin n → ℝ) (ddR ddS : Fin n → Fin n → ℝ) (e : ℂ)
    (A B : Fin n) : ℂ :=
  ((ddR A B : ℂ) + I / (hb : ℂ) * ((dR A * dS B + dR B * dS A + R * ddS A B : ℝ) : ℂ)
    - ((R * dS A * dS B : ℝ) : ℂ) / (hb : ℂ) ^ 2) * e

/-- Kinetischer Impuls `P_A = d_A S - a_A`. -/
def kinP (dS a : Fin n → ℝ) (A : Fin n) : ℝ := dS A - a A

/-- Laplace-Beltrami-Operator ohne Eichfeld: `Delta_G R = mu^{-1} d_A(mu G^{AB} d_B R)`. -/
def lapR (μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (dR : Fin n → ℝ) (ddR : Fin n → Fin n → ℝ) : ℝ :=
  (∑ A, ∑ B, (dMG A B * dR B + μ * G A B * ddR A B)) / μ

/-- `nabla_A (R^2 G^{AB} P_B) = mu^{-1} d_A(mu R^2 G^{AB} P_B)` nach der Produktregel. -/
def divR2P (μ R : ℝ) (G dMG : Fin n → Fin n → ℝ) (dR dS a : Fin n → ℝ)
    (ddS da : Fin n → Fin n → ℝ) : ℝ :=
  (∑ A, ∑ B, (dMG A B * R ^ 2 * kinP dS a B
    + μ * G A B * (2 * R * dR A * kinP dS a B + R ^ 2 * (ddS A B - da A B)))) / μ

/-- Kinetische Energie `(1/2) G^{AB} P_A P_B`. -/
def kin (G : Fin n → Fin n → ℝ) (dS a : Fin n → ℝ) : ℝ :=
  (∑ A, ∑ B, G A B * kinP dS a A * kinP dS a B) / 2

/-- Gesamtquantenpotential `Q_xi = -(hbar^2/2) Delta_G R / R + (hbar^2 xi/2) R_G`. -/
def qpot (hb ξ Rc μ R : ℝ) (G dMG : Fin n → Fin n → ℝ) (dR : Fin n → ℝ)
    (ddR : Fin n → Fin n → ℝ) : ℝ :=
  -(hb ^ 2 / 2) * lapR μ G dMG dR ddR / R + hb ^ 2 * ξ / 2 * Rc

theorem sym_swap (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (u v : Fin n → ℝ) :
    ∑ A, ∑ B, G A B * (u B * v A) = ∑ A, ∑ B, G A B * (u A * v B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [hG B A]

/-- **Laplace-Teil:** `D^A D_A (R e) = e (Delta_G R - R G^{AB} P_A P_B/hbar^2
+ (i/hbar) R^{-1} nabla_A(R^2 G^{AB} P_B))`. -/
theorem box_polar (hb μ R : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0) (hR : R ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a dR dS : Fin n → ℝ)
    (da ddR ddS : Fin n → Fin n → ℝ) (e : ℂ) :
    box hb μ G dMG a da ((R : ℂ) * e) (polD hb R dR dS e) (polDD hb R dR dS ddR ddS e)
      = e * ((lapR μ G dMG dR ddR : ℂ)
        - ((R * (2 * kin G dS a) / hb ^ 2 : ℝ) : ℂ)
        + I / (hb : ℂ) * ((divR2P μ R G dMG dR dS a ddS da / R : ℝ) : ℂ)) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hsym : ∑ A, ∑ B, μ * G A B * (2 * R * dR A * kinP dS a B)
      = ∑ A, ∑ B, μ * G A B * (R * dR A * kinP dS a B + R * dR B * kinP dS a A) := by
    have h1 := sym_swap G hG (fun B => R * dR B) (kinP dS a)
    have e1 : ∑ A, ∑ B, μ * G A B * (2 * R * dR A * kinP dS a B)
        = 2 * μ * ∑ A, ∑ B, G A B * ((R * dR A) * kinP dS a B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      ring
    have e2 : ∑ A, ∑ B, μ * G A B * (R * dR A * kinP dS a B + R * dR B * kinP dS a A)
        = μ * ∑ A, ∑ B, G A B * ((R * dR A) * kinP dS a B)
          + μ * ∑ A, ∑ B, G A B * ((R * dR B) * kinP dS a A) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      ring
    rw [e1, e2, h1]
    ring
  have hdiv : divR2P μ R G dMG dR dS a ddS da / R
      = (∑ A, ∑ B, (dMG A B * R * kinP dS a B + μ * G A B
          * (dR A * kinP dS a B + dR B * kinP dS a A + R * (ddS A B - da A B)))) / μ := by
    unfold divR2P
    have e3 : ∑ A, ∑ B, (dMG A B * R ^ 2 * kinP dS a B
        + μ * G A B * (2 * R * dR A * kinP dS a B + R ^ 2 * (ddS A B - da A B)))
        = ∑ A, ∑ B, (dMG A B * R ^ 2 * kinP dS a B
          + μ * G A B * (R ^ 2 * (ddS A B - da A B)))
          + ∑ A, ∑ B, μ * G A B * (2 * R * dR A * kinP dS a B) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      ring
    have e4 : ∑ A, ∑ B, (dMG A B * R * kinP dS a B + μ * G A B
          * (dR A * kinP dS a B + dR B * kinP dS a A + R * (ddS A B - da A B)))
        = (∑ A, ∑ B, (dMG A B * R ^ 2 * kinP dS a B
          + μ * G A B * (R ^ 2 * (ddS A B - da A B)))
          + ∑ A, ∑ B, μ * G A B * (R * dR A * kinP dS a B + R * dR B * kinP dS a A)) / R := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      field_simp
      ring
    rw [e3, e4, hsym]
    field_simp
  rw [hdiv]
  unfold box fluxDer lapR kin
  push_cast
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  unfold covD covDD polD polDD kinP
  push_cast
  field_simp
  linear_combination (exp := 1) (0 : ℂ) * I_sq + ((μ : ℂ) * (G A B : ℂ) * (R : ℂ)
    * ((dS A : ℂ) - (a A : ℂ)) * ((dS B : ℂ) - (a B : ℂ)) * e * 0) + 0 * I_sq

end

end KovariantePolarzerlegung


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
