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
  linear_combination (e * (R : ℂ) * (μ : ℂ) * (G A B : ℂ) * (-((dS B : ℂ) * (a A : ℂ))
    - (a B : ℂ) * (dS A : ℂ) + (a B : ℂ) * (a A : ℂ))) * I_sq

/-- **Satz 2:** Für `Psi = R e`, `d_tau Psi = (d_tau R + (i/hbar) R d_tau S) e` gilt
`Res = e (-R [d_tau S + N(kin + U + Q_xi)] + (i hbar/(2R)) [d_tau R^2 + N nabla(R^2 G P)])`. -/
theorem polar_residual (hb μ ξ Rc U N R Rt St : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0) (hR : R ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a dR dS : Fin n → ℝ)
    (da ddR ddS : Fin n → Fin n → ℝ) (e : ℂ) :
    I * (hb : ℂ) * (((Rt : ℂ) + I / (hb : ℂ) * (R : ℂ) * (St : ℂ)) * e)
        - (N : ℂ) * cop hb μ ξ Rc U G dMG a da ((R : ℂ) * e) (polD hb R dR dS e)
          (polDD hb R dR dS ddR ddS e)
      = e * ((((-(R * (St + N * (kin G dS a + U + qpot hb ξ Rc μ R G dMG dR ddR)))) : ℝ) : ℂ)
        + I * (hb : ℂ) / (2 * (R : ℂ))
          * (((2 * R * Rt + N * divR2P μ R G dMG dR dS a ddS da) : ℝ) : ℂ)) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  unfold cop
  rw [box_polar hb μ R hh hμ hR G dMG hG a dR dS da ddR ddS e]
  unfold qpot
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Real- und Imaginärteil trennen: Bei `e ≠ 0`, `R ≠ 0` ist `Res = 0` genau dann, wenn
die quantenkorrigierte Hamilton-Jacobi-Gleichung und die Kontinuitätsgleichung gelten. -/
theorem polar_equiv (hb μ ξ Rc U N R Rt St : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0) (hR : R ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a dR dS : Fin n → ℝ)
    (da ddR ddS : Fin n → Fin n → ℝ) (e : ℂ) (he : e ≠ 0) :
    I * (hb : ℂ) * (((Rt : ℂ) + I / (hb : ℂ) * (R : ℂ) * (St : ℂ)) * e)
        - (N : ℂ) * cop hb μ ξ Rc U G dMG a da ((R : ℂ) * e) (polD hb R dR dS e)
          (polDD hb R dR dS ddR ddS e) = 0
      ↔ (St + N * (kin G dS a + U + qpot hb ξ Rc μ R G dMG dR ddR) = 0
        ∧ 2 * R * Rt + N * divR2P μ R G dMG dR dS a ddS da = 0) := by
  rw [polar_residual hb μ ξ Rc U N R Rt St hh hμ hR G dMG hG a dR dS da ddR ddS e,
    mul_eq_zero, or_iff_right he]
  set x := St + N * (kin G dS a + U + qpot hb ξ Rc μ R G dMG dR ddR)
  set y := 2 * R * Rt + N * divR2P μ R G dMG dR dS a ddS da
  have e1 : (((-(R * x)) : ℝ) : ℂ) + I * (hb : ℂ) / (2 * (R : ℂ)) * ((y : ℝ) : ℂ)
      = (((-(R * x)) : ℝ) : ℂ) + I * (((hb / (2 * R) * y) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im]
  have hc : hb / (2 * R) ≠ 0 := div_ne_zero hh (mul_ne_zero two_ne_zero hR)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : R * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hR
    · have : hb / (2 * R) * y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring_nf
    exact ⟨trivial, trivial⟩

/-- Der Phasenfaktor `e = exp(i S/hbar)` hat Betrag 1. -/
theorem phase_unit (hb S : ℝ) :
    starRingEnd ℂ (cexp (I * (S : ℂ) / (hb : ℂ))) * cexp (I * (S : ℂ) / (hb : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_zero]
  congr 1
  ring

/-- Strom des Polarzustands: `J^A = R^2 G^{AB} P_B` bei `conj e * e = 1`. -/
theorem current_polar (hb R : ℝ) (hh : hb ≠ 0) (G : Fin n → Fin n → ℝ) (a dR dS : Fin n → ℝ)
    (e : ℂ) (he : starRingEnd ℂ e * e = 1) (A : Fin n) :
    current hb G a ((R : ℂ) * e) (polD hb R dR dS e) A
      = R ^ 2 * ∑ B, G A B * kinP dS a B := by
  unfold current
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have e1 : starRingEnd ℂ ((R : ℂ) * e) * covD hb a ((R : ℂ) * e) (polD hb R dR dS e) B
      = ((R * dR B : ℝ) : ℂ) + I * ((R ^ 2 * kinP dS a B / hb : ℝ) : ℂ) := by
    unfold covD polD kinP
    rw [map_mul, Complex.conj_ofReal]
    have : (R : ℂ) * starRingEnd ℂ e * (((dR B : ℂ) + I / (hb : ℂ) * (R : ℂ) * (dS B : ℂ)) * e
        - I / (hb : ℂ) * (a B : ℂ) * ((R : ℂ) * e))
        = (R : ℂ) * ((dR B : ℂ) + I / (hb : ℂ) * (R : ℂ) * ((dS B : ℂ) - (a B : ℂ)))
          * (starRingEnd ℂ e * e) := by ring
    rw [this, he]
    push_cast
    ring
  rw [e1]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  field_simp
  ring

/-- Brücke: Ableitung von `d_B Psi = (d_B R + (i/hbar) R d_B S) exp(i S/hbar)` entlang der
Koordinatenlinie `A` ist der Jet `polDD`. -/
theorem polar_dd_hasDerivAt (hb : ℝ) (R S dRB dSB : ℝ → ℝ) (t dRA dSA ddRAB ddSAB : ℝ)
    (hR : HasDerivAt R dRA t) (hS : HasDerivAt S dSA t) (hRB : HasDerivAt dRB ddRAB t)
    (hSB : HasDerivAt dSB ddSAB t) :
    HasDerivAt (fun y => ((dRB y : ℂ) + I / (hb : ℂ) * (R y : ℂ) * (dSB y : ℂ))
        * cexp (I * (S y : ℂ) / (hb : ℂ)))
      (((ddRAB : ℂ) + I / (hb : ℂ) * ((dRA * dSB t + dRB t * dSA + R t * ddSAB : ℝ) : ℂ)
        - ((R t * dSA * dSB t : ℝ) : ℂ) / (hb : ℂ) ^ 2) * cexp (I * (S t : ℂ) / (hb : ℂ))) t := by
  have hE : HasDerivAt (fun y => cexp (I * (S y : ℂ) / (hb : ℂ)))
      (cexp (I * (S t : ℂ) / (hb : ℂ)) * (I * (dSA : ℂ) / (hb : ℂ))) t :=
    ((hS.ofReal_comp.const_mul I).div_const (hb : ℂ)).cexp
  have hF := hRB.ofReal_comp.add
    ((hR.ofReal_comp.const_mul (I / (hb : ℂ))).mul hSB.ofReal_comp)
  have h := hF.mul hE
  convert h using 1
  simp only [Pi.add_apply, Pi.mul_apply]
  push_cast
  linear_combination (-((R t : ℂ) * (dSA : ℂ) * (dSB t : ℂ)) / (hb : ℂ) ^ 2
    * cexp (I * (S t : ℂ) / (hb : ℂ))) * I_sq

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
