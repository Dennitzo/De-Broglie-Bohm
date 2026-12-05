import Lean
import Mathlib
/-
Beweis: Kovariante Stromidentität mit Eichpotential und Krümmungskopplung (Satz 1)
Kapitel: 22
Baut auf: Funktional/Synthese/GeneralizedBohmCore; GeometrieFeld/Quantenstruktur/FormaleSymmetrie
Aussage: In endlicher Dimension n sei an einem Punkt G^{AB} symmetrisch und reell, mu ungleich 0 die Volumendichte, a_A ein reelles Eichpotential, D_B Psi = d_B Psi - (i/hbar) a_B Psi, der eichkovariante Laplace-Operator D^A D_A Psi = mu^{-1} d_A(mu G^{AB} D_B Psi) - (i/hbar) a_A G^{AB} D_B Psi und C_xi Psi = -(hbar^2/2)(D^A D_A Psi - xi R Psi) + U Psi mit reellen U, xi, R; dann ist J^A = hbar G^{AB} Im(conj Psi D_B Psi) = hbar G^{AB} Im(conj Psi d_B Psi) - |Psi|^2 G^{AB} a_B, für nabla_A J^A = mu^{-1} d_A(mu J^A) gilt nabla_A J^A = hbar Im(conj Psi D^A D_A Psi) und Im(conj Psi C_xi Psi) = -(hbar/2) nabla_A J^A, und mit Res = i hbar d_tau Psi - N C_xi Psi gilt d_tau |Psi|^2 + N nabla_A J^A = (2/hbar) Im(conj Psi Res), also die Kontinuitätsgleichung für jede Lösung.
-/



/-!
Punktweise Fassung von Satz 1 in Kapitel 22. Die Ableitungen an einem Punkt werden als
Jets übergeben (Werte der ersten und zweiten partiellen Ableitungen); die Brückenlemmata
`covD_hasDerivAt`, `muJ_hasDerivAt` und `normSq_hasDerivAt` zeigen entlang einer
Koordinatenlinie, dass die verwendeten Jet-Formeln die Produktregeln der wirklichen
Ableitungen sind. `dMG A B` steht für die partielle Ableitung d_A(mu G^{AB}).
-/

namespace KovarianteStromidentitaet

open Complex

noncomputable section

variable {n : ℕ}

/-- Eichkovariante Ableitung `D_B Psi = d_B Psi - (i/hbar) a_B Psi`. -/
def covD (hb : ℝ) (a : Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (B : Fin n) : ℂ :=
  dψ B - I / (hb : ℂ) * (a B : ℂ) * ψ

/-- Partielle Ableitung `d_A (D_B Psi)` nach der Produktregel. -/
def covDD (hb : ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ)
    (ddψ : Fin n → Fin n → ℂ) (A B : Fin n) : ℂ :=
  ddψ A B - I / (hb : ℂ) * ((da A B : ℂ) * ψ + (a B : ℂ) * dψ A)

/-- Koordinatenfluss `mu G^{AB} D_B Psi`. -/
def flux (hb μ : ℝ) (G : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ)
    (A : Fin n) : ℂ :=
  ∑ B, ((μ * G A B : ℝ) : ℂ) * covD hb a ψ dψ B

/-- Partielle Ableitung `d_A` des Flusses (ohne Summe über `A`). -/
def fluxDer (hb μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ)
    (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) (A : Fin n) : ℂ :=
  ∑ B, ((dMG A B : ℂ) * covD hb a ψ dψ B
    + ((μ * G A B : ℝ) : ℂ) * covDD hb a da ψ dψ ddψ A B)

/-- Eichkovarianter Laplace-Operator
`D^A D_A Psi = mu^{-1} d_A(mu G^{AB} D_B Psi) - (i/hbar) a_A G^{AB} D_B Psi`. -/
def box (hb μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ)
    (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) : ℂ :=
  (∑ A, fluxDer hb μ G dMG a da ψ dψ ddψ A) / (μ : ℂ)
    - I / (hb : ℂ) * ∑ A, ∑ B, ((a A * G A B : ℝ) : ℂ) * covD hb a ψ dψ B

/-- Operator `C_xi Psi = -(hbar^2/2)(D^A D_A Psi - xi R Psi) + U Psi`. -/
def cop (hb μ ξ Rc U : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) : ℂ :=
  -((hb : ℂ) ^ 2 / 2) * (box hb μ G dMG a da ψ dψ ddψ - (ξ : ℂ) * (Rc : ℂ) * ψ) + (U : ℂ) * ψ

/-- Strom `J^A = hbar G^{AB} Im(conj Psi D_B Psi)`. -/
def current (hb : ℝ) (G : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ)
    (A : Fin n) : ℝ :=
  hb * ∑ B, G A B * (starRingEnd ℂ ψ * covD hb a ψ dψ B).im

/-- Divergenz `nabla_A J^A = mu^{-1} d_A(mu J^A)`, mit `d_A(mu J^A)` nach der Produktregel
(siehe `muJ_hasDerivAt`). -/
def divJ (hb μ : ℝ) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ)
    (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) : ℝ :=
  (∑ A, hb * (starRingEnd ℂ (dψ A) * flux hb μ G a ψ dψ A
      + starRingEnd ℂ ψ * fluxDer hb μ G dMG a da ψ dψ ddψ A).im) / μ

/-- Zweite Schreibweise des Stroms: `J^A = hbar G^{AB} Im(conj Psi d_B Psi) - |Psi|^2 a^A`. -/
theorem current_alt (hb : ℝ) (hh : hb ≠ 0) (G : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ψ : ℂ)
    (dψ : Fin n → ℂ) (A : Fin n) :
    current hb G a ψ dψ A
      = hb * ∑ B, G A B * (starRingEnd ℂ ψ * dψ B).im
        - Complex.normSq ψ * ∑ B, G A B * a B := by
  unfold current covD
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have h1 : (starRingEnd ℂ ψ * (dψ B - I / (hb : ℂ) * (a B : ℂ) * ψ)).im
      = (starRingEnd ℂ ψ * dψ B).im - a B / hb * Complex.normSq ψ := by
    have e : starRingEnd ℂ ψ * (dψ B - I / (hb : ℂ) * (a B : ℂ) * ψ)
        = starRingEnd ℂ ψ * dψ B - I * (((a B / hb * Complex.normSq ψ : ℝ)) : ℂ) := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    have hI : (I * (((a B / hb * Complex.normSq ψ : ℝ)) : ℂ)).im
        = a B / hb * Complex.normSq ψ := by simp
    rw [e, Complex.sub_im, hI]
  rw [h1]
  field_simp

/-- Die kinetische Form `Sum G^{AB} conj(x_A) x_B` ist für symmetrisches reelles `G` reell. -/
theorem kinetic_real (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (x : Fin n → ℂ) :
    (∑ A, ∑ B, (G A B : ℂ) * (starRingEnd ℂ (x A) * x B)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, map_sum]
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [hG B A]
  ring

/-- Komplexe Kernidentität: `Sum_A (conj(d_A Psi) F^A + conj Psi d_A F^A)
= mu (Sum G^{AB} conj(D_A Psi) D_B Psi + conj Psi D^A D_A Psi)`. -/
theorem complex_core (hb μ : ℝ) (hμ : μ ≠ 0) (G dMG : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) :
    ∑ A, (starRingEnd ℂ (dψ A) * flux hb μ G a ψ dψ A
        + starRingEnd ℂ ψ * fluxDer hb μ G dMG a da ψ dψ ddψ A)
      = (μ : ℂ) * (∑ A, ∑ B, (G A B : ℂ) * (starRingEnd ℂ (covD hb a ψ dψ A)
          * covD hb a ψ dψ B)
        + starRingEnd ℂ ψ * box hb μ G dMG a da ψ dψ ddψ) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hc : ∀ A, starRingEnd ℂ (covD hb a ψ dψ A)
      = starRingEnd ℂ (dψ A) + I / (hb : ℂ) * (a A : ℂ) * starRingEnd ℂ ψ := by
    intro A
    unfold covD
    simp only [map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp_rw [hc]
  unfold box
  rw [Finset.sum_add_distrib, mul_add, mul_sub]
  have e1 : starRingEnd ℂ ψ * ((∑ A, fluxDer hb μ G dMG a da ψ dψ ddψ A) / (μ : ℂ)) * (μ : ℂ)
      = ∑ A, starRingEnd ℂ ψ * fluxDer hb μ G dMG a da ψ dψ ddψ A := by
    rw [mul_assoc, div_mul_cancel₀ _ hμc, Finset.mul_sum]
  have e2 : ∑ A, starRingEnd ℂ (dψ A) * flux hb μ G a ψ dψ A
      = (μ : ℂ) * ∑ A, ∑ B, (G A B : ℂ) * ((starRingEnd ℂ (dψ A)
          + I / (hb : ℂ) * (a A : ℂ) * starRingEnd ℂ ψ) * covD hb a ψ dψ B)
        - (μ : ℂ) * (starRingEnd ℂ ψ * (I / (hb : ℂ)
          * ∑ A, ∑ B, ((a A * G A B : ℝ) : ℂ) * covD hb a ψ dψ B)) := by
    unfold flux
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
    push_cast
    ring
  rw [e2, ← e1]
  ring

/-- Divergenz des Stroms: `nabla_A J^A = hbar Im(conj Psi D^A D_A Psi)`. -/
theorem divJ_eq (hb μ : ℝ) (hμ : μ ≠ 0) (G dMG : Fin n → Fin n → ℝ)
    (hG : ∀ A B, G A B = G B A) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (ψ : ℂ)
    (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) :
    divJ hb μ G dMG a da ψ dψ ddψ = hb * (starRingEnd ℂ ψ * box hb μ G dMG a da ψ dψ ddψ).im := by
  unfold divJ
  have hsum : (∑ A, hb * (starRingEnd ℂ (dψ A) * flux hb μ G a ψ dψ A
      + starRingEnd ℂ ψ * fluxDer hb μ G dMG a da ψ dψ ddψ A).im)
      = hb * (∑ A, (starRingEnd ℂ (dψ A) * flux hb μ G a ψ dψ A
      + starRingEnd ℂ ψ * fluxDer hb μ G dMG a da ψ dψ ddψ A)).im := by
    rw [Complex.im_sum, Finset.mul_sum]
  rw [hsum, complex_core hb μ hμ G dMG a da ψ dψ ddψ, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, kinetic_real G hG]
  field_simp
  ring

/-- **Satz 1, Kern:** `Im(conj Psi C_xi Psi) = -(hbar/2) nabla_A J^A`. -/
theorem im_cop (hb μ ξ Rc U : ℝ) (hμ : μ ≠ 0) (G dMG : Fin n → Fin n → ℝ)
    (hG : ∀ A B, G A B = G B A) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (ψ : ℂ)
    (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) :
    (starRingEnd ℂ ψ * cop hb μ ξ Rc U G dMG a da ψ dψ ddψ).im
      = -(hb / 2) * divJ hb μ G dMG a da ψ dψ ddψ := by
  rw [divJ_eq hb μ hμ G dMG hG a da ψ dψ ddψ]
  unfold cop
  set X := box hb μ G dMG a da ψ dψ ddψ
  have e : starRingEnd ℂ ψ * (-((hb : ℂ) ^ 2 / 2) * (X - (ξ : ℂ) * (Rc : ℂ) * ψ) + (U : ℂ) * ψ)
      = (((-(hb ^ 2 / 2)) : ℝ) : ℂ) * (starRingEnd ℂ ψ * X)
        + (((hb ^ 2 / 2 * ξ * Rc + U) * Complex.normSq ψ : ℝ) : ℂ) := by
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [e, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Satz 1:** `d_tau |Psi|^2 + N nabla_A J^A = (2/hbar) Im(conj Psi Res)` mit
`Res = i hbar d_tau Psi - N C_xi Psi` und `d_tau |Psi|^2 = 2 Re(conj Psi d_tau Psi)`. -/
theorem current_identity (hb μ ξ Rc U N : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ ψt : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ) :
    2 * (starRingEnd ℂ ψ * ψt).re + N * divJ hb μ G dMG a da ψ dψ ddψ
      = 2 / hb * (starRingEnd ℂ ψ
          * (I * (hb : ℂ) * ψt - (N : ℂ) * cop hb μ ξ Rc U G dMG a da ψ dψ ddψ)).im := by
  have hc := im_cop hb μ ξ Rc U hμ G dMG hG a da ψ dψ ddψ
  set c := cop hb μ ξ Rc U G dMG a da ψ dψ ddψ
  have e : starRingEnd ℂ ψ * (I * (hb : ℂ) * ψt - (N : ℂ) * c)
      = I * (hb : ℂ) * (starRingEnd ℂ ψ * ψt) - (N : ℂ) * (starRingEnd ℂ ψ * c) := by ring
  have h1 : (I * (hb : ℂ) * (starRingEnd ℂ ψ * ψt)).im = hb * (starRingEnd ℂ ψ * ψt).re := by
    simp [Complex.mul_im, Complex.mul_re]
  have h2 : ((N : ℂ) * (starRingEnd ℂ ψ * c)).im = N * (starRingEnd ℂ ψ * c).im := by
    simp [Complex.mul_im]
  rw [e, Complex.sub_im, h1, h2, hc]
  field_simp
  ring

/-- Kontinuitätsgleichung für jede Lösung `Res = 0`. -/
theorem continuity (hb μ ξ Rc U N : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ ψt : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ)
    (hres : I * (hb : ℂ) * ψt = (N : ℂ) * cop hb μ ξ Rc U G dMG a da ψ dψ ddψ) :
    2 * (starRingEnd ℂ ψ * ψt).re + N * divJ hb μ G dMG a da ψ dψ ddψ = 0 := by
  rw [current_identity hb μ ξ Rc U N hh hμ G dMG hG a da ψ ψt dψ ddψ, hres, sub_self,
    mul_zero, Complex.zero_im, mul_zero]

/-- Constraintform: aus `C_xi Psi = 0` folgt `nabla_A J^A = 0`. -/
theorem constraint_divergence_free (hb μ ξ Rc U : ℝ) (hh : hb ≠ 0) (hμ : μ ≠ 0)
    (G dMG : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (a : Fin n → ℝ)
    (da : Fin n → Fin n → ℝ) (ψ : ℂ) (dψ : Fin n → ℂ) (ddψ : Fin n → Fin n → ℂ)
    (hC : cop hb μ ξ Rc U G dMG a da ψ dψ ddψ = 0) :
    divJ hb μ G dMG a da ψ dψ ddψ = 0 := by
  have h := im_cop hb μ ξ Rc U hμ G dMG hG a da ψ dψ ddψ
  rw [hC, mul_zero, Complex.zero_im] at h
  have h2 : hb / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have h3 : -(hb / 2) ≠ 0 := neg_ne_zero.mpr h2
  exact (mul_eq_zero.mp h.symm).resolve_left h3

/-- Brücke: Entlang einer Koordinatenlinie ist `covDD` die Ableitung von `covD`. -/
theorem covD_hasDerivAt (hb : ℝ) (ψ dψB : ℝ → ℂ) (aB : ℝ → ℝ) (t : ℝ) (dψA ddψAB : ℂ)
    (daAB : ℝ) (hψ : HasDerivAt ψ dψA t) (hd : HasDerivAt dψB ddψAB t)
    (ha : HasDerivAt aB daAB t) :
    HasDerivAt (fun y => dψB y - I / (hb : ℂ) * (aB y : ℂ) * ψ y)
      (ddψAB - I / (hb : ℂ) * ((daAB : ℂ) * ψ t + (aB t : ℂ) * dψA)) t := by
  have h := hd.sub ((ha.ofReal_comp.const_mul (I / (hb : ℂ))).mul hψ)
  convert h using 1
  ring

/-- Brücke: Produktregel für `mu J^A = hbar Im(conj Psi F^A)`. -/
theorem muJ_hasDerivAt (hb : ℝ) (ψ F : ℝ → ℂ) (t : ℝ) (dψ dF : ℂ)
    (hψ : HasDerivAt ψ dψ t) (hF : HasDerivAt F dF t) :
    HasDerivAt (fun y => hb * (starRingEnd ℂ (ψ y) * F y).im)
      (hb * (starRingEnd ℂ dψ * F t + starRingEnd ℂ (ψ t) * dF).im) t := by
  have hc : HasDerivAt (fun y => starRingEnd ℂ (ψ y)) (starRingEnd ℂ dψ) t := hψ.star
  have hp := hc.mul hF
  have him : HasDerivAt (fun y => (starRingEnd ℂ (ψ y) * F y).im)
      ((starRingEnd ℂ dψ * F t + starRingEnd ℂ (ψ t) * dF).im) t := by
    have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hp
    simpa using this
  exact him.const_mul hb

/-- Brücke: `d_tau |Psi|^2 = 2 Re(conj Psi d_tau Psi)`. -/
theorem normSq_hasDerivAt (ψ : ℝ → ℂ) (t : ℝ) (ψt : ℂ) (hψ : HasDerivAt ψ ψt t) :
    HasDerivAt (fun y => Complex.normSq (ψ y)) (2 * (starRingEnd ℂ (ψ t) * ψt).re) t := by
  have hc : HasDerivAt (fun y => starRingEnd ℂ (ψ y)) (starRingEnd ℂ ψt) t := hψ.star
  have hp := hc.mul hψ
  have hre : HasDerivAt (fun y => (starRingEnd ℂ (ψ y) * ψ y).re)
      ((starRingEnd ℂ ψt * ψ t + starRingEnd ℂ (ψ t) * ψt).re) t := by
    have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hp
    simpa using this
  have e : (fun y => Complex.normSq (ψ y)) = fun y => (starRingEnd ℂ (ψ y) * ψ y).re := by
    funext y
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [e]
  convert hre using 1
  rw [Complex.add_re]
  have : (starRingEnd ℂ ψt * ψ t).re = (starRingEnd ℂ (ψ t) * ψt).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  rw [this]
  ring

end

end KovarianteStromidentitaet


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
