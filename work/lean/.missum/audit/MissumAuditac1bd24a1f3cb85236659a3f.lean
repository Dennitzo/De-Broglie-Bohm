import Lean
import Mathlib
/-
Beweis: Konforme Reskalierung des eichkovarianten Operators und Lapse-Invarianz der Bohmschen Bahnen (Satz 6)
Kapitel: 22
Baut auf: Funktional/Synthese/GeneralizedBohmCore; Funktional/Synthese/KovarianteStromidentitaet
Aussage: In n Dimensionen mit n ungleich 1 sei G^{AB} symmetrisch, mu ungleich 0, Omega = e^omega, tilde G^{AB} = Omega^{-2} G^{AB}, tilde mu = Omega^n mu und k = (n-2)/2; dann gilt für den eichkovarianten Laplace-Operator die Driftformel tilde D^A tilde D_A f = Omega^{-2}[D^A D_A f + (n-2) G^{AB} d_A omega D_B f] und tilde D^A tilde D_A (Omega^{-k} f) = Omega^{-k-2}[D^A D_A f - k Delta_G omega f - k^2 |d omega|^2 f]; setzt man die Standardformel R_{tilde G} = Omega^{-2}[R_G - 2(n-1) Delta_G omega - (n-2)(n-1)|d omega|^2] voraus, so gilt mit L_xi = -D^A D_A + xi R und xi_n = (n-2)/(4(n-1)) die Identität tilde L_xi(Omega^{-k} f) = Omega^{-k-2} L_xi f + (xi - xi_n)(R_{tilde G} - Omega^{-2} R_G) Omega^{-k} f, für xi = xi_n löst Omega^{-k} Psi die Constraintgleichung zu (Omega^2 G, Omega^{-2} U) genau dann, wenn Psi sie zu (G, U) löst, und für xi ungleich xi_n entsteht das verschobene Potential U + (hbar^2/2)(xi - xi_n)(Omega^2 R_{tilde G} - R_G); Stromdichte mu R^2 G^{AB}, Führungsfeld N G^{AB}, N Q_{xi_n} und die klassische Hamiltonfunktion sind invariant; für die Minisuperspace-Metrik Omega^2 eta mit Omega^2 = e^{3 alpha}/beta folgt R_M = (9/4) n (n-1) beta e^{-3 alpha} in D = n+1 Dimensionen, und mit Psi = e^{-gamma alpha/2} chi verschwindet der Driftterm.
-/



/-!
Punktweise Fassung von Satz 6 in Kapitel 22. Der eichkovariante Laplace-Operator wird aus
den Jets `mu`, `d_A mu`, `G^{AB}`, `d_C G^{AB}`, `a_A`, `d_A a_B` und den Jets des Zustands
gebildet. Die Jets der reskalierten Größen sind die Produktregeln von `Omega^n mu`,
`Omega^{-2} G^{AB}` und `Omega^{-k} f`. Die Krümmungsformel für konform reskalierte Metriken
ist als Hypothese eingesetzt und nicht aus der Metrik berechnet.
-/

namespace KonformeOperatorordnung

open Complex

noncomputable section

variable {n : ℕ}

/-- Summand des eichkovarianten Laplace-Operators
`(d_A mu/mu) G^{AB} D_B f + d_A G^{AB} D_B f + G^{AB} d_A D_B f - (i/hbar) a_A G^{AB} D_B f`. -/
def boxTerm (hb μ : ℝ) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ)
    (A B : Fin n) : ℂ :=
  (((dμ A / μ) * G A B + dG A A B : ℝ) : ℂ) * (df B - I / (hb : ℂ) * (a B : ℂ) * f)
    + (G A B : ℂ) * (ddf A B - I / (hb : ℂ) * ((da A B : ℂ) * f + (a B : ℂ) * df A))
    - I / (hb : ℂ) * ((a A * G A B : ℝ) : ℂ) * (df B - I / (hb : ℂ) * (a B : ℂ) * f)

def box (hb μ : ℝ) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ)
    (ddf : Fin n → Fin n → ℂ) : ℂ :=
  ∑ A, ∑ B, boxTerm hb μ dμ G dG a da f df ddf A B

/-- Laplace-Beltrami-Operator der reellen Funktion `omega`. -/
def lap (μ : ℝ) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (dω : Fin n → ℝ) (ddω : Fin n → Fin n → ℝ) : ℝ :=
  ∑ A, ∑ B, (((dμ A / μ) * G A B + dG A A B) * dω B + G A B * ddω A B)

/-- `|d omega|^2 = G^{AB} d_A omega d_B omega`. -/
def gradSq (G : Fin n → Fin n → ℝ) (dω : Fin n → ℝ) : ℝ := ∑ A, ∑ B, G A B * dω A * dω B

/-- Driftterm `G^{AB} d_A omega D_B f`. -/
def drift (hb : ℝ) (G : Fin n → Fin n → ℝ) (a dω : Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ) : ℂ :=
  ∑ A, ∑ B, ((G A B * dω A : ℝ) : ℂ) * (df B - I / (hb : ℂ) * (a B : ℂ) * f)

/-- Reskalierte Dichte `tilde mu = e^{n omega} mu` und ihr Jet. -/
def muT (ω μ : ℝ) : ℝ := Real.exp ((n : ℝ) * ω) * μ
def dmuT (ω μ : ℝ) (dμ dω : Fin n → ℝ) (A : Fin n) : ℝ :=
  Real.exp ((n : ℝ) * ω) * ((n : ℝ) * dω A * μ + dμ A)

/-- Reskalierte inverse Metrik `tilde G = e^{-2 omega} G` und ihr Jet. -/
def GT (ω : ℝ) (G : Fin n → Fin n → ℝ) (A B : Fin n) : ℝ := Real.exp (-2 * ω) * G A B
def dGT (ω : ℝ) (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (dω : Fin n → ℝ)
    (C A B : Fin n) : ℝ :=
  Real.exp (-2 * ω) * (dG C A B - 2 * dω C * G A B)

/-- Jets von `g = e^{-k omega} f`. -/
def gv (k ω : ℝ) (f : ℂ) : ℂ := (Real.exp (-k * ω) : ℂ) * f
def dg (k ω : ℝ) (dω : Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ) (A : Fin n) : ℂ :=
  (Real.exp (-k * ω) : ℂ) * (df A - (k : ℂ) * (dω A : ℂ) * f)
def ddg (k ω : ℝ) (dω : Fin n → ℝ) (ddω : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ)
    (ddf : Fin n → Fin n → ℂ) (A B : Fin n) : ℂ :=
  (Real.exp (-k * ω) : ℂ) * (ddf A B - (k : ℂ) * ((dω A : ℂ) * df B + (dω B : ℂ) * df A)
    - (k : ℂ) * (ddω A B : ℂ) * f + (k : ℂ) ^ 2 * (dω A : ℂ) * (dω B : ℂ) * f)

theorem linear_sum (c : ℂ) (t : Fin n → Fin n → ℂ) :
    c * ∑ A, ∑ B, t A B = ∑ A, ∑ B, c * t A B := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun A _ => Finset.mul_sum _ _ _)

theorem sym_drift (hb : ℝ) (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (a dω : Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ) :
    ∑ A, ∑ B, ((G A B * dω B : ℝ) : ℂ) * (df A - I / (hb : ℂ) * (a A : ℂ) * f)
      = drift hb G a dω f df := by
  unfold drift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [hG B A]

/-- **Driftformel:** `tilde box f = e^{-2 omega}(box f + (n-2) G^{AB} d_A omega D_B f)`. -/
theorem drift_formula (hb μ ω : ℝ) (hμ : μ ≠ 0) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ)
    (dG : Fin n → Fin n → Fin n → ℝ) (a dω : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (f : ℂ)
    (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ) :
    box hb (muT (n := n) ω μ) (dmuT ω μ dμ dω) (GT ω G) (dGT ω G dG dω) a da f df ddf
      = (Real.exp (-2 * ω) : ℂ) * (box hb μ dμ G dG a da f df ddf
        + ((n : ℝ) - 2 : ℝ) * drift hb G a dω f df) := by
  unfold box drift
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  unfold boxTerm muT dmuT GT dGT
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hec : Complex.exp ((n : ℂ) * (ω : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp
  ring

/-- Allgemeine Reskalierung mit beliebigem Gewicht `k`. -/
theorem rescaled_box_general (hb μ ω k : ℝ) (hμ : μ ≠ 0) (dμ : Fin n → ℝ)
    (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (a dω : Fin n → ℝ)
    (da ddω : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ) :
    box hb (muT (n := n) ω μ) (dmuT ω μ dμ dω) (GT ω G) (dGT ω G dG dω) a da
        (gv k ω f) (dg k ω dω f df) (ddg k ω dω ddω f df ddf)
      = (Real.exp (-2 * ω) : ℂ) * (Real.exp (-k * ω) : ℂ)
        * (box hb μ dμ G dG a da f df ddf
          + ((n : ℝ) - 2 : ℝ) * drift hb G a dω f df
          - (k : ℂ) * (drift hb G a dω f df
            + ∑ A, ∑ B, ((G A B * dω B : ℝ) : ℂ) * (df A - I / (hb : ℂ) * (a A : ℂ) * f))
          - (k : ℂ) * (lap μ dμ G dG dω ddω : ℂ) * f
          + ((k ^ 2 - ((n : ℝ) - 2) * k : ℝ) : ℂ) * (gradSq G dω : ℂ) * f) := by
  unfold box drift lap gradSq
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  unfold boxTerm muT dmuT GT dGT gv dg ddg
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hec : Complex.exp ((n : ℂ) * (ω : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp
  ring

/-- **Reskalierung mit `k = (n-2)/2`:** Der Driftterm hebt sich auf,
`tilde box(e^{-k omega} f) = e^{-2 omega} e^{-k omega}(box f - k Delta omega f - k^2 |d omega|^2 f)`. -/
theorem rescaled_box (hb μ ω : ℝ) (hμ : μ ≠ 0) (dμ : Fin n → ℝ)
    (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (dG : Fin n → Fin n → Fin n → ℝ)
    (a dω : Fin n → ℝ) (da ddω : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ)
    (ddf : Fin n → Fin n → ℂ) :
    box hb (muT (n := n) ω μ) (dmuT ω μ dμ dω) (GT ω G) (dGT ω G dG dω) a da
        (gv (((n : ℝ) - 2) / 2) ω f) (dg (((n : ℝ) - 2) / 2) ω dω f df)
        (ddg (((n : ℝ) - 2) / 2) ω dω ddω f df ddf)
      = (Real.exp (-2 * ω) : ℂ) * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ)
        * (box hb μ dμ G dG a da f df ddf
          - ((((n : ℝ) - 2) / 2 : ℝ) : ℂ) * (lap μ dμ G dG dω ddω : ℂ) * f
          - (((((n : ℝ) - 2) / 2) ^ 2 : ℝ) : ℂ) * (gradSq G dω : ℂ) * f) := by
  rw [rescaled_box_general hb μ ω _ hμ, sym_drift hb G hG a dω f df]
  push_cast
  ring

/-- Konforme Kopplung `xi_n = (n-2)/(4(n-1))`. -/
def xiC (n : ℕ) : ℝ := ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1))

/-- Operator `L_xi f = -box f + xi R f`. -/
def Lop (hb μ ξ Rc : ℝ) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ)
    (dG : Fin n → Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (f : ℂ)
    (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ) : ℂ :=
  -box hb μ dμ G dG a da f df ddf + (ξ : ℂ) * (Rc : ℂ) * f

/-- **Satz 6:** Unter der Krümmungsformel gilt
`tilde L_xi(Omega^{-k} f) = Omega^{-k-2} L_xi f + (xi - xi_n)(tilde R - Omega^{-2} R) Omega^{-k} f`. -/
theorem satz6 (hb μ ω ξ Rc RcT : ℝ) (hn : (n : ℝ) ≠ 1) (hμ : μ ≠ 0) (dμ : Fin n → ℝ)
    (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A) (dG : Fin n → Fin n → Fin n → ℝ)
    (a dω : Fin n → ℝ) (da ddω : Fin n → Fin n → ℝ) (f : ℂ) (df : Fin n → ℂ)
    (ddf : Fin n → Fin n → ℂ)
    (hR : RcT = Real.exp (-2 * ω) * (Rc - 2 * ((n : ℝ) - 1) * lap μ dμ G dG dω ddω
      - ((n : ℝ) - 2) * ((n : ℝ) - 1) * gradSq G dω)) :
    Lop hb (muT (n := n) ω μ) ξ RcT (dmuT ω μ dμ dω) (GT ω G) (dGT ω G dG dω) a da
        (gv (((n : ℝ) - 2) / 2) ω f) (dg (((n : ℝ) - 2) / 2) ω dω f df)
        (ddg (((n : ℝ) - 2) / 2) ω dω ddω f df ddf)
      = (Real.exp (-2 * ω) : ℂ) * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ)
          * Lop hb μ ξ Rc dμ G dG a da f df ddf
        + (((ξ - xiC n) * (RcT - Real.exp (-2 * ω) * Rc)) : ℝ)
          * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ) * f := by
  unfold Lop
  rw [rescaled_box hb μ ω hμ dμ G hG dG a dω da ddω f df ddf]
  unfold gv xiC
  rw [hR]
  have h1 : (n : ℂ) - 1 ≠ 0 := by
    intro h
    apply hn
    have : ((n : ℝ) : ℂ) = 1 := by
      push_cast
      linear_combination h
    exact_mod_cast this
  have h1' : -1 + (n : ℂ) ≠ 0 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact h1
  push_cast
  field_simp
  ring

/-- Constraintoperator `C_xi = (hbar^2/2) L_xi + U`. -/
def cop (hb μ ξ Rc U : ℝ) (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ)
    (dG : Fin n → Fin n → Fin n → ℝ) (a : Fin n → ℝ) (da : Fin n → Fin n → ℝ) (f : ℂ)
    (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ) : ℂ :=
  ((hb : ℂ) ^ 2 / 2) * Lop hb μ ξ Rc dμ G dG a da f df ddf + (U : ℂ) * f

/-- Operatorform: `tilde C_xi tilde Psi = Omega^{-k-2}(C_xi Psi + (hbar^2/2)(xi - xi_n)
(Omega^2 tilde R - R) Psi)` mit `tilde U = Omega^{-2} U`. -/
theorem satz6_operator (hb μ ω ξ Rc RcT U : ℝ) (hn : (n : ℝ) ≠ 1) (hμ : μ ≠ 0)
    (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (dG : Fin n → Fin n → Fin n → ℝ) (a dω : Fin n → ℝ) (da ddω : Fin n → Fin n → ℝ) (f : ℂ)
    (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ)
    (hR : RcT = Real.exp (-2 * ω) * (Rc - 2 * ((n : ℝ) - 1) * lap μ dμ G dG dω ddω
      - ((n : ℝ) - 2) * ((n : ℝ) - 1) * gradSq G dω)) :
    cop hb (muT (n := n) ω μ) ξ RcT (Real.exp (-2 * ω) * U) (dmuT ω μ dμ dω) (GT ω G)
        (dGT ω G dG dω) a da
        (gv (((n : ℝ) - 2) / 2) ω f) (dg (((n : ℝ) - 2) / 2) ω dω f df)
        (ddg (((n : ℝ) - 2) / 2) ω dω ddω f df ddf)
      = (Real.exp (-2 * ω) : ℂ) * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ)
        * (cop hb μ ξ Rc U dμ G dG a da f df ddf
          + ((hb ^ 2 / 2 * (ξ - xiC n) * (Real.exp (2 * ω) * RcT - Rc)) : ℝ) * f) := by
  unfold cop
  rw [satz6 hb μ ω ξ Rc RcT hn hμ dμ G hG dG a dω da ddω f df ddf hR]
  unfold gv
  have e2c : Complex.exp (2 * (ω : ℂ)) * Complex.exp (-2 * (ω : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  push_cast
  linear_combination (-((hb : ℂ) ^ 2 / 2 * ((ξ : ℂ) - (xiC n : ℂ))
    * Complex.exp (-(((n : ℂ) - 2) / 2) * (ω : ℂ)) * (RcT : ℂ) * f)) * e2c

/-- **Äquivalenz bei `xi = xi_n`:** `tilde C tilde Psi = 0` genau dann, wenn `C Psi = 0`. -/
theorem satz6_equivalence (hb μ ω Rc RcT U : ℝ) (hn : (n : ℝ) ≠ 1) (hμ : μ ≠ 0)
    (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (dG : Fin n → Fin n → Fin n → ℝ) (a dω : Fin n → ℝ) (da ddω : Fin n → Fin n → ℝ) (f : ℂ)
    (df : Fin n → ℂ) (ddf : Fin n → Fin n → ℂ)
    (hR : RcT = Real.exp (-2 * ω) * (Rc - 2 * ((n : ℝ) - 1) * lap μ dμ G dG dω ddω
      - ((n : ℝ) - 2) * ((n : ℝ) - 1) * gradSq G dω)) :
    cop hb (muT (n := n) ω μ) (xiC n) RcT (Real.exp (-2 * ω) * U) (dmuT ω μ dμ dω) (GT ω G)
        (dGT ω G dG dω) a da
        (gv (((n : ℝ) - 2) / 2) ω f) (dg (((n : ℝ) - 2) / 2) ω dω f df)
        (ddg (((n : ℝ) - 2) / 2) ω dω ddω f df ddf) = 0
      ↔ cop hb μ (xiC n) Rc U dμ G dG a da f df ddf = 0 := by
  rw [satz6_operator hb μ ω (xiC n) Rc RcT U hn hμ dμ G hG dG a dω da ddω f df ddf hR]
  simp only [sub_self, mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
  have h1 : (Real.exp (-2 * ω) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h2 : (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h1 h2)
  · intro h
    rw [h, mul_zero]

/-- Quantenpotential bei `xi = xi_n` (reelles `R`, ohne Eichfeld): `tilde Q = Omega^{-2} Q` mit
`Q = (hbar^2/2) L_xi R / R`. -/
theorem qpot_rescaled (hb μ ω Rc RcT R : ℝ) (hn : (n : ℝ) ≠ 1) (hμ : μ ≠ 0) (hR0 : R ≠ 0)
    (dμ : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (dG : Fin n → Fin n → Fin n → ℝ) (dω : Fin n → ℝ) (ddω : Fin n → Fin n → ℝ)
    (dR : Fin n → ℂ) (ddR : Fin n → Fin n → ℂ)
    (hR : RcT = Real.exp (-2 * ω) * (Rc - 2 * ((n : ℝ) - 1) * lap μ dμ G dG dω ddω
      - ((n : ℝ) - 2) * ((n : ℝ) - 1) * gradSq G dω)) :
    ((hb : ℂ) ^ 2 / 2) * Lop hb (muT (n := n) ω μ) (xiC n) RcT (dmuT ω μ dμ dω) (GT ω G)
        (dGT ω G dG dω) (fun _ => 0) (fun _ _ => 0)
        (gv (((n : ℝ) - 2) / 2) ω (R : ℂ)) (dg (((n : ℝ) - 2) / 2) ω dω (R : ℂ) dR)
        (ddg (((n : ℝ) - 2) / 2) ω dω ddω (R : ℂ) dR ddR) / gv (((n : ℝ) - 2) / 2) ω (R : ℂ)
      = (Real.exp (-2 * ω) : ℂ) * (((hb : ℂ) ^ 2 / 2)
        * Lop hb μ (xiC n) Rc dμ G dG (fun _ => 0) (fun _ _ => 0) (R : ℂ) dR ddR / (R : ℂ)) := by
  rw [satz6 hb μ ω (xiC n) Rc RcT hn hμ dμ G hG dG (fun _ => 0) dω (fun _ _ => 0) ddω (R : ℂ)
    dR ddR hR]
  unfold gv
  have h2 : (Real.exp (-(((n : ℝ) - 2) / 2) * ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  simp only [sub_self, zero_mul, Complex.ofReal_zero, add_zero]
  field_simp

/-- Invarianzen der Gewichte: `tilde mu tilde R^2 tilde G = mu R^2 G` (Exponent
`n - (n-2) - 2 = 0`) und `tilde N tilde G = N G`. -/
theorem density_invariant (ω μ R GAB : ℝ) :
    Real.exp ((n : ℝ) * ω) * μ * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) * R) ^ 2
        * (Real.exp (-2 * ω) * GAB) = μ * R ^ 2 * GAB := by
  have e : Real.exp ((n : ℝ) * ω) * (Real.exp (-(((n : ℝ) - 2) / 2) * ω)) ^ 2
      * Real.exp (-2 * ω) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    rw [← Real.exp_zero]
    congr 1
    push_cast
    ring
  calc Real.exp ((n : ℝ) * ω) * μ * (Real.exp (-(((n : ℝ) - 2) / 2) * ω) * R) ^ 2
        * (Real.exp (-2 * ω) * GAB)
      = (Real.exp ((n : ℝ) * ω) * (Real.exp (-(((n : ℝ) - 2) / 2) * ω)) ^ 2
        * Real.exp (-2 * ω)) * (μ * R ^ 2 * GAB) := by ring
    _ = μ * R ^ 2 * GAB := by rw [e, one_mul]

theorem lapse_invariant (ω N GAB : ℝ) :
    (Real.exp (2 * ω) * N) * (Real.exp (-2 * ω) * GAB) = N * GAB := by
  have e : Real.exp (2 * ω) * Real.exp (-2 * ω) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (Real.exp (2 * ω) * N) * (Real.exp (-2 * ω) * GAB)
      = (Real.exp (2 * ω) * Real.exp (-2 * ω)) * (N * GAB) := by ring
    _ = N * GAB := by rw [e, one_mul]

/-- Klassische Invarianz: `H = N[(1/2) G P P + U]` bleibt unter `G -> Omega^2 G`
(also `G^{-1} -> Omega^{-2} G^{-1}`), `U -> Omega^{-2} U`, `N -> Omega^2 N` unverändert. -/
theorem classical_invariant (ω N kin U : ℝ) :
    (Real.exp (2 * ω) * N) * (Real.exp (-2 * ω) * kin + Real.exp (-2 * ω) * U) = N * (kin + U) := by
  have e : Real.exp (2 * ω) * Real.exp (-2 * ω) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (Real.exp (2 * ω) * N) * (Real.exp (-2 * ω) * kin + Real.exp (-2 * ω) * U)
      = (Real.exp (2 * ω) * Real.exp (-2 * ω)) * (N * (kin + U)) := by ring
    _ = N * (kin + U) := by rw [e, one_mul]

/-- Minisuperspace: Für `M = Omega^2 eta` mit flachem `eta`, `omega = (3 alpha - ln beta)/2`,
`Delta_eta omega = 0` und `|d omega|^2_eta = -9/4` liefert die Krümmungsformel in `D = n+1`
Dimensionen `R_M = (9/4) n (n-1) beta e^{-3 alpha}`. -/
theorem minisuperspace_curvature (nn β α : ℝ) (hβ : 0 < β) :
    Real.exp (-2 * ((3 * α - Real.log β) / 2))
        * (0 - 2 * ((nn + 1) - 1) * 0 - ((nn + 1) - 2) * ((nn + 1) - 1) * (-9 / 4))
      = 9 / 4 * nn * (nn - 1) * (β * Real.exp (-3 * α)) := by
  have e : Real.exp (-2 * ((3 * α - Real.log β) / 2)) = β * Real.exp (-3 * α) := by
    have : -2 * ((3 * α - Real.log β) / 2) = Real.log β + -3 * α := by ring
    rw [this, Real.exp_add, Real.exp_log hβ]
  rw [e]
  ring

/-- Konforme Kopplung im Minisuperspace: `xi_{n+1} R_M = gamma_n^2/4 beta e^{-3 alpha}`. -/
theorem xi_curvature (nn B : ℝ) (hn : nn ≠ 0) :
    ((nn + 1) - 2) / (4 * ((nn + 1) - 1)) * (9 / 4 * nn * (nn - 1) * B)
      = (3 * (nn - 1) / 2) ^ 2 / 4 * B := by
  have h : (nn + 1) - 1 = nn := by ring
  rw [h]
  field_simp
  ring

/-- Referenzzustand: Das Gesamtquantenpotential
`-hbar^2 gamma^2/8 B + (hbar^2/2) (gamma^2/4) B` verschwindet in der konformen Ordnung. -/
theorem reference_qpot_vanishes (hb γ B : ℝ) :
    -(hb ^ 2 * γ ^ 2 / 8) * B + hb ^ 2 / 2 * (γ ^ 2 / 4 * B) = 0 := by ring

/-- **Driftaufhebung (iii):** Für `f = e^{-gamma alpha/2} chi` gilt
`e^{-gamma alpha} d/d alpha(e^{gamma alpha} f') + (gamma^2/4) f = e^{-gamma alpha/2} chi''`;
der Driftterm `gamma d_alpha` der Laplace-Beltrami-Ordnung verschwindet in der konformen Ordnung. -/
theorem drift_cancel (γ : ℝ) (χ χ1 : ℝ → ℝ) (x χ2 : ℝ) (hχ : ∀ y, HasDerivAt χ (χ1 y) y)
    (hχ1 : HasDerivAt χ1 χ2 x) :
    HasDerivAt (fun y => Real.exp (γ * y)
        * (Real.exp (-γ * y / 2) * (χ1 y - γ / 2 * χ y)))
      (Real.exp (γ * x) * (Real.exp (-γ * x / 2) * χ2
        - γ ^ 2 / 4 * (Real.exp (-γ * x / 2) * χ x))) x := by
  have e1 : (fun y => Real.exp (γ * y) * (Real.exp (-γ * y / 2) * (χ1 y - γ / 2 * χ y)))
      = fun y => Real.exp (γ * y / 2) * (χ1 y - γ / 2 * χ y) := by
    funext y
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e1]
  have hE : HasDerivAt (fun y => Real.exp (γ * y / 2)) (Real.exp (γ * x / 2) * (γ / 2)) x := by
    have h := ((hasDerivAt_id x).const_mul γ).div_const 2
    simp only [id, mul_one] at h
    exact h.exp
  have hF : HasDerivAt (fun y => χ1 y - γ / 2 * χ y) (χ2 - γ / 2 * χ1 x) x :=
    hχ1.sub ((hχ x).const_mul (γ / 2))
  convert hE.mul hF using 1
  have e2 : Real.exp (γ * x) * Real.exp (-γ * x / 2) = Real.exp (γ * x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show Real.exp (γ * x) * (Real.exp (-γ * x / 2) * χ2
      - γ ^ 2 / 4 * (Real.exp (-γ * x / 2) * χ x))
      = (Real.exp (γ * x) * Real.exp (-γ * x / 2)) * (χ2 - γ ^ 2 / 4 * χ x) by ring, e2]
  ring

/-- Ableitung von `f = e^{-gamma alpha/2} chi`: `f' = e^{-gamma alpha/2}(chi' - (gamma/2) chi)`. -/
theorem rescaled_derivative (γ : ℝ) (χ χ1 : ℝ → ℝ) (x : ℝ) (hχ : HasDerivAt χ (χ1 x) x) :
    HasDerivAt (fun y => Real.exp (-γ * y / 2) * χ y)
      (Real.exp (-γ * x / 2) * (χ1 x - γ / 2 * χ x)) x := by
  have hE : HasDerivAt (fun y => Real.exp (-γ * y / 2)) (Real.exp (-γ * x / 2) * (-γ / 2)) x := by
    have h := ((hasDerivAt_id x).const_mul (-γ)).div_const 2
    simp only [id, mul_one] at h
    exact h.exp
  convert hE.mul hχ using 1
  ring

end

end KonformeOperatorordnung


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
