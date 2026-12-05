import Lean
import Mathlib
/-
Beweis: Galerkin-Projektionen der Impulsconstraint im getrimmten konformen Modell
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KettenKlammer
Aussage: Für den Trimmansatz alpha = a_0 + a_1 sin + a_c cos, phi = c + q sin, P = P_0 + 2P_1 sin + 2P_c cos, p = p_0 + 2p_q sin sind die Doppelnormierungen kanonisch (Mittel von P alpha-Punkt und p phi-Punkt), das Residual r = P'/3 - p phi' ist exakt (2P_1/3 - p_0 q) cos - (2P_c/3) sin - p_q q sin 2theta mit Galerkin-Projektionen 0, -P_c/3, P_1/3 - p_0 q/2 und einem zu allen Testfunktionen orthogonalen sin 2theta-Rest, das Residual der korrigierten Constraint -H_theta mit H_theta = -P'/3 + P alpha' + p phi' hat die Projektionen b_1 P_1 - a_1 P_c, -P_c/3 + P_0 b_1/2, P_1/3 - (P_0 a_1 + p_0 q)/2, jedes Mittel von g(sin) cos verschwindet, das kinetische Mittel von exp(z sin) P^2 zerfällt in P_0^2 M_0 + 4 P_0 P_1 M_1 + 4 P_1^2 M_2 + 4 P_c^2 M_C, und in jeder Poisson-Algebra der zehn kanonischen Polynomkoordinaten gilt {C_s, H} = (1/3) d H/d alpha_c sowie {C_c, H} = -(1/3) d H/d alpha_1 + (q/2) d H/d c - (p_0/2) d H/d p_q.
-/



/-!
Galerkin-Projektionen des getrimmten Modells (Abschnitt 19.7)

Mittelung: mittel f = (1/(2 pi)) Integral von 0 bis 2 pi. Der Kernsatz `mittel_kubisch`
mittelt jedes trigonometrische Polynom vom Grad hoechstens drei in sin und cos exakt;
alle Projektionen dieses Abschnitts sind von dieser Art, weil die Constraintdichte
quadratisch in den Moden ist und die Testfunktion linear.

Zwei Residuen werden projiziert:
* das der Vergleichsconstraint ohne konformen Geometrieterm, r = P'/3 - p phi'
  (so gedruckt in den Abschnitten 19.7 bis 19.10),
* das der korrigierten Constraint aus Abschnitt 19.6, r = -H_theta mit
  H_theta = -P'/3 + P alpha' + p phi'.

Die Bessel-Identifikation der Mittel M_0 = I_0, M_1 = I_1, M_2 = (I_0+I_2)/2 und
M_C = (I_0-I_2)/2 ist nicht Gegenstand dieser Datei; formalisiert ist die
Zerlegung des kinetischen Mittels in diese Mittel und das Paritaetslemma, aus dem das
Verschwinden aller gemischten cos-Terme folgt.
-/

noncomputable section

open Real

namespace TrimmGalerkin

/-- Mittel ueber eine Periode. -/
def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

/-- Exaktes Integral eines kubischen trigonometrischen Polynoms ueber eine Periode. -/
theorem integral_kubisch (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, (a0 + a1 * sin θ + a2 * cos θ + a3 * sin θ ^ 2 + a4 * (sin θ * cos θ)
      + a5 * cos θ ^ 2 + a6 * sin θ ^ 3 + a7 * (sin θ ^ 2 * cos θ) + a8 * (sin θ * cos θ ^ 2)
      + a9 * cos θ ^ 3) = 2 * π * a0 + π * a3 + π * a5 := by
  set F : ℝ → ℝ := fun θ => a0 * θ - a1 * cos θ + a2 * sin θ + a3 * ((θ - sin θ * cos θ) / 2)
      + a4 * (sin θ ^ 2 / 2) + a5 * ((θ + sin θ * cos θ) / 2) + a6 * (-cos θ + cos θ ^ 3 / 3)
      + a7 * (sin θ ^ 3 / 3) - a8 * (cos θ ^ 3 / 3) + a9 * (sin θ - sin θ ^ 3 / 3) with hF
  have hd : ∀ θ, HasDerivAt F (a0 + a1 * sin θ + a2 * cos θ + a3 * sin θ ^ 2
      + a4 * (sin θ * cos θ) + a5 * cos θ ^ 2 + a6 * sin θ ^ 3 + a7 * (sin θ ^ 2 * cos θ)
      + a8 * (sin θ * cos θ ^ 2) + a9 * cos θ ^ 3) θ := by
    intro θ
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have hi := hasDerivAt_id θ
    have h := (((((((((hi.const_mul a0).sub (hc.const_mul a1)).add (hs.const_mul a2)).add
      (((hi.sub (hs.mul hc)).div_const 2).const_mul a3)).add
      (((hs.pow 2).div_const 2).const_mul a4)).add
      (((hi.add (hs.mul hc)).div_const 2).const_mul a5)).add
      ((hc.neg.add ((hc.pow 3).div_const 3)).const_mul a6)).add
      (((hs.pow 3).div_const 3).const_mul a7)).sub (((hc.pow 3).div_const 3).const_mul a8)).add
      ((hs.sub ((hs.pow 3).div_const 3)).const_mul a9)
    convert h using 1
    linear_combination (a3 / 2 + a5 / 2 + a6 * sin θ + a9 * cos θ) * sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [hF, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

/-- Mittel eines kubischen trigonometrischen Polynoms: nur Konstante und die Quadrate
tragen bei, `<sin^2> = <cos^2> = 1/2`. -/
theorem mittel_kubisch (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    mittel (fun θ => a0 + a1 * sin θ + a2 * cos θ + a3 * sin θ ^ 2 + a4 * (sin θ * cos θ)
      + a5 * cos θ ^ 2 + a6 * sin θ ^ 3 + a7 * (sin θ ^ 2 * cos θ) + a8 * (sin θ * cos θ ^ 2)
      + a9 * cos θ ^ 3) = a0 + (a3 + a5) / 2 := by
  unfold mittel
  rw [integral_kubisch]
  field_simp
  ring

/-! Felder des Trimmansatzes und ihre Ableitungen -/

def alphaT (a0 a1 ac θ : ℝ) : ℝ := a0 + a1 * sin θ + ac * cos θ
def PT (P0 P1 Pc θ : ℝ) : ℝ := P0 + 2 * P1 * sin θ + 2 * Pc * cos θ
def phiT (c q θ : ℝ) : ℝ := c + q * sin θ
def pT (p0 pq θ : ℝ) : ℝ := p0 + 2 * pq * sin θ

theorem alphaT_deriv (a0 a1 ac θ : ℝ) :
    HasDerivAt (alphaT a0 a1 ac) (a1 * cos θ - ac * sin θ) θ := by
  have h := ((hasDerivAt_const θ a0).add ((Real.hasDerivAt_sin θ).const_mul a1)).add
    ((Real.hasDerivAt_cos θ).const_mul ac)
  convert h using 1
  ring

theorem PT_deriv (P0 P1 Pc θ : ℝ) :
    HasDerivAt (PT P0 P1 Pc) (2 * P1 * cos θ - 2 * Pc * sin θ) θ := by
  have h := ((hasDerivAt_const θ P0).add ((Real.hasDerivAt_sin θ).const_mul (2 * P1))).add
    ((Real.hasDerivAt_cos θ).const_mul (2 * Pc))
  convert h using 1
  ring

theorem phiT_deriv (c q θ : ℝ) : HasDerivAt (phiT c q) (q * cos θ) θ := by
  have h := (hasDerivAt_const θ c).add ((Real.hasDerivAt_sin θ).const_mul q)
  convert h using 1
  ring

/-! Doppelnormierung: die Mittel der Einsformen sind kanonisch -/

theorem doppelnormierung_geometrie (P0 P1 Pc d0 d1 dc : ℝ) :
    mittel (fun θ => PT P0 P1 Pc θ * (d0 + d1 * sin θ + dc * cos θ))
      = P0 * d0 + P1 * d1 + Pc * dc := by
  have h : (fun θ => PT P0 P1 Pc θ * (d0 + d1 * sin θ + dc * cos θ)) = fun θ =>
      P0 * d0 + (P0 * d1 + 2 * P1 * d0) * sin θ + (P0 * dc + 2 * Pc * d0) * cos θ
      + (2 * P1 * d1) * sin θ ^ 2 + (2 * P1 * dc + 2 * Pc * d1) * (sin θ * cos θ)
      + (2 * Pc * dc) * cos θ ^ 2 + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ)
      + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold PT
    ring
  rw [h, mittel_kubisch]
  ring

theorem doppelnormierung_materie (p0 pq dc dq : ℝ) :
    mittel (fun θ => pT p0 pq θ * (dc + dq * sin θ)) = p0 * dc + pq * dq := by
  have h : (fun θ => pT p0 pq θ * (dc + dq * sin θ)) = fun θ =>
      p0 * dc + (p0 * dq + 2 * pq * dc) * sin θ + 0 * cos θ + (2 * pq * dq) * sin θ ^ 2
      + 0 * (sin θ * cos θ) + 0 * cos θ ^ 2 + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ)
      + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold pT
    ring
  rw [h, mittel_kubisch]
  ring

/-! Vergleichsresidual r = P'/3 - p phi' (Druckfassung der Abschnitte 19.7 bis 19.10) -/

def rAlt (P1 Pc p0 pq q θ : ℝ) : ℝ :=
  (2 * P1 * cos θ - 2 * Pc * sin θ) / 3 - pT p0 pq θ * (q * cos θ)

/-- Exakte Fourierform des Vergleichsresiduals: der sin 2theta-Anteil `-p_q q` liegt
ausserhalb des getrimmten Testraums. -/
theorem rAlt_fourier (P1 Pc p0 pq q θ : ℝ) :
    rAlt P1 Pc p0 pq q θ
      = (2 / 3 * P1 - p0 * q) * cos θ - 2 / 3 * Pc * sin θ - pq * q * sin (2 * θ) := by
  unfold rAlt pT
  rw [sin_two_mul]
  ring

theorem rAlt_mittel (P1 Pc p0 pq q : ℝ) : mittel (rAlt P1 Pc p0 pq q) = 0 := by
  have h : rAlt P1 Pc p0 pq q = fun θ =>
      0 + (-(2 / 3 * Pc)) * sin θ + (2 / 3 * P1 - p0 * q) * cos θ + 0 * sin θ ^ 2
      + (-(2 * pq * q)) * (sin θ * cos θ) + 0 * cos θ ^ 2 + 0 * sin θ ^ 3
      + 0 * (sin θ ^ 2 * cos θ) + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold rAlt pT
    ring
  rw [h, mittel_kubisch]
  ring

theorem rAlt_proj_sin (P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => rAlt P1 Pc p0 pq q θ * sin θ) = -(1 / 3) * Pc := by
  have h : (fun θ => rAlt P1 Pc p0 pq q θ * sin θ) = fun θ =>
      0 + 0 * sin θ + 0 * cos θ + (-(2 / 3 * Pc)) * sin θ ^ 2
      + (2 / 3 * P1 - p0 * q) * (sin θ * cos θ) + 0 * cos θ ^ 2 + 0 * sin θ ^ 3
      + (-(2 * pq * q)) * (sin θ ^ 2 * cos θ) + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold rAlt pT
    ring
  rw [h, mittel_kubisch]
  ring

theorem rAlt_proj_cos (P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => rAlt P1 Pc p0 pq q θ * cos θ) = 1 / 3 * P1 - 1 / 2 * (p0 * q) := by
  have h : (fun θ => rAlt P1 Pc p0 pq q θ * cos θ) = fun θ =>
      0 + 0 * sin θ + 0 * cos θ + 0 * sin θ ^ 2 + (-(2 / 3 * Pc)) * (sin θ * cos θ)
      + (2 / 3 * P1 - p0 * q) * cos θ ^ 2 + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ)
      + (-(2 * pq * q)) * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold rAlt pT
    ring
  rw [h, mittel_kubisch]
  ring

/-- Der sin 2theta-Anteil ist zu allen drei Testfunktionen orthogonal; die Galerkin-
Projektion kann ihn nicht absorbieren. -/
theorem sin_zwei_orthogonal :
    mittel (fun θ => sin (2 * θ)) = 0 ∧ mittel (fun θ => sin (2 * θ) * sin θ) = 0 ∧
      mittel (fun θ => sin (2 * θ) * cos θ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun θ => sin (2 * θ)) = fun θ =>
        0 + 0 * sin θ + 0 * cos θ + 0 * sin θ ^ 2 + 2 * (sin θ * cos θ) + 0 * cos θ ^ 2
        + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ) + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
      funext θ
      rw [sin_two_mul]
      ring
    rw [h, mittel_kubisch]
    ring
  · have h : (fun θ => sin (2 * θ) * sin θ) = fun θ =>
        0 + 0 * sin θ + 0 * cos θ + 0 * sin θ ^ 2 + 0 * (sin θ * cos θ) + 0 * cos θ ^ 2
        + 0 * sin θ ^ 3 + 2 * (sin θ ^ 2 * cos θ) + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
      funext θ
      rw [sin_two_mul]
      ring
    rw [h, mittel_kubisch]
    ring
  · have h : (fun θ => sin (2 * θ) * cos θ) = fun θ =>
        0 + 0 * sin θ + 0 * cos θ + 0 * sin θ ^ 2 + 0 * (sin θ * cos θ) + 0 * cos θ ^ 2
        + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ) + 2 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
      funext θ
      rw [sin_two_mul]
      ring
    rw [h, mittel_kubisch]
    ring

/-- Auf der schwachen Constraintflaeche `P_1 = 3 p_0 q / 2` werden die gemischten
Terme der projizierten Hamilton-Constraint zu `6 P_0 p_0 q` und `9 p_0^2 q^2`. -/
theorem auf_flaeche (P0 P1 p0 q : ℝ) (h : 1 / 3 * P1 - 1 / 2 * (p0 * q) = 0) :
    4 * P0 * P1 = 6 * P0 * p0 * q ∧ 4 * P1 ^ 2 = 9 * p0 ^ 2 * q ^ 2 := by
  have hP : P1 = 3 / 2 * (p0 * q) := by linarith
  subst hP
  constructor <;> ring

/-! Korrigierte Constraint H_theta = -P'/3 + P alpha' + p phi' (Abschnitt 19.6) -/

def hTheta (a1 b1 P0 P1 Pc p0 pq q θ : ℝ) : ℝ :=
  -((2 * P1 * cos θ - 2 * Pc * sin θ) / 3) + PT P0 P1 Pc θ * (a1 * cos θ - b1 * sin θ)
    + pT p0 pq θ * (q * cos θ)

/-- Die Dichte ist die Constraint der Feldableitungen des Trimmansatzes. -/
theorem hTheta_aus_feldern (a0 a1 b1 P0 P1 Pc c q p0 pq θ P' α' φ' : ℝ)
    (hP : HasDerivAt (PT P0 P1 Pc) P' θ) (hα : HasDerivAt (alphaT a0 a1 b1) α' θ)
    (hφ : HasDerivAt (phiT c q) φ' θ) :
    -(1 / 3) * P' + PT P0 P1 Pc θ * α' + pT p0 pq θ * φ' = hTheta a1 b1 P0 P1 Pc p0 pq q θ := by
  rw [hP.unique (PT_deriv P0 P1 Pc θ), hα.unique (alphaT_deriv a0 a1 b1 θ),
    hφ.unique (phiT_deriv c q θ)]
  unfold hTheta
  ring

theorem korr_mittel (a1 b1 P0 P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ) = b1 * P1 - a1 * Pc := by
  have h : (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ) = fun θ =>
      0 + (2 / 3 * Pc + P0 * b1) * sin θ + (-(2 / 3 * P1) - P0 * a1 - p0 * q) * cos θ
      + (2 * P1 * b1) * sin θ ^ 2 + (-(2 * P1 * a1) + 2 * Pc * b1 - 2 * pq * q) * (sin θ * cos θ)
      + (-(2 * Pc * a1)) * cos θ ^ 2 + 0 * sin θ ^ 3 + 0 * (sin θ ^ 2 * cos θ)
      + 0 * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold hTheta PT pT
    ring
  rw [h, mittel_kubisch]
  ring

theorem korr_proj_sin (a1 b1 P0 P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ * sin θ)
      = -(1 / 3) * Pc + 1 / 2 * (P0 * b1) := by
  have h : (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ * sin θ) = fun θ =>
      0 + 0 * sin θ + 0 * cos θ + (2 / 3 * Pc + P0 * b1) * sin θ ^ 2
      + (-(2 / 3 * P1) - P0 * a1 - p0 * q) * (sin θ * cos θ) + 0 * cos θ ^ 2
      + (2 * P1 * b1) * sin θ ^ 3
      + (-(2 * P1 * a1) + 2 * Pc * b1 - 2 * pq * q) * (sin θ ^ 2 * cos θ)
      + (-(2 * Pc * a1)) * (sin θ * cos θ ^ 2) + 0 * cos θ ^ 3 := by
    funext θ
    unfold hTheta PT pT
    ring
  rw [h, mittel_kubisch]
  ring

theorem korr_proj_cos (a1 b1 P0 P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ * cos θ)
      = 1 / 3 * P1 - 1 / 2 * (P0 * a1 + p0 * q) := by
  have h : (fun θ => -hTheta a1 b1 P0 P1 Pc p0 pq q θ * cos θ) = fun θ =>
      0 + 0 * sin θ + 0 * cos θ + 0 * sin θ ^ 2 + (2 / 3 * Pc + P0 * b1) * (sin θ * cos θ)
      + (-(2 / 3 * P1) - P0 * a1 - p0 * q) * cos θ ^ 2 + 0 * sin θ ^ 3
      + (2 * P1 * b1) * (sin θ ^ 2 * cos θ)
      + (-(2 * P1 * a1) + 2 * Pc * b1 - 2 * pq * q) * (sin θ * cos θ ^ 2)
      + (-(2 * Pc * a1)) * cos θ ^ 3 := by
    funext θ
    unfold hTheta PT pT
    ring
  rw [h, mittel_kubisch]
  ring

/-- Auf der Scheibe b_1 = 0 unterscheiden sich die Modelle im Mittelwertelement genau um
`-a_1 P_c = 3 a_1 C_s` mit der Vergleichsprojektion `C_s = -P_c/3`. -/
theorem mittelwert_differenz (a1 P0 P1 Pc p0 pq q : ℝ) :
    mittel (fun θ => -hTheta a1 0 P0 P1 Pc p0 pq q θ) - mittel (rAlt P1 Pc p0 pq q)
      = 3 * a1 * (-(1 / 3) * Pc) := by
  rw [korr_mittel, rAlt_mittel]
  ring

/-! Paritaetslemma und kinetisches Mittel -/

/-- Jedes Mittel der Form g(sin theta) cos theta verschwindet; mit g(u) = exp(z u) F(u)
ist das die in Abschnitt 19.7 (iii) benutzte Paritaetsaussage. -/
theorem paritaet (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0:ℝ)..2 * π, g (sin θ) * cos θ = 0 := by
  have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * π) (f := sin) (f' := cos)
    (g := g) (fun x _ => Real.hasDerivAt_sin x) (by fun_prop) hg
  simpa [sin_two_pi] using this

theorem paritaet_exp (z : ℝ) (F : ℝ → ℝ) (hF : Continuous F) :
    mittel (fun θ => exp (z * sin θ) * F (sin θ) * cos θ) = 0 := by
  unfold mittel
  rw [paritaet (fun u => exp (z * u) * F u) (by fun_prop)]
  simp

def M0 (z : ℝ) : ℝ := mittel (fun θ => exp (z * sin θ))
def M1 (z : ℝ) : ℝ := mittel (fun θ => exp (z * sin θ) * sin θ)
def M2 (z : ℝ) : ℝ := mittel (fun θ => exp (z * sin θ) * sin θ ^ 2)
def MC (z : ℝ) : ℝ := mittel (fun θ => exp (z * sin θ) * cos θ ^ 2)

theorem ii (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
  hf.intervalIntegrable _ _

/-- Die Mittel erfuellen `M_2 + M_C = M_0` (in Bessel-Schreibweise
`(I_0+I_2)/2 + (I_0-I_2)/2 = I_0`). -/
theorem M2_add_MC (z : ℝ) : M2 z + MC z = M0 z := by
  unfold M2 MC M0 mittel
  rw [← add_div, ← intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop))]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only
  have := sin_sq_add_cos_sq θ
  linear_combination exp (z * sin θ) * this

/-- Kinetisches Mittel: die gemischten cos-Terme fallen nach dem Paritaetslemma weg. -/
theorem kinetik_mittel (z P0 P1 Pc : ℝ) :
    mittel (fun θ => exp (z * sin θ) * PT P0 P1 Pc θ ^ 2)
      = P0 ^ 2 * M0 z + 4 * P0 * P1 * M1 z + 4 * P1 ^ 2 * M2 z + 4 * Pc ^ 2 * MC z := by
  have hpar := paritaet (fun u => exp (z * u) * (4 * P0 * Pc + 8 * P1 * Pc * u)) (by fun_prop)
  unfold M0 M1 M2 MC mittel
  have hsplit : (fun θ => exp (z * sin θ) * PT P0 P1 Pc θ ^ 2) = fun θ =>
      (((P0 ^ 2 * exp (z * sin θ) + 4 * P0 * P1 * (exp (z * sin θ) * sin θ))
        + 4 * P1 ^ 2 * (exp (z * sin θ) * sin θ ^ 2))
        + 4 * Pc ^ 2 * (exp (z * sin θ) * cos θ ^ 2))
        + exp (z * sin θ) * (4 * P0 * Pc + 8 * P1 * Pc * sin θ) * cos θ := by
    funext θ
    unfold PT
    ring
  rw [hsplit]
  rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpar]
  ring

end TrimmGalerkin

/-! Poisson-Klammern der Projektionen mit einer beliebigen Observablen -/

namespace TrimmKlammer

open MvPolynomial

/-- Observablenring: Polynome in den zehn kanonischen Koordinaten
`alpha_0, alpha_1, alpha_c, c, q` (Indices 0 bis 4) und `P_0, P_1, P_c, p_0, p_q`
(Indices 5 bis 9). -/
abbrev Obs := MvPolynomial (Fin 10) ℚ

def d (i : Fin 10) : Obs → Obs := fun p => (pderiv i) p

def pb (f g : Obs) : Obs :=
  (d 0 f * d 5 g - d 5 f * d 0 g) +
    (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) +
    (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

def Cs : Obs := C (-(1 / 3 : ℚ)) * X 7
def Cc : Obs := C (1 / 3 : ℚ) * X 6 - C (1 / 2 : ℚ) * X 8 * X 4

/-- `{C_s, H} = (1/3) dH/d alpha_c` fuer jede polynomiale Observable H. -/
theorem pb_Cs_beliebig (H : Obs) : pb Cs H = C (1 / 3 : ℚ) * d 2 H := by
  unfold pb Cs d
  simp only [pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply]
  simp only [Fin.reduceEq, if_false, if_true, zero_mul, add_zero, mul_zero, zero_add]
  rw [← sub_eq_zero]
  have : (C (1 / 3 : ℚ) : Obs) = -C (-(1 / 3 : ℚ)) := by rw [← map_neg]; norm_num
  rw [this]
  ring

/-- Der Sekundaerconstraint `D = {C_c, H}` als Ableitungsoperator:
`-(1/3) dH/d alpha_1 + (q/2) dH/dc - (p_0/2) dH/d p_q`. -/
theorem pb_Cc_beliebig (H : Obs) :
    pb Cc H = -(C (1 / 3 : ℚ) * d 1 H) + C (1 / 2 : ℚ) * X 4 * d 3 H
      - C (1 / 2 : ℚ) * X 8 * d 9 H := by
  unfold pb Cc d
  simp only [pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply, map_sub]
  simp only [Fin.reduceEq, if_false, if_true, zero_mul, add_zero, mul_zero, zero_add, mul_one,
    sub_zero, zero_sub]
  ring

end TrimmKlammer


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
