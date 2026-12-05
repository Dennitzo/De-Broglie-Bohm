import Lean
import Mathlib
/-
Beweis: Explizite Gaußlösung einer Feldmode: Zentrum, gequetschte Breite und Energie
Kapitel: 4
Baut auf: Quantenfeld/QuantumFieldDynamics
Aussage: Für omega größer 0 lösen mu(t) = mu0 cos(omega t) + (p0/omega) sin(omega t) und p(t) = p0 cos(omega t) - omega mu0 sin(omega t) die Gleichungen mu' = p, p' = -omega^2 mu mit erhaltener klassischer Energie; die gequetschte Breite sigma(t)^2 = (e^{2r} cos^2 + e^{-2r} sin^2)/(2 omega) ist positiv, hat sigma(0) = e^r/sqrt(2 omega) und sigma'(0) = 0 und löst die Ermakov-Gleichung sigma'' + omega^2 sigma = 1/(4 sigma^3); beide Schreibweisen des Gaußzustands stimmen überein, die Dichte ist normiert, und der Energieerwartungswert ist (p0^2 + omega^2 mu0^2)/2 + (omega/2) cosh(2r) mit Anregungsenergie omega sinh^2 r der Breite.
-/



namespace GaussBreite

open Complex

noncomputable section

/-- Klassisches Zentrum und Impuls. -/
def mu (omega mu0 p0 t : ℝ) : ℝ := mu0*Real.cos (omega*t) + p0/omega*Real.sin (omega*t)
def pk (omega mu0 p0 t : ℝ) : ℝ := p0*Real.cos (omega*t) - omega*mu0*Real.sin (omega*t)

theorem mu_hasDerivAt (omega mu0 p0 t : ℝ) (hw : omega ≠ 0) :
    HasDerivAt (mu omega mu0 p0) (pk omega mu0 p0 t) t := by
  have hl : HasDerivAt (fun u => omega*u) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  have h := (hl.cos.const_mul mu0).add (hl.sin.const_mul (p0/omega))
  convert h using 1
  unfold pk; field_simp; ring

theorem pk_hasDerivAt (omega mu0 p0 t : ℝ) :
    HasDerivAt (pk omega mu0 p0) (-omega^2*mu omega mu0 p0 t) t := by
  have hl : HasDerivAt (fun u => omega*u) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  have h := (hl.cos.const_mul p0).sub (hl.sin.const_mul (omega*mu0))
  convert h using 1
  by_cases hw : omega = 0
  · subst hw; simp
  · unfold mu; field_simp; ring

/-- Klassische Energie des Zentrums ist erhalten. -/
theorem klassische_energie (omega mu0 p0 t : ℝ) (hw : omega ≠ 0) :
    (pk omega mu0 p0 t)^2 + omega^2*(mu omega mu0 p0 t)^2 = p0^2 + omega^2*mu0^2 := by
  have hcs := Real.sin_sq_add_cos_sq (omega*t)
  unfold pk mu
  field_simp
  linear_combination (p0^2 + omega^2*mu0^2) * hcs

/-- Quadrat der gequetschten Breite. -/
def s2 (omega r t : ℝ) : ℝ :=
  (Real.exp (2*r)*(Real.cos (omega*t))^2 + Real.exp (-2*r)*(Real.sin (omega*t))^2)/(2*omega)

/-- Gequetschte Breite. -/
def sigma (omega r t : ℝ) : ℝ := Real.sqrt (s2 omega r t)

theorem s2_pos (omega r t : ℝ) (hw : 0 < omega) : 0 < s2 omega r t := by
  unfold s2
  have hcs := Real.sin_sq_add_cos_sq (omega*t)
  have h1 : 0 < Real.exp (2*r) := Real.exp_pos _
  have h2 : 0 < Real.exp (-2*r) := Real.exp_pos _
  have hc : 0 ≤ (Real.cos (omega*t))^2 := sq_nonneg _
  have hs : 0 ≤ (Real.sin (omega*t))^2 := sq_nonneg _
  apply div_pos _ (by positivity)
  by_cases hc0 : Real.cos (omega*t) = 0
  · have : (Real.sin (omega*t))^2 = 1 := by rw [hc0] at hcs; linarith
    rw [this]; positivity
  · have : 0 < (Real.cos (omega*t))^2 := by positivity
    positivity

theorem sigma_pos (omega r t : ℝ) (hw : 0 < omega) : 0 < sigma omega r t :=
  Real.sqrt_pos.mpr (s2_pos omega r t hw)

/-- Anfangsbreite sigma(0) = e^r / sqrt(2 omega). -/
theorem sigma_null (omega r : ℝ) (hw : 0 < omega) :
    sigma omega r 0 = Real.exp r / Real.sqrt (2*omega) := by
  unfold sigma s2
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 2*omega)]
  congr 1
  have : Real.exp (2*r) = (Real.exp r)^2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [this]; simp [Real.sqrt_sq (le_of_lt (Real.exp_pos r))]

/-- Erste und zweite Zeitableitung von sigma^2. -/
def s2d (omega r t : ℝ) : ℝ :=
  (Real.exp (-2*r) - Real.exp (2*r))*Real.cos (omega*t)*Real.sin (omega*t)

def s2dd (omega r t : ℝ) : ℝ :=
  (Real.exp (-2*r) - Real.exp (2*r))*omega*((Real.cos (omega*t))^2 - (Real.sin (omega*t))^2)

theorem s2_hasDerivAt (omega r t : ℝ) (hw : omega ≠ 0) :
    HasDerivAt (s2 omega r) (s2d omega r t) t := by
  have hl : HasDerivAt (fun u => omega*u) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  have h := (((hl.cos.pow 2).const_mul (Real.exp (2*r))).add
    ((hl.sin.pow 2).const_mul (Real.exp (-2*r)))).div_const (2*omega)
  convert h using 1
  unfold s2d; field_simp; ring

theorem s2d_hasDerivAt (omega r t : ℝ) :
    HasDerivAt (s2d omega r) (s2dd omega r t) t := by
  have hl : HasDerivAt (fun u => omega*u) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  have h := (hl.cos.fun_mul hl.sin).const_mul (Real.exp (-2*r) - Real.exp (2*r))
  convert h using 1
  · funext u; unfold s2d; ring
  · unfold s2dd; ring

/-- Die Breite startet mit verschwindender Geschwindigkeit. -/
theorem s2d_null (omega r : ℝ) : s2d omega r 0 = 0 := by
  simp [s2d]

/-- Invariante 2 s s'' - s'^2 + 4 omega^2 s^2 = 1. -/
theorem invariante (omega r t : ℝ) (hw : omega ≠ 0) :
    2*s2 omega r t*s2dd omega r t - (s2d omega r t)^2 + 4*omega^2*(s2 omega r t)^2 = 1 := by
  have hcs : (Real.cos (omega*t))^2 + (Real.sin (omega*t))^2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hAB : Real.exp (2*r)*Real.exp (-(2*r)) = 1 := by
    rw [← Real.exp_add]; simp
  have hn : Real.exp (-2*r) = Real.exp (-(2*r)) := by ring_nf
  unfold s2 s2d s2dd
  rw [hn]
  field_simp
  linear_combination 4*(((Real.cos (omega*t))^2 + (Real.sin (omega*t))^2)^2 * hAB +
    ((Real.cos (omega*t))^2 + (Real.sin (omega*t))^2 + 1) * hcs)

/-- Geschwindigkeit der Breite. -/
def sigmad (omega r t : ℝ) : ℝ := s2d omega r t/(2*sigma omega r t)

theorem sigma_hasDerivAt (omega r t : ℝ) (hw : 0 < omega) :
    HasDerivAt (sigma omega r) (sigmad omega r t) t := by
  have h := (s2_hasDerivAt omega r t (ne_of_gt hw)).sqrt (ne_of_gt (s2_pos omega r t hw))
  exact h

theorem sigmad_null (omega r : ℝ) : sigmad omega r 0 = 0 := by
  simp [sigmad, s2d_null]

/-- Die gequetschte Breite löst die Ermakov-Gleichung. -/
theorem ermakov (omega r t : ℝ) (hw : 0 < omega) :
    ∃ sdd, HasDerivAt (sigmad omega r) sdd t ∧
      sdd + omega^2*sigma omega r t = 1/(4*(sigma omega r t)^3) := by
  have hR := sigma_pos omega r t hw
  have hR2 : (sigma omega r t)^2 = s2 omega r t :=
    Real.sq_sqrt (le_of_lt (s2_pos omega r t hw))
  have hden : HasDerivAt (fun u => 2*sigma omega r u) (2*sigmad omega r t) t :=
    (sigma_hasDerivAt omega r t hw).const_mul 2
  have hne : 2*sigma omega r t ≠ 0 := by positivity
  have h := (s2d_hasDerivAt omega r t).div hden hne
  refine ⟨_, h, ?_⟩
  have hinv := invariante omega r t (ne_of_gt hw)
  rw [← hR2] at hinv
  unfold sigmad
  field_simp
  linear_combination 4 * hinv

/-- Beide Schreibweisen des Exponenten stimmen überein. -/
theorem zwei_schreibweisen (sig b p theta y : ℝ) (hs : sig ≠ 0) :
    -(((1/(2*sig^2) : ℝ) : ℂ) - I*b)*(y:ℂ)^2/2 + I*((p:ℂ)*y + theta) =
      ((-(y^2/(4*sig^2)) : ℝ) : ℂ) + I*((b/2*y^2 + p*y + theta : ℝ) : ℂ) := by
  push_cast
  field_simp
  ring

/-- Normierung der Gaußdichte (2 pi sigma^2)^{-1/2} exp(-(x-mu)^2/(2 sigma^2)). -/
theorem normiert (mu0 sig : ℝ) (hs : 0 < sig) :
    ∫ x, (2*Real.pi*sig^2)^(-(1/2:ℝ)) * Real.exp (-(x-mu0)^2/(2*sig^2)) = 1 := by
  rw [MeasureTheory.integral_const_mul]
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := MeasureTheory.volume) (fun x => Real.exp (-(1/(2*sig^2))*x^2)) mu0
  have hrw : (fun x => Real.exp (-(x-mu0)^2/(2*sig^2))) =
      fun x => Real.exp (-(1/(2*sig^2))*(x-mu0)^2) := by
    funext x; congr 1; ring
  rw [hrw, h, integral_gaussian]
  have hp : 0 < 2*Real.pi*sig^2 := by positivity
  have hq : Real.pi/(1/(2*sig^2)) = 2*Real.pi*sig^2 := by field_simp
  rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  norm_num

/-- Energieerwartungswert einer Mode. -/
def energie (omega mu p sig sd : ℝ) : ℝ :=
  (p^2 + omega^2*mu^2)/2 + (sd^2 + omega^2*sig^2 + 1/(4*sig^2))/2

/-- Polynomkern der Breitenenergie. -/
theorem breiten_polynom (A B X Y : ℝ) (hAB : A*B = 1) (hXY : X + Y = 1) :
    (B-A)^2*X*Y + (A*X+B*Y)^2 + 1 = (A+B)*(A*X+B*Y) := by
  linear_combination (A^2*X+B^2*Y-1)*hXY - (X+Y)*hAB

/-- Die Breitenenergie ist zu jeder Zeit (omega/2) cosh(2r). -/
theorem breiten_energie (omega r t : ℝ) (hw : 0 < omega) :
    ((sigmad omega r t)^2 + omega^2*(sigma omega r t)^2 + 1/(4*(sigma omega r t)^2))/2 =
      omega/2*Real.cosh (2*r) := by
  have hR2 : (sigma omega r t)^2 = s2 omega r t :=
    Real.sq_sqrt (le_of_lt (s2_pos omega r t hw))
  have hs := s2_pos omega r t hw
  have hp := breiten_polynom (Real.exp (2*r)) (Real.exp (-2*r))
    ((Real.cos (omega*t))^2) ((Real.sin (omega*t))^2)
    (by rw [← Real.exp_add]; simp) (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
  have hs2 : 2*omega*s2 omega r t =
      Real.exp (2*r)*(Real.cos (omega*t))^2 + Real.exp (-2*r)*(Real.sin (omega*t))^2 := by
    unfold s2; field_simp
  have hn : Real.exp (-(2*r)) = Real.exp (-2*r) := by ring_nf
  unfold sigmad
  rw [div_pow, mul_pow, hR2, Real.cosh_eq, hn]
  unfold s2d
  rw [← hs2] at hp
  generalize s2 omega r t = S at *
  generalize Real.exp (2*r) = A at *
  generalize Real.exp (-2*r) = B at *
  generalize Real.cos (omega*t) = c at *
  generalize Real.sin (omega*t) = n at *
  field_simp
  linear_combination hp

/-- Energieerwartungswert zu jeder Zeit: (p0^2 + omega^2 mu0^2)/2 + (omega/2) cosh(2r). -/
theorem energie_wert (omega mu0 p0 r t : ℝ) (hw : 0 < omega) :
    energie omega (mu omega mu0 p0 t) (pk omega mu0 p0 t) (sigma omega r t) (sigmad omega r t) =
      (p0^2 + omega^2*mu0^2)/2 + omega/2*Real.cosh (2*r) := by
  have hk := klassische_energie omega mu0 p0 t (ne_of_gt hw)
  have hb := breiten_energie omega r t hw
  unfold energie
  linear_combination hk/2 + hb

/-- Anregungsenergie der Breite über dem Vakuum: (omega/2) cosh(2r) - omega/2 = omega sinh^2 r. -/
theorem anregung (omega r : ℝ) :
    omega/2*Real.cosh (2*r) - omega/2 = omega*(Real.sinh r)^2 := by
  rw [Real.cosh_two_mul, Real.cosh_sq]
  ring

end

end GaussBreite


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
