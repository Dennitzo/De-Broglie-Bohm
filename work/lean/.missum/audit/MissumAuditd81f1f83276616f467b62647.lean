import Lean
import Mathlib
/-
Beweis: Vakuum, Zweizeitkorrelationen und kohärente Zustände einer Feldmode
Kapitel: 4
Baut auf: Quantenfeld/Gauss/GaussBreite; Quantenfeld/QuantumFieldDynamics
Aussage: Für r = 0 ist die Breite konstant sigma^2 = 1/(2 omega); im Vakuum (zusätzlich mu = p = 0) ist die Führungsgeschwindigkeit null und jede Bahn stationär, sodass die Bohmsche Zweizeitkorrelation E[q(t) q(s)] = 1/(2 omega) ist, während aus [q,p] = i, symmetrischem Erwartungswert von qp + pq gleich 0, <q^2> = 1/(2 omega) und <p^2> = omega/2 die Operatorkorrelation <q(t) q(s)> = exp(-i omega (t-s))/(2 omega) folgt; beide stimmen zu gleichen Zeiten überein und unterscheiden sich, sobald sin(omega (t-s)) ungleich 0 ist; im kohärenten Zustand ist q(t) = mu(t) + delta, und diese Bahn erfüllt die klassische Oszillatorgleichung genau für delta = 0.
-/



namespace VakuumKohaerent

open Complex MeasureTheory ProbabilityTheory

noncomputable section

/-- Quadrat der gequetschten Breite (wie in der Gaußlösung). -/
def s2 (omega r t : ℝ) : ℝ :=
  (Real.exp (2*r)*(Real.cos (omega*t))^2 + Real.exp (-2*r)*(Real.sin (omega*t))^2)/(2*omega)

/-- Ohne Quetschung ist die Breite konstant: sigma^2 = 1/(2 omega). -/
theorem breite_konstant (omega t : ℝ) : s2 omega 0 t = 1/(2*omega) := by
  unfold s2
  simp only [mul_zero, Real.exp_zero, one_mul]
  rw [Real.cos_sq_add_sin_sq]

/-- Geschwindigkeit von sigma^2 verschwindet ohne Quetschung. -/
theorem breite_stationaer (omega t : ℝ) :
    HasDerivAt (s2 omega 0) 0 t := by
  have h : s2 omega 0 = fun _ => 1/(2*omega) := by
    funext u; exact breite_konstant omega u
  rw [h]
  exact hasDerivAt_const t _

/-- Ableitung von sigma^2 (wie in der Gaußlösung). -/
def s2d (omega r t : ℝ) : ℝ :=
  (Real.exp (-2*r) - Real.exp (2*r))*Real.cos (omega*t)*Real.sin (omega*t)

/-- Vakuum: mit mu0 = p0 = 0 und r = 0 ist p(t) = 0 und b = sigma'/sigma = (sigma^2)'/(2 sigma^2) = 0,
also verschwindet die Führungsgeschwindigkeit p + b (q - mu) für jedes q. -/
theorem vakuum_geschwindigkeit (omega t q : ℝ) :
    (0*Real.cos (omega*t) - omega*0*Real.sin (omega*t)) +
      s2d omega 0 t/(2*s2 omega 0 t)*(q - (0*Real.cos (omega*t) + 0/omega*Real.sin (omega*t))) = 0 := by
  simp [s2d]

/-- Vakuum: die affine Bahn q(t) = mu(t) + (sigma(t)/sigma(0))(q0 - mu(0)) ist bei
mu = 0 und r = 0 stationär, q(t) = q0. -/
theorem vakuum_bahn (omega t q0 : ℝ) (hw : 0 < omega) :
    0 + Real.sqrt (s2 omega 0 t)/Real.sqrt (s2 omega 0 0)*(q0 - 0) = q0 := by
  rw [breite_konstant, breite_konstant]
  have : 0 < Real.sqrt (1/(2*omega)) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

/-- Bohmsche Zweizeitkorrelation im Vakuum: E[q(t) q(s)] = E[q0^2] = 1/(2 omega). -/
theorem bohm_korrelation (omega : ℝ) (hw : 0 < omega) :
    ∫ x, x * x ∂(gaussianReal 0 (Real.toNNReal (1/(2*omega)))) = 1/(2*omega) := by
  have hv := variance_of_integral_eq_zero (X := id)
    (μ := gaussianReal 0 (Real.toNNReal (1/(2*omega)))) aemeasurable_id integral_id_gaussianReal
  rw [variance_id_gaussianReal] at hv
  have hpos : (0:ℝ) ≤ 1/(2*omega) := by positivity
  rw [Real.coe_toNNReal _ hpos] at hv
  refine Eq.trans ?_ hv.symm
  congr 1
  funext x
  simp [pow_two]

/-- Vakuummomente aus Kommutator und Symmetrie: <qp> = i/2, <pq> = -i/2. -/
theorem vakuum_momente (qp pq : ℂ) (hkomm : qp - pq = I) (hsym : qp + pq = 0) :
    qp = I/2 ∧ pq = -I/2 := by
  constructor
  · linear_combination hkomm/2 + hsym/2
  · linear_combination hsym/2 - hkomm/2

/-- Heisenbergsche Operatorkorrelation:
q(t) = q cos(omega t) + p sin(omega t)/omega liefert <q(t) q(s)> = exp(-i omega (t-s))/(2 omega). -/
theorem operator_korrelation (omega t s : ℝ) (hw : omega ≠ 0) (qq pp qp pq : ℂ)
    (hqq : qq = 1/(2*omega)) (hpp : pp = omega/2) (hkomm : qp - pq = I) (hsym : qp + pq = 0) :
    (Real.cos (omega*t) : ℂ)*(Real.cos (omega*s))*qq +
        (Real.cos (omega*t) : ℂ)*(Real.sin (omega*s)/omega)*qp +
        (Real.sin (omega*t)/omega : ℂ)*(Real.cos (omega*s))*pq +
        (Real.sin (omega*t)/omega : ℂ)*(Real.sin (omega*s)/omega)*pp =
      Complex.exp (-(I*(omega*(t-s)))) / (2*omega) := by
  obtain ⟨hqp, hpq⟩ := vakuum_momente qp pq hkomm hsym
  rw [hqq, hpp, hqp, hpq]
  have hrw : -(I*((omega:ℂ)*((t:ℂ)-(s:ℂ)))) = ((-(omega*(t-s)) : ℝ) : ℂ)*I := by
    push_cast; ring
  rw [hrw, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hc : Real.cos (omega*(t-s)) = Real.cos (omega*t)*Real.cos (omega*s) +
      Real.sin (omega*t)*Real.sin (omega*s) := by
    rw [mul_sub, Real.cos_sub]
  have hsn : Real.sin (omega*(t-s)) = Real.sin (omega*t)*Real.cos (omega*s) -
      Real.cos (omega*t)*Real.sin (omega*s) := by
    rw [mul_sub, Real.sin_sub]
  rw [hc, hsn]
  have hwc : (omega:ℂ) ≠ 0 := by exact_mod_cast hw
  push_cast
  field_simp
  ring

/-- Gleichzeitig stimmen beide Korrelationen überein. -/
theorem gleichzeitig (omega t : ℝ) :
    Complex.exp (-(I*(omega*(t-t)))) / (2*omega) = ((1/(2*omega) : ℝ) : ℂ) := by
  simp

/-- Für sin(omega (t-s)) ungleich 0 weicht die Operatorkorrelation von der
Bohmschen Zweizeitkorrelation ab. -/
theorem verschieden (omega t s : ℝ) (hw : 0 < omega) (hsin : Real.sin (omega*(t-s)) ≠ 0) :
    Complex.exp (-(I*(omega*(t-s)))) / (2*omega) ≠ ((1/(2*omega) : ℝ) : ℂ) := by
  intro h
  have hi := congrArg Complex.im h
  have hrw : -(I*((omega:ℂ)*((t:ℂ)-(s:ℂ)))) = ((-(omega*(t-s)) : ℝ) : ℂ)*I := by
    push_cast; ring
  rw [hrw] at hi
  have hden : ((2:ℂ)*(omega:ℂ)) = ((2*omega : ℝ) : ℂ) := by push_cast; ring
  rw [hden, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im,
    Real.sin_neg] at hi
  have hw2 : 2*omega ≠ 0 := by positivity
  apply hsin
  field_simp at hi
  linarith

/-- Klassisches Zentrum. -/
def mu (omega mu0 p0 t : ℝ) : ℝ := mu0*Real.cos (omega*t) + p0/omega*Real.sin (omega*t)

/-- Kohärente Bahn q(t) = mu(t) + delta: Geschwindigkeit und Beschleunigung. -/
theorem kohaerent_beschleunigung (omega mu0 p0 delta t : ℝ) (hw : omega ≠ 0) :
    HasDerivAt (fun u => mu omega mu0 p0 u + delta)
      (p0*Real.cos (omega*t) - omega*mu0*Real.sin (omega*t)) t ∧
    HasDerivAt (fun u => p0*Real.cos (omega*u) - omega*mu0*Real.sin (omega*u))
      (-omega^2*(mu omega mu0 p0 t + delta) + omega^2*delta) t := by
  have hl : HasDerivAt (fun u => omega*u) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  constructor
  · have h := ((hl.cos.const_mul mu0).add (hl.sin.const_mul (p0/omega))).add_const delta
    convert h using 1
    field_simp; ring
  · have h := (hl.cos.const_mul p0).sub (hl.sin.const_mul (omega*mu0))
    convert h using 1
    unfold mu; field_simp; ring

/-- Die Quantenkraft im kohärenten Zustand: mit sigma^2 = 1/(2 omega) ist
(q - mu)/(4 sigma^4) = omega^2 delta, also stimmt die Bohmsche Beschleunigung
-omega^2 q + (q - mu)/(4 sigma^4) mit der berechneten überein. -/
theorem kohaerent_quantenkraft (omega sig delta : ℝ) (hw : 0 < omega)
    (hs : sig^2 = 1/(2*omega)) :
    delta/(4*sig^4) = omega^2*delta := by
  have h4 : sig^4 = (sig^2)^2 := by ring
  rw [h4, hs]
  field_simp
  ring

/-- Nur die Zentrumsbahn delta = 0 erfüllt die klassische Oszillatorgleichung. -/
theorem nur_zentrum_klassisch (omega mu0 p0 delta t : ℝ) (hw : omega ≠ 0) :
    (-omega^2*(mu omega mu0 p0 t + delta) + omega^2*delta =
        -omega^2*(mu omega mu0 p0 t + delta)) ↔ delta = 0 := by
  constructor
  · intro h
    have h2 : omega^2*delta = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3) hw
    · exact h3
  · rintro rfl; ring

end

end VakuumKohaerent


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
