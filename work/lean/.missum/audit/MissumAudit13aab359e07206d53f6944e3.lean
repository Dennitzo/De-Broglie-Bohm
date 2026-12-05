import Lean
import Mathlib
/-
Beweis: Gaußlösung des Strahlungs-Minisuperspace und ihre Führung
Kapitel: 23
Baut auf: Basis/Gauss/GausspaketLoesung; Bounce/GravityBounce
Aussage: Für T_0 > 0, zeta = T_0 - iT und psi(a,T) = c zeta^(-1/2) exp(-a^2/zeta) gilt d_a psi = -(2a/zeta) psi, insbesondere die Neumannbedingung d_a psi(0,T) = 0, und psi löst i d_T psi = (1/4) d_a^2 psi; es ist |zeta|^2 = D = T_0^2 + T^2, |zeta^(-1/2)|^2 = 1/sqrt D, |exp(-a^2/zeta)|^2 = exp(-2 T_0 a^2/D), also für c = (8T_0/pi)^(1/4) die Dichte rho = sqrt(8T_0/(pi D)) exp(-2T_0 a^2/D), die auf a > 0 genau auf 1 normiert ist; die Phasenableitung ist Im(d_a psi/psi) = -2aT/D, die Führung -d_a S/2 also aT/D.
-/



namespace StrahlungsGauss

open Complex MeasureTheory

noncomputable section

/-- zeta(T) = T_0 - i T. -/
def zeta (T0 T : ℝ) : ℂ := (T0 : ℂ) - I * (T : ℂ)

def psi (c : ℂ) (T0 a T : ℝ) : ℂ :=
  c * zeta T0 T ^ (-(1 / 2 : ℂ)) * cexp (-(a : ℂ) ^ 2 / zeta T0 T)

theorem zeta_re (T0 T : ℝ) : (zeta T0 T).re = T0 := by simp [zeta]

theorem zeta_im (T0 T : ℝ) : (zeta T0 T).im = -T := by simp [zeta]

theorem zeta_ne_zero (T0 T : ℝ) (h : 0 < T0) : zeta T0 T ≠ 0 := by
  intro hz
  have := congrArg Complex.re hz
  rw [zeta_re] at this
  simp at this
  linarith

theorem zeta_slit (T0 T : ℝ) (h : 0 < T0) : zeta T0 T ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  rw [zeta_re]
  exact h

theorem zeta_hasDerivAt (T0 T : ℝ) : HasDerivAt (zeta T0) (-I) T := by
  have h := ((hasDerivAt_id T).ofReal_comp).const_mul I
  have h' : HasDerivAt (fun u : ℝ => I * (u : ℂ)) (I * 1) T := by simpa using h
  convert (h'.const_sub (T0 : ℂ)) using 1
  ring

/-- Ortsableitung d_a psi = -(2a/zeta) psi. -/
theorem psi_a (c : ℂ) (T0 a T : ℝ) :
    HasDerivAt (fun y : ℝ => psi c T0 y T) (-(2 * (a : ℂ) / zeta T0 T) * psi c T0 a T) a := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (a : ℂ)) a := by
    have h := ((hasDerivAt_id a).ofReal_comp).pow 2
    simpa using h
  have he := ((hx.neg).div_const (zeta T0 T)).cexp
  unfold psi
  convert he.const_mul (c * zeta T0 T ^ (-(1 / 2 : ℂ))) using 1
  · funext y
    simp only [neg_div]
  · simp only [neg_div]
    ring

/-- Neumannbedingung am Rand a = 0. -/
theorem neumann (c : ℂ) (T0 T : ℝ) : -(2 * ((0 : ℝ) : ℂ) / zeta T0 T) * psi c T0 0 T = 0 := by
  simp

/-- Zweite Ortsableitung: d_a(-(2a/zeta) psi) = (4a^2/zeta^2 - 2/zeta) psi. -/
theorem psi_aa (c : ℂ) (T0 a T : ℝ) (h : 0 < T0) :
    HasDerivAt (fun y : ℝ => -(2 * (y : ℂ) / zeta T0 T) * psi c T0 y T)
      ((4 * (a : ℂ) ^ 2 / zeta T0 T ^ 2 - 2 / zeta T0 T) * psi c T0 a T) a := by
  have hz := zeta_ne_zero T0 T h
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 a := (hasDerivAt_id a).ofReal_comp
  have hl : HasDerivAt (fun y : ℝ => -(2 * (y : ℂ) / zeta T0 T)) (-(2 * 1 / zeta T0 T)) a :=
    ((hid.const_mul 2).div_const (zeta T0 T)).neg
  have hp := hl.mul (psi_a c T0 a T)
  convert hp using 1
  field_simp
  ring

/-- Zeitableitung d_T psi = (i/(2 zeta) - i a^2/zeta^2) psi. -/
theorem psi_T (c : ℂ) (T0 a T : ℝ) (h : 0 < T0) :
    HasDerivAt (fun u : ℝ => psi c T0 a u)
      ((I / (2 * zeta T0 T) - I * (a : ℂ) ^ 2 / zeta T0 T ^ 2) * psi c T0 a T) T := by
  have hz := zeta_ne_zero T0 T h
  have hc := (hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ)) (zeta_slit T0 T h)).hasDerivAt
  have hp := (hc.comp T (zeta_hasDerivAt T0 T)).const_mul c
  have hq : HasDerivAt (fun u : ℝ => -(a : ℂ) ^ 2 / zeta T0 u)
      (-(-(a : ℂ) ^ 2) * (-I) / zeta T0 T ^ 2) T := by
    have := (hasDerivAt_const T (-(a : ℂ) ^ 2)).div (zeta_hasDerivAt T0 T) hz
    convert this using 1
    ring
  have he := hq.cexp
  have hprod := hp.mul he
  unfold psi
  convert hprod using 1
  rw [cpow_sub _ _ hz, cpow_one]
  field_simp
  ring

/-- Die Gleichung i d_T psi = (1/4) d_a^2 psi. -/
theorem wdw (c : ℂ) (T0 a T : ℝ) :
    I * ((I / (2 * zeta T0 T) - I * (a : ℂ) ^ 2 / zeta T0 T ^ 2) * psi c T0 a T)
      = (1 / 4) * ((4 * (a : ℂ) ^ 2 / zeta T0 T ^ 2 - 2 / zeta T0 T) * psi c T0 a T) := by
  linear_combination ((1 / (2 * zeta T0 T) - (a : ℂ) ^ 2 / zeta T0 T ^ 2) * psi c T0 a T) * I_sq

theorem zeta_normSq (T0 T : ℝ) : normSq (zeta T0 T) = T0 ^ 2 + T ^ 2 := by
  rw [normSq_apply, zeta_re, zeta_im]
  ring

/-- Re(a^2/zeta) = T_0 a^2/D, also |exp(-a^2/zeta)|^2 = exp(-2 T_0 a^2/D). -/
theorem exp_normSq (T0 a T : ℝ) (h : 0 < T0) :
    ‖cexp (-(a : ℂ) ^ 2 / zeta T0 T)‖ ^ 2 = Real.exp (-2 * T0 * a ^ 2 / (T0 ^ 2 + T ^ 2)) := by
  have hD : 0 < T0 ^ 2 + T ^ 2 := by positivity
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have hre : (-(a : ℂ) ^ 2 / zeta T0 T).re = -(a ^ 2 * T0) / (T0 ^ 2 + T ^ 2) := by
    rw [Complex.div_re, zeta_re, zeta_im, ← zeta_normSq T0 T]
    simp [pow_two]
    ring
  rw [hre]
  push_cast
  ring

/-- |zeta^(-1/2)|^2 = |zeta|^(-1) = 1/sqrt D. -/
theorem cpow_normSq (T0 T : ℝ) (h : 0 < T0) :
    ‖zeta T0 T ^ (-(1 / 2 : ℂ))‖ ^ 2 = 1 / Real.sqrt (T0 ^ 2 + T ^ 2) := by
  have hz := zeta_ne_zero T0 T h
  have hn : 0 < ‖zeta T0 T‖ := norm_pos_iff.mpr hz
  rw [Complex.norm_cpow_of_ne_zero hz]
  have him : (-(1 / 2 : ℂ)).im = 0 := by simp
  have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
  rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have hnorm : ‖zeta T0 T‖ = Real.sqrt (T0 ^ 2 + T ^ 2) := by
    rw [← zeta_normSq T0 T, ← Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, hnorm]
  norm_num
  rw [Real.rpow_neg_one, one_div]

/-- Normierung der Dichte auf der Halbachse a > 0. -/
theorem normalized (T0 T : ℝ) (h : 0 < T0) :
    ∫ a in Set.Ioi (0 : ℝ),
      Real.sqrt (8 * T0 / (Real.pi * (T0 ^ 2 + T ^ 2))) *
        Real.exp (-(2 * T0 / (T0 ^ 2 + T ^ 2)) * a ^ 2) = 1 := by
  have hD : 0 < T0 ^ 2 + T ^ 2 := by positivity
  have hb : 0 < 2 * T0 / (T0 ^ 2 + T ^ 2) := by positivity
  rw [integral_const_mul, integral_gaussian_Ioi]
  rw [← Real.sqrt_mul (by positivity)]
  have : 8 * T0 / (Real.pi * (T0 ^ 2 + T ^ 2)) * (Real.pi / (2 * T0 / (T0 ^ 2 + T ^ 2))) = 2 ^ 2 := by
    field_simp
    ring
  rw [mul_div_assoc', this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Phasenableitung Im(d_a psi/psi) = -2aT/D und Führung -d_a S/2 = aT/D. -/
theorem guidance (T0 a T : ℝ) (h : 0 < T0) :
    (-(2 * (a : ℂ) / zeta T0 T)).im = -2 * a * T / (T0 ^ 2 + T ^ 2) ∧
      -((-(2 * (a : ℂ) / zeta T0 T)).im) / 2 = a * T / (T0 ^ 2 + T ^ 2) := by
  have hD : 0 < T0 ^ 2 + T ^ 2 := by positivity
  have him : (-(2 * (a : ℂ) / zeta T0 T)).im = -2 * a * T / (T0 ^ 2 + T ^ 2) := by
    rw [Complex.neg_im, Complex.div_im, zeta_re, zeta_im, ← zeta_normSq T0 T]
    simp
    ring
  refine ⟨him, ?_⟩
  rw [him]
  field_simp
  ring

end

end StrahlungsGauss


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
