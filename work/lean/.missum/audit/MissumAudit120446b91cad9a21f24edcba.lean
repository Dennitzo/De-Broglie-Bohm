import Lean
import Mathlib
/-
Beweis: Das freie Gaußpaket löst die Schrödinger-Gleichung
Kapitel: 2
Baut auf: Basis/Polar/PolarAbleitungen; Basis/Gauss/GausspaketBahn
Aussage: Für sigma0 > 0, s = sigma0^2, z(t) = s + i t, a(t) = 1/(2 z(t)) und A(t) = c (z(t)/s)^(-1/2) löst psi(x,t) = A(t) exp(-a(t) x^2), das ist (pi sigma0^2)^(-1/4)(1+i tau)^(-1/2) exp(-x^2/(2 sigma0^2(1+i tau))) mit c = (pi sigma0^2)^(-1/4), die freie Schrödinger-Gleichung i d_t psi = -(1/2) d_x^2 psi (hbar = m = 1); die Führungsgeschwindigkeit Im(d_x psi/psi) ist x t/(sigma0^4 + t^2).
-/



namespace GausspaketLoesung

open Complex

noncomputable section

/-- z(t) = s + i t. -/
def z (s t : ℝ) : ℂ := (s : ℂ) + I * (t : ℂ)

/-- Breitenparameter a(t) = 1/(2 z(t)). -/
def a (s t : ℝ) : ℂ := 1 / (2 * z s t)

/-- Amplitudenfaktor A(t) = c (z(t)/s)^(-1/2). -/
def A (c : ℂ) (s t : ℝ) : ℂ := c * (z s t / (s : ℂ)) ^ (-(1 / 2 : ℂ))

/-- Das Gaußpaket. -/
def psi (c : ℂ) (s x t : ℝ) : ℂ := A c s t * cexp (-(a s t) * (x : ℂ) ^ 2)

theorem z_ne_zero (s t : ℝ) (hs : 0 < s) : z s t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [z] at this
  linarith

theorem z_hasDerivAt (s t : ℝ) : HasDerivAt (z s) I t := by
  have h := ((hasDerivAt_id t).ofReal_comp).const_mul I
  have h' : HasDerivAt (fun u : ℝ => I * (u : ℂ)) (I * 1) t := by
    simpa using h
  convert h'.const_add (s : ℂ) using 1
  ring

/-- a' = -2 i a^2. -/
theorem a_hasDerivAt (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (a s) (-2 * I * a s t ^ 2) t := by
  have hz := z_ne_zero s t hs
  have h := (hasDerivAt_const t (1 : ℂ)).div ((z_hasDerivAt s t).const_mul 2)
    (mul_ne_zero two_ne_zero hz)
  have hfun : a s = fun u => 1 / (2 * z s u) := by
    funext u
    rfl
  rw [hfun]
  convert h using 1
  unfold a
  field_simp
  ring

theorem slit (s t : ℝ) (hs : 0 < s) : z s t / (s : ℂ) ∈ slitPlane := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have heq : z s t / (s : ℂ) = 1 + I * ((t / s : ℝ) : ℂ) := by
    unfold z
    push_cast
    field_simp
  rw [mem_slitPlane_iff, heq]
  left
  simp

/-- A' = -i a A. -/
theorem A_hasDerivAt (c : ℂ) (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (A c s) (-I * a s t * A c s t) t := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hz := z_ne_zero s t hs
  have hw : z s t / (s : ℂ) ≠ 0 := div_ne_zero hz hs'
  have hq : HasDerivAt (fun u => z s u / (s : ℂ)) (I / (s : ℂ)) t :=
    (z_hasDerivAt s t).div_const (s : ℂ)
  have hc := (hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ)) (slit s t hs)).hasDerivAt
  have hp := (hc.comp t hq).const_mul c
  unfold A
  convert hp using 1
  rw [cpow_sub _ _ hw, cpow_one]
  unfold a
  field_simp
  ring

/-- Ortsableitung: d_x psi = -2 a x psi. -/
theorem psi_x_hasDerivAt (c : ℂ) (s x t : ℝ) :
    HasDerivAt (fun y : ℝ => psi c s y t) (-2 * a s t * (x : ℂ) * psi c s x t) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    have h := ((hasDerivAt_id x).ofReal_comp).pow 2
    simpa using h
  have he := (hx.const_mul (-(a s t))).cexp
  unfold psi
  convert he.const_mul (A c s t) using 1
  ring

/-- Zweite Ortsableitung: d_x(-2 a x psi) = (4 a^2 x^2 - 2 a) psi. -/
theorem psi_xx_hasDerivAt (c : ℂ) (s x t : ℝ) :
    HasDerivAt (fun y : ℝ => -2 * a s t * (y : ℂ) * psi c s y t)
      ((4 * a s t ^ 2 * (x : ℂ) ^ 2 - 2 * a s t) * psi c s x t) x := by
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h := (hid.const_mul (-2 * a s t)).mul (psi_x_hasDerivAt c s x t)
  convert h using 1
  ring

/-- Zeitableitung: d_t psi = i (2 a^2 x^2 - a) psi. -/
theorem psi_t_hasDerivAt (c : ℂ) (s x t : ℝ) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => psi c s x u)
      (I * (2 * a s t ^ 2 * (x : ℂ) ^ 2 - a s t) * psi c s x t) t := by
  have ha := a_hasDerivAt s t hs
  have he := ((ha.neg).mul_const ((x : ℂ) ^ 2)).cexp
  have h := (A_hasDerivAt c s t hs).mul he
  unfold psi
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- Schrödinger-Gleichung i d_t psi = -(1/2) d_x^2 psi. -/
theorem schroedinger (c : ℂ) (s x t : ℝ) :
    I * (I * (2 * a s t ^ 2 * (x : ℂ) ^ 2 - a s t) * psi c s x t)
      = -(1 / 2) * ((4 * a s t ^ 2 * (x : ℂ) ^ 2 - 2 * a s t) * psi c s x t) := by
  linear_combination ((4 * a s t ^ 2 * (x : ℂ) ^ 2 - 2 * a s t) * psi c s x t) * I_sq

/-- Führungsgeschwindigkeit: Im(d_x psi/psi) = Im(-2 a x) = x t/(s^2 + t^2). -/
theorem velocity (s x t : ℝ) (hs : 0 < s) :
    (-2 * a s t * (x : ℂ)).im = x * t / (s ^ 2 + t ^ 2) := by
  have hpos : 0 < s ^ 2 + t ^ 2 := by positivity
  unfold a z
  simp [normSq_apply]
  field_simp

end

end GausspaketLoesung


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
