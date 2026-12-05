import Lean
import Mathlib
/-
Beweis: Born-Dichte des freien Gaußpakets
Kapitel: 2
Baut auf: Basis/Gauss/GausspaketLoesung
Aussage: Für s = sigma0^2 > 0 und c = (pi s)^(-1/4) gilt für das Gaußpaket psi(x,t) = c (z/s)^(-1/2) exp(-x^2/(2z)) mit z = s + i t die Dichte |psi|^2 = exp(-x^2 s/(s^2+t^2)) / (sqrt(pi) sqrt(s + t^2/s)), das ist rho(x,t) = exp(-x^2/s(t)^2)/(sqrt(pi) s(t)) mit s(t)^2 = sigma0^2 + t^2/sigma0^2.
-/



namespace GausspaketDichte

open Complex

noncomputable section

def z (s t : ℝ) : ℂ := (s : ℂ) + I * (t : ℂ)

def psi (s x t : ℝ) : ℂ :=
  (((Real.pi * s) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (z s t / (s : ℂ)) ^ (-(1 / 2 : ℂ)) *
    cexp (-(1 / (2 * z s t)) * (x : ℂ) ^ 2)

theorem norm_z_div (s t : ℝ) (hs : 0 < s) :
    ‖z s t / (s : ℂ)‖ = Real.sqrt (1 + t ^ 2 / s ^ 2) := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  unfold z
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp
  rw [div_eq_iff hs.ne']
  conv_rhs => rw [← Real.sqrt_sq hs.le]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  rw [Real.sq_sqrt (sq_nonneg s)]
  ring

theorem re_exponent (s x t : ℝ) (hs : 0 < s) :
    (-(1 / (2 * z s t)) * (x : ℂ) ^ 2).re = -(x ^ 2 * s / (s ^ 2 + t ^ 2)) / 2 := by
  have hpos : 0 < s ^ 2 + t ^ 2 := by positivity
  unfold z
  simp [normSq_apply, pow_two]
  field_simp

theorem density (s x t : ℝ) (hs : 0 < s) :
    ‖psi s x t‖ ^ 2 =
      Real.exp (-(x ^ 2 * s / (s ^ 2 + t ^ 2))) /
        (Real.sqrt Real.pi * Real.sqrt (s + t ^ 2 / s)) := by
  have hps : 0 < Real.pi * s := by positivity
  have hq : 0 < 1 + t ^ 2 / s ^ 2 := by positivity
  have hexpo : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  unfold psi
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, re_exponent s x t hs, hexpo,
    Complex.norm_cpow_real, norm_z_div s t hs,
    Real.norm_of_nonneg (Real.rpow_nonneg hps.le _)]
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hc : ((Real.pi * s) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.pi * s) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hps.le]
    norm_num
  have hz : (Real.sqrt (1 + t ^ 2 / s ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + t ^ 2 / s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  rw [hc, hz, ← Real.mul_rpow hps.le hq.le]
  have harg : Real.pi * s * (1 + t ^ 2 / s ^ 2) = Real.pi * (s + t ^ 2 / s) := by
    field_simp
  have hpos2 : 0 < s + t ^ 2 / s := by positivity
  rw [harg, Real.rpow_neg (by positivity), Real.mul_rpow Real.pi_pos.le hpos2.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  push_cast
  field_simp

end

end GausspaketDichte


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
