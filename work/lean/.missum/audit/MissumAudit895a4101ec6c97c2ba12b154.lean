import Lean
import Mathlib
/-
Beweis: Vorzeichen der Klein-Gordon-Dichte
Kapitel: 3
Baut auf: Relativistisch/KleinGordon/KleinGordonErhaltung
Aussage: Mit j^0 = (i/2m)(psi d^0 conj psi - conj psi d^0 psi), d^0 = -d_t und m > 0 gilt für eine positivfrequente Lösung exp(-iEt) phi die Gleichung j^0 = (E/m)|psi|^2, für eine negativfrequente j^0 = -(E/m)|psi|^2; für die Überlagerung exp(-iE1 t + ik1 x) + a exp(-iE2 t + ik2 x) mit a nichtnegativ und E1 + E2 nichtnegativ ist j^0 = (E1 + a^2 E2 + a(E1+E2) cos(Phase))/m, also mindestens (1-a)(E1 - a E2)/m mit Gleichheit bei Phase pi, und dieser Wert ist negativ für a zwischen 1 und E1/E2 (E2 > 0); das Phasenmittel von j^0 ist dagegen (E1 + a^2 E2)/m und positiv.
-/



namespace KleinGordonVorzeichen

open Complex

/-- Zeitkomponente des Stroms (hbar = 1) aus psi und psi_t = d_t psi;
d^0 = -d_t in Signatur (-,+,+,+). -/
noncomputable def j0 (m : ℝ) (ψ ψt : ℂ) : ℂ :=
  I / (2 * m) * (ψ * star (-ψt) - star ψ * (-ψt))

/-- j^0 ist reell und gleich -Im(conj psi psi_t)/m. -/
theorem j0_eq_neg_im (m : ℝ) (hm : m ≠ 0) (ψ ψt : ℂ) :
    j0 m ψ ψt = ((-(star ψ * ψt).im / m : ℝ) : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hc : ψ * star ψt = star (star ψ * ψt) := by
    simp only [Complex.star_def, map_mul, Complex.conj_conj]
    ring
  have hsub := Complex.sub_conj (star ψ * ψt)
  unfold j0
  rw [star_neg, mul_neg, mul_neg, hc]
  simp only [Complex.star_def] at hsub ⊢
  push_cast
  field_simp
  linear_combination (-(m : ℂ) * I) * hsub + (2 * (m : ℂ) * ((starRingEnd ℂ) ψ * ψt).im) * I_sq

/-- Positivfrequente Eigenlösung: psi_t = -iE psi ergibt j^0 = (E/m)|psi|^2. -/
theorem positive_frequency_density (m E : ℝ) (hm : m ≠ 0) (ψ : ℂ) :
    j0 m ψ (-(I * E) * ψ) = ((E / m * Complex.normSq ψ : ℝ) : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hn := Complex.mul_conj ψ
  unfold j0
  simp only [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] at hn ⊢
  push_cast
  field_simp
  linear_combination (2 * (m : ℂ) * (E : ℂ)) * hn
    + (-(m : ℂ) * (E : ℂ) * ψ * (starRingEnd ℂ) ψ) * I_sq

/-- Negativfrequente Eigenlösung: psi_t = +iE psi ergibt j^0 = -(E/m)|psi|^2. -/
theorem negative_frequency_density (m E : ℝ) (hm : m ≠ 0) (ψ : ℂ) :
    j0 m ψ ((I * E) * ψ) = ((-(E / m * Complex.normSq ψ) : ℝ) : ℂ) := by
  have h := positive_frequency_density m (-E) hm ψ
  push_cast at h ⊢
  rw [show -(I * -(E : ℂ)) * ψ = I * (E : ℂ) * ψ by ring] at h
  rw [h]
  ring

/-- Die Zeitableitung der Eigenlösung exp(-iEt) phi ist -iE psi. -/
theorem eigen_hasDerivAt (E t : ℝ) (φ : ℂ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(I * E) * s) * φ)
      (-(I * E) * (Complex.exp (-(I * E) * t) * φ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(I * E) * (s : ℂ)) (-(I * E) * 1) t := by
    have := (hasDerivAt_id (t : ℝ)).ofReal_comp
    simpa using this.const_mul (-(I * E))
  have h2 := (h1.cexp).mul_const φ
  convert h2 using 1
  ring

/-- Ebene Welle exp(-i(E t - k x)) als Funktion von t. -/
noncomputable def wave (E k x t : ℝ) : ℂ := Complex.exp (((-(E * t - k * x) : ℝ) : ℂ) * I)

theorem wave_hasDerivAt (E k x t : ℝ) :
    HasDerivAt (fun s => wave E k x s) (-(I * E) * wave E k x t) t := by
  have hr : HasDerivAt (fun s : ℝ => -(E * s - k * x)) (-E) t := by
    have := ((hasDerivAt_id t).const_mul E).sub_const (k * x)
    simpa using this.neg
  have h := ((hr.ofReal_comp).mul_const I).cexp
  unfold wave
  convert h using 1
  push_cast
  ring

/-- Überlagerung zweier positivfrequenter ebener Wellen. -/
noncomputable def superpos (E1 k1 E2 k2 a x t : ℝ) : ℂ :=
  wave E1 k1 x t + (a : ℂ) * wave E2 k2 x t

theorem superpos_hasDerivAt (E1 k1 E2 k2 a x t : ℝ) :
    HasDerivAt (fun s => superpos E1 k1 E2 k2 a x s)
      (-(I * E1) * wave E1 k1 x t + (a : ℂ) * (-(I * E2) * wave E2 k2 x t)) t := by
  unfold superpos
  exact (wave_hasDerivAt E1 k1 x t).add ((wave_hasDerivAt E2 k2 x t).const_mul (a : ℂ))

/-- Phase der Überlagerung. -/
def phase (E1 k1 E2 k2 x t : ℝ) : ℝ := (E1 - E2) * t - (k1 - k2) * x

/-- Geschlossene Form der Dichte der Überlagerung. -/
theorem superpos_density (m E1 k1 E2 k2 a x t : ℝ) (hm : m ≠ 0) :
    j0 m (superpos E1 k1 E2 k2 a x t)
        (-(I * E1) * wave E1 k1 x t + (a : ℂ) * (-(I * E2) * wave E2 k2 x t)) =
      (((E1 + a ^ 2 * E2 + a * (E1 + E2) * Real.cos (phase E1 k1 E2 k2 x t)) / m : ℝ) : ℂ) := by
  rw [j0_eq_neg_im m hm]
  congr 1
  have hc : Real.cos (phase E1 k1 E2 k2 x t) =
      Real.cos (E1 * t - k1 * x) * Real.cos (E2 * t - k2 * x) +
        Real.sin (E1 * t - k1 * x) * Real.sin (E2 * t - k2 * x) := by
    rw [← Real.cos_sub]
    unfold phase
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (E1 * t - k1 * x)
  have h2 := Real.sin_sq_add_cos_sq (E2 * t - k2 * x)
  rw [hc]
  simp only [superpos, wave, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  field_simp
  linear_combination (-E1) * h1 + (-(a ^ 2 * E2)) * h2

/-- Untere Schranke der Dichte für a nichtnegativ und E1 + E2 nichtnegativ. -/
theorem density_lower_bound (m E1 E2 a c : ℝ) (hm : 0 < m) (ha : 0 ≤ a)
    (hE : 0 ≤ E1 + E2) (hc : -1 ≤ c) :
    (1 - a) * (E1 - a * E2) / m ≤ (E1 + a ^ 2 * E2 + a * (E1 + E2) * c) / m := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hm)
  nlinarith [mul_nonneg ha hE, mul_nonneg (mul_nonneg ha hE) (by linarith : 0 ≤ c + 1)]

/-- Die Schranke wird bei Phase pi angenommen. -/
theorem density_at_phase_pi (m E1 E2 a : ℝ) :
    (E1 + a ^ 2 * E2 + a * (E1 + E2) * Real.cos Real.pi) / m = (1 - a) * (E1 - a * E2) / m := by
  rw [Real.cos_pi]
  ring

/-- Bei E1 ungleich E2 liegt am Ort x = 0 zur Zeit pi/(E1 - E2) die Phase pi vor. -/
theorem phase_pi_reached (E1 k1 E2 k2 : ℝ) (hE : E1 ≠ E2) :
    phase E1 k1 E2 k2 0 (Real.pi / (E1 - E2)) = Real.pi := by
  have h : E1 - E2 ≠ 0 := sub_ne_zero.mpr hE
  unfold phase
  field_simp
  ring

/-- Für a zwischen 1 und E1/E2 ist das Minimum negativ. -/
theorem minimum_negative (m E1 E2 a : ℝ) (hm : 0 < m) (hE2 : 0 < E2)
    (ha : (1 < a ∧ a < E1 / E2) ∨ (E1 / E2 < a ∧ a < 1)) :
    (1 - a) * (E1 - a * E2) / m < 0 := by
  apply div_neg_of_neg_of_pos _ hm
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : a * E2 < E1 := (lt_div_iff₀ hE2).mp h2
    nlinarith
  · have h3 : E1 < a * E2 := (div_lt_iff₀ hE2).mp h1
    nlinarith

/-- Konkretes Beispiel: m = 1, k1 = 0, E1 = 1, k2 = Wurzel 3, E2 = 2 (beide auf der
Massenschale E^2 = k^2 + m^2) und a = 3/4: an x = 0, t = pi ist j^0 = -1/8. -/
theorem explicit_negative_density :
    (1 : ℝ) ^ 2 = 0 ^ 2 + 1 ^ 2 ∧ (2 : ℝ) ^ 2 = (Real.sqrt 3) ^ 2 + 1 ^ 2 ∧
    j0 1 (superpos 1 0 2 (Real.sqrt 3) (3 / 4) 0 Real.pi)
        (-(I * (1 : ℝ)) * wave 1 0 0 Real.pi +
          ((3 / 4 : ℝ) : ℂ) * (-(I * (2 : ℝ)) * wave 2 (Real.sqrt 3) 0 Real.pi)) =
      ((-(1 / 8) : ℝ) : ℂ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · rw [superpos_density 1 1 0 2 (Real.sqrt 3) (3 / 4) 0 Real.pi one_ne_zero]
    have hp : phase 1 0 2 (Real.sqrt 3) 0 Real.pi = -Real.pi := by
      unfold phase
      ring
    rw [hp, Real.cos_neg, Real.cos_pi]
    norm_num

/-- Phasenmittel: das Integral von j^0 über eine volle Phasenperiode ist
2 pi (E1 + a^2 E2)/m; die Gesamtladung ist positiv. -/
theorem phase_average (m E1 E2 a : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (E1 + a ^ 2 * E2 + a * (E1 + E2) * Real.cos φ) / m =
      2 * Real.pi * ((E1 + a ^ 2 * E2) / m) := by
  have hsplit : (fun φ => (E1 + a ^ 2 * E2 + a * (E1 + E2) * Real.cos φ) / m) =
      fun φ => (E1 + a ^ 2 * E2) / m + (a * (E1 + E2) / m) * Real.cos φ := by
    funext φ
    ring
  rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const
    ((Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
  simp

theorem phase_average_positive (m E1 E2 a : ℝ) (hm : 0 < m) (hE1 : 0 < E1) (hE2 : 0 < E2) :
    0 < 2 * Real.pi * ((E1 + a ^ 2 * E2) / m) := by
  have : 0 < E1 + a ^ 2 * E2 := by positivity
  positivity

end KleinGordonVorzeichen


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
