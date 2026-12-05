import Lean
import Mathlib
/-
Beweis: Cauchy-Linie, Vorzeichen des Maßstroms, Bahninvariant und Bahnkorrektur erster Ordnung
Kapitel: 13
Baut auf: Bounce/Interferenz/InterferenzZustand; Bounce/Interferenz/Stromkurve; Bounce/Fortsetzung/DuhamelKern
Aussage: Für sigma > 0 ist Psi_0(0,phi) = 2/(sigma - i phi) = 2(sigma + i phi)/(sigma^2+phi^2) mit Imaginärteil 2 phi/(sigma^2+phi^2), also für phi ungleich 0 nicht reell, während d_alpha Psi_0(alpha,phi) = f'(phi+alpha) - f'(phi-alpha) auf alpha = 0 für jedes phi verschwindet und damit S_alpha = hbar Im(d_alpha Psi/Psi) = 0 und J^alpha = -R^2 S_alpha = 0; in der Probe R = 1, S = alpha^2 + phi^2 ist J^alpha = -2 alpha, J^phi = 2 phi, die Divergenz mit gleichem Plus ist 0, die doppelte Zählung ergibt 4, und F = 2 alpha phi hat d_alpha F = J^phi, d_phi F = -J^alpha und ist längs der Führung konstant; allgemein folgt aus d_alpha J^alpha = -d_phi J^phi (stetig) und J^alpha(0,phi) = 0 für F(alpha,phi) = Integral_0^alpha J^phi(s,phi) ds: d_alpha F = J^phi und d_phi F = -J^alpha; die Führung q'^A = N M^(AB) S_B ist mit J^A = mu R^2 M^(AB) S_B gleich (N/(mu R^2)) J^A, F ist längs jeder solchen Bahn konstant, und nach dem Satz über implizite Funktionen hat die Bahn gleicher Flussmarke F_lam(alpha_(c,lam)) = c bei J_0 ungleich 0 die erste Korrektur alpha_(c,1) = -F_1/J_0.
-/



open MeasureTheory Filter Topology Set Complex

namespace Bahninvariant

noncomputable section

/-! Cauchy-Linie alpha = 0 -/

def f (s x : ℝ) : ℂ := 1 / ((s : ℂ) - I * x)
def psi0 (s a p : ℝ) : ℂ := f s (p + a) + f s (p - a)

def g (s x : ℝ) : ℝ := s / (s ^ 2 + x ^ 2)
def k (s x : ℝ) : ℝ := x / (s ^ 2 + x ^ 2)
def dg (s x : ℝ) : ℝ := -2 * s * x / (s ^ 2 + x ^ 2) ^ 2
def dk (s x : ℝ) : ℝ := (s ^ 2 - x ^ 2) / (s ^ 2 + x ^ 2) ^ 2

theorem f_real_form (s x : ℝ) (hs : 0 < s) : f s x = (g s x : ℂ) + (k s x : ℂ) * I := by
  have hne : (s : ℂ) - I * x ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hq : (s ^ 2 + x ^ 2 : ℝ) ≠ 0 := by positivity
  unfold f
  rw [div_eq_iff hne]
  apply Complex.ext
  · simp only [one_re, mul_re, add_re, add_im, sub_re, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    unfold g k
    field_simp
    ring
  · simp only [one_im, mul_re, add_re, add_im, sub_re, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    unfold g k
    field_simp
    ring

/-- Psi_0(0,phi) = 2/(sigma - i phi) = 2(sigma + i phi)/(sigma^2+phi^2), Imaginärteil
2 phi/(sigma^2+phi^2), für phi ungleich 0 also nicht reell. -/
theorem cauchy_value (s p : ℝ) (hs : 0 < s) :
    psi0 s 0 p = 2 / ((s : ℂ) - I * p) ∧
      psi0 s 0 p = ((2 * s / (s ^ 2 + p ^ 2) : ℝ) : ℂ) + ((2 * p / (s ^ 2 + p ^ 2) : ℝ) : ℂ) * I ∧
      (p ≠ 0 → (psi0 s 0 p).im ≠ 0) := by
  have h0 : psi0 s 0 p = 2 * f s p := by
    unfold psi0
    rw [add_zero, sub_zero]
    ring
  have h1 : psi0 s 0 p = ((2 * s / (s ^ 2 + p ^ 2) : ℝ) : ℂ) +
      ((2 * p / (s ^ 2 + p ^ 2) : ℝ) : ℂ) * I := by
    rw [h0, f_real_form s p hs]
    unfold g k
    push_cast
    ring
  refine ⟨?_, h1, ?_⟩
  · rw [h0]
    unfold f
    ring
  · intro hp
    rw [h1]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
    have hq : 0 < s ^ 2 + p ^ 2 := by positivity
    rw [add_zero]
    exact div_ne_zero (mul_ne_zero two_ne_zero hp) hq.ne'

theorem hasDerivAt_g (s x : ℝ) (hs : 0 < s) : HasDerivAt (g s) (dg s x) x := by
  have hq : s ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const x s).div ((hasDerivAt_const x (s ^ 2)).add ((hasDerivAt_id x).pow 2)) hq
  convert h using 1
  simp [dg]
  field_simp

theorem hasDerivAt_k (s x : ℝ) (hs : 0 < s) : HasDerivAt (k s) (dk s x) x := by
  have hq : s ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id x).div ((hasDerivAt_const x (s ^ 2)).add ((hasDerivAt_id x).pow 2)) hq
  convert h using 1
  simp [dk]
  field_simp
  ring

/-- d_alpha Psi_0(alpha,phi) = f'(phi+alpha) - f'(phi-alpha) (in Real- und Imaginärteil). -/
theorem psi0_alpha_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => psi0 s x p)
      (((dg s (p + a) - dg s (p - a) : ℝ) : ℂ) + ((dk s (p + a) - dk s (p - a) : ℝ) : ℂ) * I) a := by
  have hu := (hasDerivAt_id a).const_add p
  have hv := (hasDerivAt_id a).const_sub p
  have hX := ((hasDerivAt_g s (p + a) hs).comp a hu).add ((hasDerivAt_g s (p - a) hs).comp a hv)
  have hY := ((hasDerivAt_k s (p + a) hs).comp a hu).add ((hasDerivAt_k s (p - a) hs).comp a hv)
  have h := (hX.ofReal_comp).add ((hY.ofReal_comp).mul_const I)
  have hfun : (fun x => psi0 s x p) =
      fun x => ((g s (p + x) + g s (p - x) : ℝ) : ℂ) + ((k s (p + x) + k s (p - x) : ℝ) : ℂ) * I := by
    funext x
    unfold psi0
    rw [f_real_form s _ hs, f_real_form s _ hs]
    push_cast
    ring
  rw [hfun]
  convert h using 1
  push_cast
  ring

/-- Auf der Cauchy-Linie verschwindet d_alpha Psi_0 für jedes phi. -/
theorem cauchy_derivative_zero (s p : ℝ) (hs : 0 < s) : HasDerivAt (fun x => psi0 s x p) 0 0 := by
  have h := psi0_alpha_derivative s 0 p hs
  simp only [add_zero, sub_zero, sub_self, ofReal_zero, zero_mul] at h
  exact h

/-- Aus d_alpha Psi = 0 folgt S_alpha = hbar Im(d_alpha Psi/Psi) = 0 und J^alpha = -R^2 S_alpha = 0. -/
theorem cauchy_current_zero (ħ R : ℝ) (Ψ DΨ : ℂ) (hD : DΨ = 0) :
    ħ * (DΨ / Ψ).im = 0 ∧ -(R ^ 2 * (ħ * (DΨ / Ψ).im)) = 0 := by
  subst hD
  simp

/-! Vorzeichenprobe R = 1, S = alpha^2 + phi^2 -/

theorem sign_example (a p : ℝ) :
    HasDerivAt (fun x => x ^ 2 + p ^ 2) (2 * a) a ∧ HasDerivAt (fun y => a ^ 2 + y ^ 2) (2 * p) p ∧
      HasDerivAt (fun x => -(2 * x)) (-2) a ∧ HasDerivAt (fun y => 2 * y) 2 p ∧
      (-2 : ℝ) + 2 = 0 ∧ -(-2 : ℝ) + 2 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simpa using (hasDerivAt_pow 2 a).add_const (p ^ 2)
  · simpa using (hasDerivAt_pow 2 p).const_add (a ^ 2)
  · simpa using ((hasDerivAt_id a).const_mul 2).neg
  · simpa using (hasDerivAt_id p).const_mul 2

/-- F = 2 alpha phi: d_alpha F = 2 phi = J^phi, d_phi F = 2 alpha = -J^alpha, und längs
alpha' = c(-2 alpha), phi' = c(2 phi) ist dF/dt = 0. -/
theorem sign_example_invariant (a p c : ℝ) :
    HasDerivAt (fun x => 2 * x * p) (2 * p) a ∧ HasDerivAt (fun y => 2 * a * y) (-(-(2 * a))) p ∧
      (c * -(2 * a)) * (2 * p) + (c * (2 * p)) * (2 * a) = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · simpa using ((hasDerivAt_id a).const_mul 2).mul_const p
  · simpa using (hasDerivAt_id p).const_mul (2 * a)

/-! Allgemeines Bahninvariant -/

theorem param_deriv (F F' : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s x, HasDerivAt (fun x => F s x) (F' s x) x) (a b x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, F s x) (∫ s in a..b, F' s x₀) x₀ := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := fun x s => F s x) (F' := fun x s => F' s x)
    (x₀ := x₀) (bound := fun _ => C) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hF.uncurry_right x).aestronglyMeasurable)
    ((hF.uncurry_right x₀).intervalIntegrable a b)
    ((hF'.uncurry_right x₀).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have := hC (t, x) ⟨uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hx⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hd t x)
  exact key.2

/-- Bahninvariant: aus d_alpha J^alpha = -d_phi J^phi und J^alpha(0,phi) = 0 folgt für
F(alpha,phi) = Integral_0^alpha J^phi(s,phi) ds: d_alpha F = J^phi und d_phi F = -J^alpha. -/
theorem stream_invariant (Ja Jp Jpp : ℝ → ℝ → ℝ) (hJp : Continuous (Function.uncurry Jp))
    (hJpp : Continuous (Function.uncurry Jpp))
    (hdp : ∀ s y, HasDerivAt (fun y => Jp s y) (Jpp s y) y)
    (hda : ∀ s y, HasDerivAt (fun x => Ja x y) (-Jpp s y) s)
    (hcauchy : ∀ y, Ja 0 y = 0) (a p : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, Jp s p) (Jp a p) a ∧
      HasDerivAt (fun y => ∫ s in (0 : ℝ)..a, Jp s y) (-Ja a p) p := by
  constructor
  · exact ((hJp.uncurry_right p).integral_hasStrictDerivAt 0 a).hasDerivAt
  · have h := param_deriv Jp Jpp hJp hJpp hdp 0 a p
    have hint : ∫ s in (0 : ℝ)..a, Jpp s p = -Ja a p - -Ja 0 p := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s _
        simpa using (hda s p).neg
      · exact (hJpp.uncurry_right p).intervalIntegrable _ _
    rw [hint, hcauchy p] at h
    simpa using h

/-- Führung und Maßstrom: q'^A = N M^(AB) S_B und J^A = mu R^2 M^(AB) S_B ergeben
q'^A = (N/(mu R^2)) J^A mit demselben Vorfaktor für alle Komponenten. -/
theorem guidance_current {n : ℕ} (N μR2 : ℝ) (hμ : μR2 ≠ 0) (M : Fin n → Fin n → ℝ)
    (S : Fin n → ℝ) (A : Fin n) :
    N * ∑ B, M A B * S B = N / μR2 * (μR2 * ∑ B, M A B * S B) := by
  field_simp

/-- F ist längs jeder Bahn mit alpha' = c J^alpha, phi' = c J^phi konstant, sobald F die
partiellen Ableitungen J^phi und -J^alpha hat. -/
theorem invariant_along_path (F : ℝ × ℝ → ℝ) (al ph : ℝ → ℝ) (t c Ja Jp : ℝ)
    (hF : HasFDerivAt F (Jp • ContinuousLinearMap.fst ℝ ℝ ℝ + (-Ja) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (al t, ph t))
    (hal : HasDerivAt al (c * Ja) t) (hph : HasDerivAt ph (c * Jp) t) :
    HasDerivAt (fun u => F (al u, ph u)) 0 t := by
  have h := hF.comp_hasDerivAt t (hal.prodMk hph)
  convert h using 1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-! Bahnkorrektur erster Ordnung bei gleicher Flussmarke -/

theorem invertible_partial (F1v J0v : ℝ) (hJ : J0v ≠ 0) :
    ((F1v • ContinuousLinearMap.fst ℝ ℝ ℝ + J0v • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 J0v hJ), ?_⟩
  ext
  simp

/-- Hat Phi(lam, alpha) = F_lam(alpha, phi) bei (0, alpha_c) die strikte Ableitung
F_1 d lam + J_0 d alpha mit J_0 ungleich 0, so gibt es die Bahn gleicher Flussmarke
alpha_(c,lam) mit alpha_(c,0) = alpha_c und Ableitung alpha_(c,1) = -F_1/J_0. -/
theorem first_order_trajectory (Φ : ℝ × ℝ → ℝ) (ac F1v J0v : ℝ)
    (hΦ : HasStrictFDerivAt Φ (F1v • ContinuousLinearMap.fst ℝ ℝ ℝ +
      J0v • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), ac))
    (hJ : J0v ≠ 0) :
    ∃ αc : ℝ → ℝ, αc 0 = ac ∧ (∀ᶠ l in 𝓝 (0 : ℝ), Φ (l, αc l) = Φ (0, ac)) ∧
      HasDerivAt αc (-F1v / J0v) 0 := by
  have hinv := invertible_partial F1v J0v hJ
  set ψ := hΦ.implicitFunctionOfProdDomain hinv with hψ
  have h0 : ψ 0 = ac := eq_of_tendsto_nhds (hΦ.tendsto_implicitFunctionOfProdDomain hinv)
  have hev : ∀ᶠ l in 𝓝 (0 : ℝ), Φ (l, ψ l) = Φ (0, ac) :=
    hΦ.eventually_apply_implicitFunctionOfProdDomain hinv
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt ψ d 0 :=
    ⟨_, (hΦ.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt⟩
  have hpath : HasDerivAt (fun l => (l, ψ l)) ((1 : ℝ), d) 0 := (hasDerivAt_id 0).prodMk hd
  have hΦ' : HasFDerivAt Φ (F1v • ContinuousLinearMap.fst ℝ ℝ ℝ +
      J0v • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), ψ 0) := by
    rw [h0]
    exact hΦ.hasFDerivAt
  have hcomp := hΦ'.comp_hasDerivAt (0 : ℝ) hpath
  have hconst : HasDerivAt (fun l => Φ (l, ψ l)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (Φ (0, ac))).congr_of_eventuallyEq hev
  have huniq := hcomp.unique hconst
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at huniq
  have hdv : d = -F1v / J0v := by
    field_simp
    linarith
  exact ⟨ψ, h0, hev, hdv ▸ hd⟩

end

end Bahninvariant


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
