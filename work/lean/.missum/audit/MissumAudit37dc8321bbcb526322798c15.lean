import Lean
import Mathlib
/-
Beweis: Paarweise Übertragung, Schnitt- und Segmentstrom, Führung und Äquivarianz des abgeschnittenen Weyl-Operators
Kapitel: 19
Baut auf: Funktional/Modenturm/Weyl/WeylKern; Funktional/Modenturm/Reduziert/Bindungsstrom
Aussage: Für einen konjugiert symmetrischen Kern K(y,x) = conj K(x,y) ist die Übertragungsrate sigma(x,y) = (2/hbar) Im(K(x,y) conj psi(x) psi(y)) antisymmetrisch, ihre Zeilensumme (endlich) bzw. ihr Zeilenintegral (integrierbar) ist (2/hbar) Im(conj psi(x) (K psi)(x)), und aus psi' = (-i/hbar)(K psi) folgt d|psi|^2/dtau = (2/hbar) Im(conj psi (K psi)); für jede Teilmenge S der Gitterpunkte ist die Massenänderung in S gleich dem Fluss über den Rand von S, die Gesamtmasse bleibt erhalten, und für S = {m <= i} gilt die diskrete Stokes-Bilanz sum_(m <= i) rho'_m + J_i = 0 mit dem Schnittstrom J_i = -sum_(m <= i) sum_(n > i) sigma_mn; für antisymmetrisches, integrierbares sigma ist Integral sigma(x,y)(phi(x) - phi(y)) = 2 Integral sigma(x,y) phi(x) (Vertauschung x mit y); entlang des Segments von y nach x gilt Integral_0^1 D phi(y + s(x-y))(x-y) ds = phi(x) - phi(y), die Segmentkoordinaten x = z + (1-s)u, y = z - su haben die Jacobi-Determinante -u; die Gruppengeschwindigkeit von g(hbar k)/hbar in k ist g'(hbar k); das abgeschnittene Symbol chi_p h hat die Ableitung chi_p h' + chi_p' h; erfüllt R = rho entlang der Bahn R' + R div v = 0 und die Jacobi-Größe J' = (div v) J, so ist R J konstant (Äquivarianz); das Gaußpaket c exp(-|x-x_*|^2/(4hbar) + i Phase) in vier Dimensionen hat |psi|^2 = c^2 exp(-|x-x_*|^2/(2hbar)) und die Norm c^2 (2 pi hbar)^2, mit dem gedruckten Vorfaktor c = (2 pi hbar)^(-2) also (2 pi hbar)^(-2), was nur für 2 pi hbar = 1 gleich 1 ist; normiert ist es mit c = (2 pi hbar)^(-1).
-/



namespace Schnittstrom

open MeasureTheory Complex

/-! Übertragungsrate -/

noncomputable def sigma {X : Type*} (hbar : ℝ) (K : X → X → ℂ) (ψ : X → ℂ) (x y : X) : ℝ :=
  2 / hbar * (K x y * starRingEnd ℂ (ψ x) * ψ y).im

theorem antisymmetrie {X : Type*} (hbar : ℝ) (K : X → X → ℂ) (ψ : X → ℂ)
    (hK : ∀ x y, K y x = starRingEnd ℂ (K x y)) (x y : X) :
    sigma hbar K ψ y x = -sigma hbar K ψ x y := by
  unfold sigma
  have e : K y x * starRingEnd ℂ (ψ y) * ψ x
      = starRingEnd ℂ (K x y * starRingEnd ℂ (ψ x) * ψ y) := by
    rw [hK, map_mul, map_mul, Complex.conj_conj]
    ring
  rw [e, Complex.conj_im]
  ring

theorem bilanz_endlich {X : Type*} [Fintype X] (hbar : ℝ) (K : X → X → ℂ) (ψ : X → ℂ) (x : X) :
    ∑ y, sigma hbar K ψ x y = 2 / hbar * (starRingEnd ℂ (ψ x) * ∑ y, K x y * ψ y).im := by
  unfold sigma
  rw [Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring_nf

theorem bilanz_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (hbar : ℝ)
    (K : X → X → ℂ) (ψ : X → ℂ) (x : X) (hint : Integrable (fun y => K x y * ψ y) μ) :
    ∫ y, sigma hbar K ψ x y ∂μ = 2 / hbar * (starRingEnd ℂ (ψ x) * ∫ y, K x y * ψ y ∂μ).im := by
  unfold sigma
  rw [integral_const_mul, ← integral_const_mul (starRingEnd ℂ (ψ x))]
  have h := integral_im (𝕜 := ℂ) (hint.const_mul (starRingEnd ℂ (ψ x)))
  simp only [RCLike.im_to_complex] at h
  rw [← h]
  congr 1
  congr 1
  funext y
  ring_nf

/-- Zeitableitung der Dichte aus i hbar psi' = (K psi). -/
theorem dichte_ableitung (hbar : ℝ) (hh : hbar ≠ 0) (ψ : ℝ → ℂ) (A : ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-Complex.I / (hbar : ℂ) * A) t) :
    HasDerivAt (fun s => Complex.normSq (ψ s))
      (2 / hbar * (starRingEnd ℂ (ψ t) * A).im) t := by
  have hre : HasDerivAt (fun s => (ψ s).re) (-Complex.I / (hbar : ℂ) * A).re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hψ
    simpa using this
  have him : HasDerivAt (fun s => (ψ s).im) (-Complex.I / (hbar : ℂ) * A).im t := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hψ
    simpa using this
  have h := (hre.mul hre).add (him.mul him)
  have e : (fun s => Complex.normSq (ψ s)) = fun s => (ψ s).re * (ψ s).re + (ψ s).im * (ψ s).im := by
    funext s
    rw [Complex.normSq_apply]
  rw [e]
  convert h using 1
  have hc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
  field_simp
  ring

/-! Diskrete Erhaltungsbilanz -/

theorem block_null {X : Type*} [DecidableEq X] (σ : X → X → ℝ) (hσ : ∀ x y, σ y x = -σ x y)
    (S : Finset X) : ∑ x ∈ S, ∑ y ∈ S, σ x y = 0 := by
  have h : ∑ x ∈ S, ∑ y ∈ S, σ x y = -∑ x ∈ S, ∑ y ∈ S, σ x y := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun b _ => hσ a b)
  linarith

/-- Massenänderung in S ist gleich dem Fluss über den Rand von S. -/
theorem randfluss {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X → ℝ)
    (hσ : ∀ x y, σ y x = -σ x y) (S : Finset X) :
    ∑ x ∈ S, ∑ y, σ x y = ∑ x ∈ S, ∑ y ∈ Finset.univ.filter (fun y => y ∉ S), σ x y := by
  have e : ∀ x, ∑ y, σ x y = ∑ y ∈ Finset.univ.filter (fun y => y ∈ S), σ x y
      + ∑ y ∈ Finset.univ.filter (fun y => y ∉ S), σ x y := by
    intro x
    rw [Finset.sum_filter_add_sum_filter_not]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.filter_mem_eq_inter, Finset.univ_inter, block_null σ hσ S,
    zero_add]

theorem gesamtmasse {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X → ℝ)
    (hσ : ∀ x y, σ y x = -σ x y) : ∑ x, ∑ y, σ x y = 0 :=
  block_null σ hσ Finset.univ

/-- Diskrete Stokes-Bilanz am Schnitt i mit dem Schnittstrom J_i. -/
theorem stokes {n : ℕ} (σ : Fin n → Fin n → ℝ) (hσ : ∀ x y, σ y x = -σ x y) (i : Fin n) :
    ∑ m ∈ Finset.univ.filter (fun m => m ≤ i), ∑ y, σ m y
      + -(∑ m ∈ Finset.univ.filter (fun m => m ≤ i),
          ∑ k ∈ Finset.univ.filter (fun k => i < k), σ m k) = 0 := by
  rw [randfluss σ hσ]
  have e : Finset.univ.filter (fun y => y ∉ Finset.univ.filter (fun m : Fin n => m ≤ i))
      = Finset.univ.filter (fun k => i < k) := by
    ext k
    simp
  rw [e]
  ring

/-! Schwache Form über Vertauschung -/

theorem schwache_form {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (σ : X → X → ℝ) (hσ : ∀ x y, σ y x = -σ x y) (φ : X → ℝ)
    (h1 : Integrable (fun z : X × X => σ z.1 z.2 * φ z.1) (μ.prod μ)) :
    ∫ z, σ z.1 z.2 * (φ z.1 - φ z.2) ∂(μ.prod μ) = 2 * ∫ z, σ z.1 z.2 * φ z.1 ∂(μ.prod μ) := by
  have e2 : (fun z : X × X => σ z.1 z.2 * φ z.2)
      = (fun z : X × X => -(σ z.1 z.2 * φ z.1)) ∘ Prod.swap := by
    funext z
    simp [hσ z.2 z.1]
  have h2 : Integrable (fun z : X × X => σ z.1 z.2 * φ z.2) (μ.prod μ) := by
    rw [e2]
    exact h1.neg.swap
  have e : ∫ z, σ z.1 z.2 * φ z.2 ∂(μ.prod μ) = -∫ z, σ z.1 z.2 * φ z.1 ∂(μ.prod μ) := by
    rw [e2, ← integral_neg]
    exact integral_prod_swap (fun z : X × X => -(σ z.1 z.2 * φ z.1))
  have hs : (fun z : X × X => σ z.1 z.2 * (φ z.1 - φ z.2))
      = fun z => σ z.1 z.2 * φ z.1 - σ z.1 z.2 * φ z.2 := by
    funext z
    ring
  rw [hs, integral_sub h1 h2, e]
  ring

/-! Segment und Segmentkoordinaten -/

theorem segment_hauptsatz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (x y : E) :
    ∫ s in (0:ℝ)..1, fderiv ℝ φ (y + s • (x - y)) (x - y) = φ x - φ y := by
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s => φ (y + s • (x - y))) (fderiv ℝ φ (y + s • (x - y)) (x - y)) s := by
    intro s _
    have hγ : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    exact ((hφ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s hγ
  have hc : Continuous fun s : ℝ => fderiv ℝ φ (y + s • (x - y)) (x - y) := by
    have := hφ.continuous_fderiv (by norm_num)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

theorem segment_koordinaten (z u s : ℝ) :
    (z + (1 - s) * u) - (z - s * u) = u ∧
    !![1 - s, -u; -s, -u].det = -u := by
  constructor
  · ring
  · rw [Matrix.det_fin_two_of]
    ring

/-! Gruppengeschwindigkeit, Symbolableitung, Äquivarianz -/

theorem gruppengeschwindigkeit (g : ℝ → ℝ) (g' hbar k : ℝ) (hh : hbar ≠ 0)
    (hg : HasDerivAt g g' (hbar * k)) :
    HasDerivAt (fun k => g (hbar * k) / hbar) g' k := by
  have h := (hg.comp k ((hasDerivAt_id k).const_mul hbar)).div_const hbar
  convert h using 1
  field_simp

theorem symbolableitung (χp h : ℝ → ℝ) (χp' h' p : ℝ) (hχ : HasDerivAt χp χp' p)
    (hh : HasDerivAt h h' p) :
    HasDerivAt (fun q => χp q * h q) (χp p * h' + χp' * h p) p := by
  convert hχ.mul hh using 1
  ring

theorem aequivarianz (R Jc DR vx : ℝ → ℝ) (hR : ∀ τ, HasDerivAt R (DR τ) τ)
    (hJ : ∀ τ, HasDerivAt Jc (vx τ * Jc τ) τ) (hk : ∀ τ, DR τ + R τ * vx τ = 0) (τ τ0 : ℝ) :
    R τ * Jc τ = R τ0 * Jc τ0 := by
  have hd : ∀ t, HasDerivAt (fun t => R t * Jc t) 0 t := by
    intro t
    convert (hR t).mul (hJ t) using 1
    linear_combination (-(Jc t)) * hk t
  have hdiff : Differentiable ℝ (fun t => R t * Jc t) := fun t => (hd t).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun t => (hd t).deriv) τ τ0

/-! Normierung des Gaußpakets in vier Dimensionen -/

theorem gauss_betrag (c a θ : ℝ) :
    Complex.normSq ((c : ℂ) * Complex.exp (-(a : ℂ) + Complex.I * θ)) = c ^ 2 * Real.exp (-(2 * a)) := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have : (-(a : ℂ) + Complex.I * θ).re = -a := by simp
  rw [this, ← Real.exp_nat_mul]
  ring_nf

theorem gauss_norm (hbar c : ℝ) (hh : 0 < hbar) (x0 : EuclideanSpace ℝ (Fin 4)) :
    ∫ x : EuclideanSpace ℝ (Fin 4), c ^ 2 * Real.exp (-(1 / (2 * hbar)) * ‖x - x0‖ ^ 2)
      = c ^ 2 * (2 * Real.pi * hbar) ^ 2 := by
  rw [integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self (fun x => Real.exp (-(1 / (2 * hbar)) * ‖x‖ ^ 2)) x0]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin]
  rw [show ((4:ℕ) : ℝ) / 2 = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  field_simp

/-- Befund: mit dem gedruckten Vorfaktor (2 pi hbar)^(-2) ist die Norm (2 pi hbar)^(-2),
mit (2 pi hbar)^(-1) ist sie 1. -/
theorem gauss_vorfaktor (hbar : ℝ) (hh : 0 < hbar) (x0 : EuclideanSpace ℝ (Fin 4)) :
    (∫ x : EuclideanSpace ℝ (Fin 4),
        ((2 * Real.pi * hbar) ^ (-2 : ℤ)) ^ 2 * Real.exp (-(1 / (2 * hbar)) * ‖x - x0‖ ^ 2)
      = (2 * Real.pi * hbar) ^ (-2 : ℤ)) ∧
    ((2 * Real.pi * hbar) ^ (-2 : ℤ) = 1 ↔ 2 * Real.pi * hbar = 1) ∧
    (∫ x : EuclideanSpace ℝ (Fin 4),
        ((2 * Real.pi * hbar) ^ (-1 : ℤ)) ^ 2 * Real.exp (-(1 / (2 * hbar)) * ‖x - x0‖ ^ 2) = 1) := by
  have hp : 0 < 2 * Real.pi * hbar := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [gauss_norm hbar _ hh x0]
    have hq : (2 * Real.pi * hbar) ^ 2 ≠ 0 := by positivity
    field_simp
  · constructor
    · intro h
      rw [zpow_neg, inv_eq_one] at h
      have h2 : (2 * Real.pi * hbar) ^ (2:ℕ) = 1 := by exact_mod_cast h
      exact (pow_eq_one_iff_of_nonneg hp.le (by norm_num)).mp h2
    · intro h
      rw [h]
      simp
  · rw [gauss_norm hbar _ hh x0]
    have hq : (2 * Real.pi * hbar) ^ 2 ≠ 0 := by positivity
    field_simp

end Schnittstrom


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
