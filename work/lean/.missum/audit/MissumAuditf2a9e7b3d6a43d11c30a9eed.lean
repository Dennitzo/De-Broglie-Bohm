import Lean
import Mathlib
/-
Beweis: Weyl-Kern des abgeschnittenen Uhrsymbols: konjugierte Symmetrie, Hilbert-Schmidt-Variablenwechsel, Selbstadjungiertheit, unitäre Gruppe, Dyson-Schranke und tau-Konter
Kapitel: 19
Baut auf: Funktional/Modenturm/Uhr/GeometrieuhrSymbol; Funktional/Modenturm/Quantisierung
Aussage: Für reelles Symbol a, reelles c und eine in v ungerade reelle Phase L ist der Kern K(x,y) = c Integral exp(i L(x-y,p)) a((x+y)/2, p) dp konjugiert symmetrisch, K(y,x) = conj K(x,y), insbesondere G(-v) = conj G(v) für G(v) = c Integral g(p) e^(i v p/hbar) dp mit reellem g (in einer wie in vier Dimensionen); für ein translations- und spiegelungsinvariantes Maß gilt der Variablenwechsel u = (x+y)/2, v = x-y in der Form Integral Integral F((x+y)/2, x-y) dy dx = Integral Integral F(u,v) dv du für messbares F >= 0, also Integral Integral f((x+y)/2) g(x-y) = (Integral f)(Integral g) (Faktorisierung der Hilbert-Schmidt-Norm, Plancherel nicht formalisiert); sqrt((2 pi hbar)^(-4) A) = (2 pi hbar)^(-2) sqrt A; ein beschränkter Operator mit symmetrischem Skalarprodukt ist selbstadjungiert, eine Kernmatrix mit K_ij = conj K_ji ist hermitesch und als Operator symmetrisch; für selbstadjungiertes A ist exp(-i t A) unitär mit Ableitung -iA bei t = 0; Dyson-Glieder mit Norm höchstens (M t)^n/n! sind summierbar mit Summe vom Betrag höchstens e^(M t), und das Simplexvolumen ist Integral_0^t s^n/n! ds = t^(n+1)/(n+1)!; für psi' = c h_tau psi und die eingefrorene Entwicklung phi' = c h_(tau_0) phi mit phi(tau_0) = psi(tau_0) unterscheiden sich die zweiten Ableitungen bei tau_0 genau um c (d h/d tau)(psi(tau_0)).
-/



namespace WeylKern

open MeasureTheory Complex

/-! Konjugierte Symmetrie des Weyl-Kerns -/

/-- Allgemeiner Weyl-Kern mit reellem Symbol und ungerader Phase. -/
noncomputable def kern {E P : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace P]
    (μ : Measure P) (c : ℝ) (L : E → P → ℝ) (a : E → P → ℝ) (x y : E) : ℂ :=
  (c : ℂ) * ∫ p, Complex.exp (Complex.I * (L (x - y) p : ℂ)) * (a ((1 / 2 : ℝ) • (x + y)) p : ℂ) ∂μ

theorem kern_symmetrie {E P : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace P]
    (μ : Measure P) (c : ℝ) (L : E → P → ℝ) (hL : ∀ v p, L (-v) p = -L v p)
    (a : E → P → ℝ) (x y : E) :
    kern μ c L a y x = starRingEnd ℂ (kern μ c L a x y) := by
  unfold kern
  rw [map_mul, ← integral_conj, Complex.conj_ofReal]
  congr 1
  congr 1
  funext p
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, add_comm y x, show y - x = -(x - y) by abel, hL]
  push_cast
  ring_nf

/-- Fourier-Kern eines reellen Symbols: G(-v) = conj G(v). -/
theorem fourier_konjugiert (μ : Measure ℝ) (c hbar : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    (c : ℂ) * ∫ p, Complex.exp (Complex.I * ((-v) * p / hbar : ℝ)) * (g p : ℂ) ∂μ
      = starRingEnd ℂ ((c : ℂ) * ∫ p, Complex.exp (Complex.I * (v * p / hbar : ℝ)) * (g p : ℂ) ∂μ) := by
  rw [map_mul, ← integral_conj, Complex.conj_ofReal]
  congr 1
  congr 1
  funext p
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  ring_nf

/-! Variablenwechsel der Hilbert-Schmidt-Norm -/

theorem mittelpunkt_wechsel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    (F : E × E → ENNReal) (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F ((1 / 2 : ℝ) • (x + y), x - y) ∂μ ∂μ = ∫⁻ u, ∫⁻ v, F (u, v) ∂μ ∂μ := by
  have s1 : ∀ x, ∫⁻ y, F ((1 / 2 : ℝ) • (x + y), x - y) ∂μ
      = ∫⁻ v, F (x - (1 / 2 : ℝ) • v, v) ∂μ := by
    intro x
    rw [← lintegral_sub_left_eq_self (fun y => F ((1 / 2 : ℝ) • (x + y), x - y)) x]
    congr 1
    funext v
    congr 2
    · module
    · abel
  simp_rw [s1]
  have hm : Measurable (fun z : E × E => F (z.1 - (1 / 2 : ℝ) • z.2, z.2)) :=
    hF.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have s3 : ∀ v, ∫⁻ x, F (x - (1 / 2 : ℝ) • v, v) ∂μ = ∫⁻ u, F (u, v) ∂μ := by
    intro v
    exact lintegral_sub_right_eq_self (fun u => F (u, v)) ((1 / 2 : ℝ) • v)
  simp_rw [s3]
  exact lintegral_lintegral_swap (hF.comp measurable_swap).aemeasurable

/-- Faktorisierung: Integral Integral f((x+y)/2) g(x-y) = (Integral f)(Integral g). -/
theorem hs_faktorisierung {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    (f g : E → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, f ((1 / 2 : ℝ) • (x + y)) * g (x - y) ∂μ ∂μ = (∫⁻ u, f u ∂μ) * ∫⁻ v, g v ∂μ := by
  have h := mittelpunkt_wechsel μ (fun z => f z.1 * g z.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  simp only at h
  rw [h]
  simp_rw [lintegral_const_mul _ hg]
  exact lintegral_mul_const _ hf

/-- Die Voraussetzungen gelten für das Lebesgue-Maß auf der reellen Achse. -/
theorem hs_reell (f g : ℝ → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, f ((1 / 2 : ℝ) • (x + y)) * g (x - y) = (∫⁻ u, f u) * ∫⁻ v, g v :=
  hs_faktorisierung volume f g hf hg

/-- Die Voraussetzungen gelten für das Lebesgue-Maß auf dem vierdimensionalen Raum. -/
theorem hs_vierdimensional (f g : EuclideanSpace ℝ (Fin 4) → ENNReal)
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, f ((1 / 2 : ℝ) • (x + y)) * g (x - y) = (∫⁻ u, f u) * ∫⁻ v, g v :=
  hs_faktorisierung volume f g hf hg

/-- Normierungsfaktor in vier Dimensionen: Wurzel aus (2 pi hbar)^(-4) A. -/
theorem faktor (hbar A : ℝ) (hh : 0 < hbar) :
    Real.sqrt ((2 * Real.pi * hbar) ^ (-4 : ℤ) * A)
      = (2 * Real.pi * hbar) ^ (-2 : ℤ) * Real.sqrt A := by
  have hp : 0 < 2 * Real.pi * hbar := by positivity
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  rw [show (-4 : ℤ) = (-2) * 2 by norm_num, zpow_mul]
  rw [show ((2 * Real.pi * hbar) ^ (-2 : ℤ)) ^ (2 : ℤ) = ((2 * Real.pi * hbar) ^ (-2 : ℤ)) ^ (2 : ℕ)
    by norm_cast]
  exact Real.sqrt_sq (by positivity)

/-! Selbstadjungiertheit -/

theorem selbstadjungiert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H)
    (hA : ∀ φ ψ, inner ℂ (A φ) ψ = inner ℂ φ (A ψ)) : IsSelfAdjoint A :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA

/-- Diskreter Kern mit K_ij = conj K_ji: hermitesch und als Operator symmetrisch. -/
theorem kernmatrix_symmetrisch {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : ∀ i j, K i j = starRingEnd ℂ (K j i)) :
    K.IsHermitian ∧ (Matrix.toEuclideanLin K).IsSymmetric := by
  have hH : K.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    rw [hK i j]
    rfl
  exact ⟨hH, Matrix.isSymmetric_toEuclideanLin_iff.mpr hH⟩

/-! Unitäre Gruppe -/

theorem unitaere_gruppe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (-(Complex.I • A))) ∈ unitary (H →L[ℂ] H) := by
  have ht : IsSelfAdjoint (t : ℂ) := Complex.conj_ofReal t
  have hs : -((t : ℂ) • A) ∈ selfAdjoint (H →L[ℂ] H) := (ht.smul hA).neg
  have h := (selfAdjoint.expUnitary ⟨-((t : ℂ) • A), hs⟩).prop
  rw [selfAdjoint.expUnitary_coe] at h
  convert h using 2
  rw [smul_neg, smul_neg, smul_comm]

theorem unitaere_ableitung {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (-(Complex.I • A))))
      (-(Complex.I • A)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (-(Complex.I • A)))) (-(Complex.I • A)) 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-(Complex.I • A)) 0
    simpa using h
  rw [← Complex.ofReal_zero] at h1
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0:ℝ) := by
    simpa using Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) (0:ℝ)
    (h1.hasFDerivAt.restrictScalars ℝ) hc
  simpa using h2

/-! Dyson-Reihe -/

theorem dyson_konvergenz {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (T : ℕ → X) (M t : ℝ) (hT : ∀ n, ‖T n‖ ≤ (M * t) ^ n / n.factorial) :
    Summable T ∧ ‖∑' n, T n‖ ≤ Real.exp (M * t) := by
  have hg : HasSum (fun n : ℕ => (M * t) ^ n / n.factorial) (Real.exp (M * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (M * t)
  exact ⟨Summable.of_norm_bounded hg.summable hT, tsum_of_norm_bounded hg hT⟩

/-- Simplexvolumen: Integral_0^t s^n/n! ds = t^(n+1)/(n+1)!. -/
theorem simplex (n : ℕ) (t : ℝ) :
    ∫ s in (0:ℝ)..t, s ^ n / n.factorial = t ^ (n + 1) / (n + 1).factorial := by
  rw [intervalIntegral.integral_div, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! tau-Konter: zweite Ableitung gegen eingefrorene Entwicklung -/

theorem tau_konter {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : ℂ) (h : ℝ → H →L[ℝ] H) (h' : H →L[ℝ] H) (ψ φ : ℝ → H) (ψ' φ' : H) (t0 : ℝ)
    (hh : HasDerivAt h h' t0) (hψ : HasDerivAt ψ ψ' t0) (hφ : HasDerivAt φ φ' t0)
    (hψe : ψ' = c • h t0 (ψ t0)) (hφe : φ' = c • h t0 (φ t0)) (h0 : φ t0 = ψ t0) :
    HasDerivAt (fun t => c • h t (ψ t)) (c • (h' (ψ t0) + h t0 (c • h t0 (ψ t0)))) t0 ∧
    HasDerivAt (fun t => c • h t0 (φ t)) (c • h t0 (c • h t0 (ψ t0))) t0 ∧
    c • (h' (ψ t0) + h t0 (c • h t0 (ψ t0))) - c • h t0 (c • h t0 (ψ t0)) = c • h' (ψ t0) := by
  refine ⟨?_, ?_, ?_⟩
  · have := (hh.clm_apply hψ).const_smul c
    rw [hψe] at this
    exact this
  · have := ((hasDerivAt_const t0 (h t0)).clm_apply hφ).const_smul c
    rw [hφe, h0] at this
    simpa using this
  · rw [smul_add]
    abel

end WeylKern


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
