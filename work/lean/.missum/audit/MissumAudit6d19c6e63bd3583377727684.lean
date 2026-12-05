import Lean
import Mathlib
/-
Beweis: Produktmaß des Modenturms, exakte Normierung der Reglerfamilie, Massenentweichen, Normkürzung der Konditionierung und starrer Transport
Kapitel: 20
Baut auf: Konsistenz/Wahrscheinlichkeit/KonditionierteDichteFeld; Konsistenz/Lokal/GaussMomente
Aussage: Für sigma > 0 und hbar ungleich 0 ist das Betragsquadrat der Mode (pi sigma^2)^(-1/4) exp(-(x-c)^2/(2 sigma^2)) exp(i p x/hbar) die Dichte exp(-(x-c)^2/sigma^2)/sqrt(pi sigma^2), diese hat das Integral 1, und das Produkt endlich vieler solcher Dichten hat bezüglich des Produkt-Lebesguemaßes das Integral 1, unabhängig von hbar und b; die Kernwahrscheinlichkeit P(|x-c| <= R) ist höchstens 2R/(sqrt(pi) sigma) und geht für die breite Familie sigma = L hbar^(b/2) mit b < 0 und hbar gegen 0+ gegen null; der bedingte Quotient |Psi|^2/N ist unter Skalierung des Zustands mit einer Zahl ungleich 0 invariant (die Gesamtnorm kürzt) und für einen Produktzustand gleich der normierten Felddichte; für eine im Punkt x - t p differenzierbare Dichte f erfüllt rho(t, x) = f(x - t p) die Kontinuitätsgleichung zum konstanten Feld p, d. h. die Zeitableitung -f'(p) und die Divergenz sum_n p_n d_n rho = f'(p) heben sich auf.
-/



open MeasureTheory Real Filter Topology

noncomputable section

namespace TurmMassNormierung

/-! Einzelmodus: Dichte und Normierung -/

/-- Einzelmode der Reglerfamilie mit linearer Phase. -/
def mode (σ c p ħ x : ℝ) : ℂ :=
  (((π * σ ^ 2) ^ (-(1 : ℝ) / 4) * exp (-(x - c) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
    Complex.exp (((p * x / ħ : ℝ) : ℂ) * Complex.I)

/-- Gaußdichte der Mode. -/
def dens (σ c x : ℝ) : ℝ := exp (-(x - c) ^ 2 / σ ^ 2) / sqrt (π * σ ^ 2)

theorem mode_normSq (σ c p ħ x : ℝ) (hσ : 0 < σ) :
    ‖mode σ c p ħ x‖ ^ 2 = dens σ c x := by
  unfold mode dens
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have hA : 0 < π * σ ^ 2 := by positivity
  have h1 : ((π * σ ^ 2) ^ (-(1 : ℝ) / 4)) ^ 2 = 1 / sqrt (π * σ ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, Real.sqrt_eq_rpow, one_div,
      ← Real.rpow_neg hA.le]
    norm_num
  have h2 : exp (-(x - c) ^ 2 / (2 * σ ^ 2)) ^ 2 = exp (-(x - c) ^ 2 / σ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp; push_cast; ring
  rw [mul_pow, h1, h2]; ring

theorem dens_integral (σ c : ℝ) (hσ : 0 < σ) : ∫ x, dens σ c x = 1 := by
  unfold dens
  rw [integral_div]
  have h := integral_gaussian (1 / σ ^ 2)
  have hshift : ∫ x, exp (-(x - c) ^ 2 / σ ^ 2) = ∫ x, exp (-(1 / σ ^ 2) * x ^ 2) := by
    rw [← integral_sub_right_eq_self (fun x => exp (-(1 / σ ^ 2) * x ^ 2)) c]
    congr 1; funext x; congr 1; ring
  rw [hshift, h]
  have : π / (1 / σ ^ 2) = π * σ ^ 2 := by field_simp
  rw [this]
  exact div_self (Real.sqrt_pos.mpr (by positivity)).ne'

theorem dens_nonneg (σ c x : ℝ) : 0 ≤ dens σ c x := by
  unfold dens; positivity

/-! Produktmaß des endlichen Turms -/

theorem tower_normalized {ι : Type*} [Fintype ι] (σ c : ι → ℝ) (hσ : ∀ n, 0 < σ n) :
    ∫ x : ι → ℝ, ∏ n, dens (σ n) (c n) (x n) ∂(Measure.pi fun _ => volume) = 1 := by
  rw [integral_fintype_prod_eq_prod (fun n y => dens (σ n) (c n) y)]
  exact Finset.prod_eq_one (fun n _ => dens_integral (σ n) (c n) (hσ n))

/-- Die Turmnorm ist von hbar und vom Familienexponenten unabhängig. -/
theorem tower_family_normalized {ι : Type*} [Fintype ι] (L c : ι → ℝ) (hL : ∀ n, 0 < L n)
    (ħ b : ℝ) (hħ : 0 < ħ) :
    ∫ x : ι → ℝ, ∏ n, dens (L n * ħ ^ (b / 2)) (c n) (x n) ∂(Measure.pi fun _ => volume) = 1 :=
  tower_normalized _ c (fun n => mul_pos (hL n) (Real.rpow_pos_of_pos hħ _))

/-! Massenentweichen der breiten Familie -/

theorem core_prob_bound (σ c R : ℝ) (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∫ x in Set.Icc (c - R) (c + R), dens σ c x ≤ 2 * R / (sqrt π * σ) := by
  have hb : ∀ x ∈ Set.Icc (c - R) (c + R), ‖dens σ c x‖ ≤ 1 / (sqrt π * σ) := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg σ c x)]
    unfold dens
    rw [Real.sqrt_mul' π (by positivity), Real.sqrt_sq hσ.le]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (x - c) ^ 2 / σ ^ 2 := by positivity
    rw [neg_div]; linarith
  have h := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hb
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  calc ∫ x in Set.Icc (c - R) (c + R), dens σ c x
      ≤ ‖∫ x in Set.Icc (c - R) (c + R), dens σ c x‖ := Real.le_norm_self _
    _ ≤ 1 / (sqrt π * σ) * (c + R - (c - R)) := h
    _ = 2 * R / (sqrt π * σ) := by ring

theorem broad_family_escape (L R b : ℝ) (hb : b < 0) :
    Tendsto (fun ħ : ℝ => 2 * R / (sqrt π * (L * ħ ^ (b / 2)))) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < -(b / 2) := by linarith
  have h : Tendsto (fun ħ : ℝ => ħ ^ (-(b / 2))) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (-(b / 2)) (Or.inr hpos.le)).tendsto
    rw [Real.zero_rpow hpos.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h.const_mul (2 * R / (sqrt π * L))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  rw [Real.rpow_neg hħ'.le]
  rcases eq_or_ne L 0 with hL | hL
  · simp [hL]
  have hq : ħ ^ (b / 2) ≠ 0 := (Real.rpow_pos_of_pos hħ' _).ne'
  have hs : sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp

/-! Bedingter Quotient: Normkürzung und Produktzustand -/

variable {F : Type*} [MeasurableSpace F]

def cond (μ : Measure F) (P : F → ℝ) (φ : F) : ℝ := P φ / ∫ ψ, P ψ ∂μ

theorem cond_scale_invariant (μ : Measure F) (P : F → ℝ) (s : ℝ) (hs : s ≠ 0) (φ : F) :
    cond μ (fun ψ => s * P ψ) φ = cond μ P φ := by
  unfold cond
  rw [integral_const_mul]
  rcases eq_or_ne (∫ ψ, P ψ ∂μ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem cond_product (μ : Measure F) (A : ℝ) (B : F → ℝ) (hA : A ≠ 0) (φ : F) :
    cond μ (fun ψ => A * B ψ) φ = B φ / ∫ ψ, B ψ ∂μ :=
  cond_scale_invariant μ B A hA φ

/-! Starrer Transport erfüllt die Kontinuitätsgleichung zum konstanten Feld -/

theorem rigid_time_deriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (f' : (Fin n → ℝ) →L[ℝ] ℝ)
    (x p : Fin n → ℝ) (t : ℝ) (hf : HasFDerivAt f f' (x - t • p)) :
    HasDerivAt (fun s => f (x - s • p)) (-(f' p)) t := by
  have hl : HasDerivAt (fun s : ℝ => x - s • p) (-p) t := by
    simpa using ((hasDerivAt_id t).smul_const p).const_sub x
  have := hf.comp_hasDerivAt t hl
  simpa using this

theorem rigid_partial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (f' : (Fin n → ℝ) →L[ℝ] ℝ)
    (x p : Fin n → ℝ) (t : ℝ) (i : Fin n) (hf : HasFDerivAt f f' (x - t • p)) :
    HasDerivAt (fun y : ℝ => f (x + y • Pi.single i 1 - t • p)) (f' (Pi.single i 1)) (0 : ℝ) := by
  set e : Fin n → ℝ := Pi.single i 1 with he
  have h0 : HasDerivAt (fun y : ℝ => y • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hl := (h0.const_add x).sub_const (t • p)
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • e - t • p) := by simpa using hf
  simpa only [Function.comp_def] using hf'.comp_hasDerivAt 0 hl

theorem rigid_continuity {n : ℕ} (f' : (Fin n → ℝ) →L[ℝ] ℝ) (p : Fin n → ℝ) :
    -(f' p) + ∑ i, p i * f' (Pi.single i 1) = 0 := by
  have hp : p = ∑ i, p i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have : f' p = ∑ i, p i * f' (Pi.single i 1) := by
    conv_lhs => rw [hp]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  rw [this]; ring

end TurmMassNormierung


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
