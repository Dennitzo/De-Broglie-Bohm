import Lean
import Mathlib
/-
Beweis: Spektraldarstellung, Cauchy-Norm und Skalaruhrfluss des Interferenzzustands
Kapitel: 11
Baut auf: Bounce/Interferenz/InterferenzZustand; Bounce/Interferenz/Stromkurve
Aussage: Für sigma > 0 ist f(s) = 1/(sigma - i s) das Integral von e^(-sigma k) e^(iks) über k > 0, Psi_0 ist das Integral von e^(-sigma|p|) e^(i|p|phi) e^(ip alpha) über alle p (nur positive Frequenzen in phi), und bei festem phi gelten das Normintegral von R_0^2 gleich 2 pi/sigma, das Integral von J^phi gleich pi/sigma^2, der chirale Zweig hat Norm pi/sigma, und mit Psi = (sigma/sqrt pi) Psi_0 ist der Gesamtfluss eins.
-/



namespace SpektralNorm
noncomputable section
open MeasureTheory Filter Topology Complex Set

def f (s x : ℝ) : ℂ := 1/((s:ℂ)-I*x)
def psi0 (s a p : ℝ) : ℂ := f s (p+a)+f s (p-a)

theorem denom_ne (s x : ℝ) (hs : 0 < s) : (s:ℂ)-I*x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- Laplace-Darstellung: positive Spektralfrequenzen von -i d_phi. -/
theorem laplace_representation (s x : ℝ) (hs : 0 < s) :
    ∫ k in Ioi (0:ℝ), Complex.exp (((-(s*k):ℝ)):ℂ)*Complex.exp (I*((k*x:ℝ):ℂ))=f s x := by
  have ha : (-(s:ℂ)+I*x).re < 0 := by simp; linarith
  have hfun : (fun k : ℝ => Complex.exp (((-(s*k):ℝ)):ℂ)*Complex.exp (I*((k*x:ℝ):ℂ)))=
      fun k : ℝ => Complex.exp ((-(s:ℂ)+I*x)*k) := by
    funext k; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfun, integral_exp_mul_complex_Ioi ha 0]
  have h1 := denom_ne s x hs
  have h2 : -(s:ℂ)+I*x ≠ 0 := by
    intro h; apply h1; linear_combination (-1:ℂ)*h
  unfold f
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- Inverse Fourierdarstellung in alpha: Psi_0 ist das Integral von e^(-sigma|p|) e^(i|p|phi) e^(ip alpha). -/
theorem inverse_fourier (s a p : ℝ) (hs : 0 < s) :
    ∫ k : ℝ, Complex.exp (((-(s*|k|):ℝ)):ℂ)*Complex.exp (I*((|k| * p:ℝ):ℂ))*
      Complex.exp (I*((k*a:ℝ):ℂ))=psi0 s a p := by
  set φf := fun k : ℝ => Complex.exp (((-(s*|k|):ℝ)):ℂ)*Complex.exp (I*((|k| * p:ℝ):ℂ))*
      Complex.exp (I*((k*a:ℝ):ℂ)) with hφ
  have hR : EqOn φf (fun k : ℝ => Complex.exp ((-(s:ℂ)+I*((p+a:ℝ):ℂ))*k)) (Ioi 0) := by
    intro k hk
    have hk' : |k|=k := abs_of_pos hk
    simp only [hφ, hk']
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hL : EqOn φf (fun k : ℝ => Complex.exp (((s:ℂ)-I*((p-a:ℝ):ℂ))*k)) (Iic 0) := by
    intro k hk
    have hk' : |k|= -k := abs_of_nonpos hk
    simp only [hφ, hk']
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have haR : (-(s:ℂ)+I*((p+a:ℝ):ℂ)).re < 0 := by simp; linarith
  have haL : 0 < ((s:ℂ)-I*((p-a:ℝ):ℂ)).re := by simp; linarith
  have iR : IntegrableOn φf (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi haR 0).congr_fun hR.symm measurableSet_Ioi
  have iL : IntegrableOn φf (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic haL 0).congr_fun hL.symm measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, setIntegral_congr_fun measurableSet_Iic hL,
    setIntegral_congr_fun measurableSet_Ioi hR, integral_exp_mul_complex_Iic haL,
    integral_exp_mul_complex_Ioi haR]
  have h1 := denom_ne s (p+a) hs
  have h2 := denom_ne s (p-a) hs
  have h3 : -(s:ℂ)+I*((p+a:ℝ):ℂ) ≠ 0 := by
    intro h; apply h1; linear_combination (-1:ℂ)*h
  unfold psi0 f
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- Bausteine der Dichte und des Stroms. -/
def D (s a p : ℝ) := (s^2+(p+a)^2)*(s^2+(p-a)^2)
def density (s a p : ℝ) := 4*(s^2+p^2)/D s a p
def pp (s a p : ℝ) := s*((s^2+p^2)^2+4*a^2*p^2-a^4)/((s^2+p^2)*D s a p)
def g (s x : ℝ) := s/(s^2+x^2)

theorem D_pos (s a p : ℝ) (hs : 0 < s) : 0 < D s a p := by unfold D; positivity

theorem density_nonneg (s a p : ℝ) (hs : 0 < s) : 0 ≤ density s a p := by
  have := D_pos s a p hs
  unfold density; positivity

theorem density_continuous (s p : ℝ) (hs : 0 < s) : Continuous (fun a => density s a p) := by
  have h1 : ∀ a, (s^2+(p+a)^2)*(s^2+(p-a)^2) ≠ 0 := fun a => by positivity
  unfold density D
  exact continuous_const.div (by fun_prop) h1

/-- Integrabilität von 1/(sigma^2 + (c + alpha)^2). -/
theorem lorentz_integrable (s c : ℝ) (hs : 0 < s) :
    Integrable (fun a : ℝ => 1/(s^2+(c+a)^2)) := by
  have h0 := (integrable_inv_one_add_sq.comp_div hs.ne').const_mul (1/s^2)
  have h1 := h0.comp_add_right c
  convert h1 using 1
  funext a
  have hq : s^2+(a+c)^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem density_le (s a p : ℝ) (hs : 0 < s) :
    density s a p ≤ 2*(1/(s^2+(p+a)^2))+2*(1/(s^2+(-p+a)^2)) := by
  have hu : 0 < s^2+(p+a)^2 := by positivity
  have hv : 0 < s^2+(-p+a)^2 := by positivity
  have hD : D s a p=(s^2+(p+a)^2)*(s^2+(-p+a)^2) := by unfold D; ring
  unfold density
  rw [hD, div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg a]

theorem density_integrable (s p : ℝ) (hs : 0 < s) : Integrable (fun a => density s a p) := by
  have hb := ((lorentz_integrable s p hs).const_mul 2).add ((lorentz_integrable s (-p) hs).const_mul 2)
  apply hb.mono' (density_continuous s p hs).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg s a p hs)]
  exact density_le s a p hs

/-- Grenzwert-Hilfssätze. -/
theorem ratio_log_tendsto (s p : ℝ) (hs : 0 < s) (l : Filter ℝ)
    (hz : Tendsto (fun a : ℝ => a⁻¹) l (𝓝 0)) (hne : ∀ᶠ a in l, a ≠ 0) :
    Tendsto (fun a => Real.log (s^2+(p+a)^2)-Real.log (s^2+(p-a)^2)) l (𝓝 0) := by
  have hc : ContinuousAt (fun z : ℝ => Real.log ((s^2*z^2+(p*z+1)^2)/(s^2*z^2+(p*z-1)^2))) 0 := by
    apply ContinuousAt.log
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · norm_num
  have h := hc.tendsto.comp hz
  norm_num at h
  apply h.congr'
  filter_upwards [hne] with a ha
  have hu : 0 < s^2+(p+a)^2 := by positivity
  have hv : 0 < s^2+(p-a)^2 := by positivity
  simp only [Function.comp_apply]
  rw [← Real.log_div hu.ne' hv.ne']
  apply congrArg Real.log
  field_simp

theorem arctan_top (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun a : ℝ => Real.arctan ((c+a)/s)) atTop (𝓝 (Real.pi/2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_atTop_add_const_left _ c tendsto_id).atTop_div_const hs)

theorem arctan_bot (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun a : ℝ => Real.arctan ((c+a)/s)) atBot (𝓝 (-(Real.pi/2))) :=
  (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_atBot_add_const_left _ c tendsto_id).atBot_div_const hs)

theorem arctan_minus_top (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun a : ℝ => Real.arctan ((c-a)/s)) atTop (𝓝 (-(Real.pi/2))) := by
  have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_atBot_add_const_left _ c tendsto_neg_atTop_atBot).atBot_div_const hs)
  simpa [sub_eq_add_neg] using h

theorem arctan_minus_bot (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun a : ℝ => Real.arctan ((c-a)/s)) atBot (𝓝 (Real.pi/2)) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_atTop_add_const_left _ c tendsto_neg_atBot_atTop).atTop_div_const hs)
  simpa [sub_eq_add_neg] using h

/-- Stammfunktion der Dichte für phi ungleich 0. -/
def W (s a p : ℝ) := (Real.arctan ((p+a)/s)-Real.arctan ((p-a)/s))/s+
  (Real.log (s^2+(p+a)^2)-Real.log (s^2+(p-a)^2))/(2*p)

theorem W_derivative (s a p : ℝ) (hs : 0 < s) (hp : p ≠ 0) :
    HasDerivAt (fun x => W s x p) (density s a p) a := by
  have hu := (hasDerivAt_id a).const_add p
  have hv := (hasDerivAt_id a).const_sub p
  have h1 := (Real.hasDerivAt_arctan ((p+a)/s)).comp a (hu.div_const s)
  have h2 := (Real.hasDerivAt_arctan ((p-a)/s)).comp a (hv.div_const s)
  have hqu : 0 < s^2+(p+a)^2 := by positivity
  have hqv : 0 < s^2+(p-a)^2 := by positivity
  have h3 := ((hasDerivAt_const a (s^2)).add (hu.pow 2)).log hqu.ne'
  have h4 := ((hasDerivAt_const a (s^2)).add (hv.pow 2)).log hqv.ne'
  have h := ((h1.sub h2).div_const s).add ((h3.sub h4).div_const (2*p))
  convert h using 1
  have e1 : 1+((p+a)/s)^2 ≠ 0 := ne_of_gt (by positivity)
  have e2 : 1+((p-a)/s)^2 ≠ 0 := ne_of_gt (by positivity)
  simp only [id, Pi.add_apply, Pi.pow_apply]
  unfold density D
  field_simp
  ring

/-- Normintegral von R_0^2 bei phi ungleich 0: 2 pi/sigma. -/
theorem norm_integral_ne (s p : ℝ) (hs : 0 < s) (hp : p ≠ 0) :
    ∫ a, density s a p=2*Real.pi/s := by
  have htop : Tendsto (fun a => W s a p) atTop (𝓝 ((Real.pi/2- -(Real.pi/2))/s+0/(2*p))) :=
    (((arctan_top s p hs).sub (arctan_minus_top s p hs)).div_const s).add
      ((ratio_log_tendsto s p hs atTop tendsto_inv_atTop_zero
        (eventually_ne_atTop 0)).div_const (2*p))
  have hbot : Tendsto (fun a => W s a p) atBot (𝓝 ((-(Real.pi/2)-Real.pi/2)/s+0/(2*p))) :=
    (((arctan_bot s p hs).sub (arctan_minus_bot s p hs)).div_const s).add
      ((ratio_log_tendsto s p hs atBot tendsto_inv_atBot_zero
        (eventually_ne_atBot 0)).div_const (2*p))
  rw [integral_of_hasDerivAt_of_tendsto (fun a => W_derivative s a p hs hp)
    (density_integrable s p hs) hbot htop]
  field_simp
  ring

/-- Stammfunktion bei phi = 0. -/
theorem W0_derivative (s a : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => 2*Real.arctan ((0+x)/s)/s+2*x/(s^2+x^2)) (density s a 0) a := by
  have hu := (hasDerivAt_id a).const_add 0
  have h1 := ((Real.hasDerivAt_arctan ((0+a)/s)).comp a (hu.div_const s)).const_mul 2
  have hq : 0 < s^2+a^2 := by positivity
  have h2 := ((hasDerivAt_id a).const_mul 2).div ((hasDerivAt_const a (s^2)).add ((hasDerivAt_id a).pow 2)) hq.ne'
  have h := (h1.div_const s).add h2
  convert h using 1
  have e1 : 1+((0+a)/s)^2 ≠ 0 := ne_of_gt (by positivity)
  simp only [id, Pi.add_apply, Pi.pow_apply]
  unfold density D
  field_simp
  ring

theorem two_over_tendsto (s : ℝ) (hs : 0 < s) (l : Filter ℝ)
    (hz : Tendsto (fun a : ℝ => a⁻¹) l (𝓝 0)) (hne : ∀ᶠ a in l, a ≠ 0) :
    Tendsto (fun a : ℝ => 2*a/(s^2+a^2)) l (𝓝 0) := by
  have hc : ContinuousAt (fun z : ℝ => 2*z/(s^2*z^2+1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h := hc.tendsto.comp hz
  norm_num at h
  apply h.congr'
  filter_upwards [hne] with a ha
  simp only [Function.comp_apply]
  field_simp

theorem norm_integral_zero (s : ℝ) (hs : 0 < s) :
    ∫ a, density s a 0=2*Real.pi/s := by
  have htop := (((arctan_top s 0 hs).const_mul 2).div_const s).add
    (two_over_tendsto s hs atTop tendsto_inv_atTop_zero (eventually_ne_atTop 0))
  have hbot := (((arctan_bot s 0 hs).const_mul 2).div_const s).add
    (two_over_tendsto s hs atBot tendsto_inv_atBot_zero (eventually_ne_atBot 0))
  rw [integral_of_hasDerivAt_of_tendsto (fun a => W0_derivative s a hs)
    (density_integrable s 0 hs) hbot htop]
  field_simp
  ring

/-- Cauchy-Norm: das Integral von R_0^2 über alpha ist 2 pi/sigma für jedes phi. -/
theorem cauchy_norm (s p : ℝ) (hs : 0 < s) : ∫ a, density s a p=2*Real.pi/s := by
  rcases eq_or_ne p 0 with h | h
  · rw [h]; exact norm_integral_zero s hs
  · exact norm_integral_ne s p hs h

/-- Chiraler Zweig: Norm pi/sigma. -/
theorem chiral_norm (s p : ℝ) (hs : 0 < s) : ∫ a, 1/(s^2+(p+a)^2)=Real.pi/s := by
  have hd : ∀ a, HasDerivAt (fun x => Real.arctan ((p+x)/s)/s) (1/(s^2+(p+a)^2)) a := by
    intro a
    have h := ((Real.hasDerivAt_arctan ((p+a)/s)).comp a
      (((hasDerivAt_id a).const_add p).div_const s)).div_const s
    convert h using 1
    have e1 : 1+((p+a)/s)^2 ≠ 0 := ne_of_gt (by positivity)
    have hq : s^2+(p+a)^2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  rw [integral_of_hasDerivAt_of_tendsto hd (lorentz_integrable s p hs)
    ((arctan_bot s p hs).div_const s) ((arctan_top s p hs).div_const s)]
  field_simp
  ring

/-- Stromfunktion (wie in Bounce/Interferenz/Stromkurve). -/
def G (s x : ℝ) := x/(2*s*(s^2+x^2))+Real.arctan (x/s)/(2*s^2)
def F (s a p : ℝ) := G s (p+a)-G s (p-a)+2*s*a/D s a p

theorem G_derivative (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (G s) (s/(s^2+x^2)^2) x := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hb : s^2+x^2 ≠ 0 := ne_of_gt (show 0 < s^2+x^2 by positivity)
  have hd : 2*s*(s^2+x^2) ≠ 0 := by positivity
  have hden := ((hasDerivAt_const x (s^2)).add ((hasDerivAt_id x).pow 2)).const_mul (2*s)
  have hfirst := (hasDerivAt_id x).div hden hd
  have hsecond := ((Real.hasDerivAt_arctan (x/s)).comp x ((hasDerivAt_id x).div_const s)).div_const (2*s^2)
  convert hfirst.add hsecond using 1
  have hother : 1+(x/s)^2 ≠ 0 := ne_of_gt (show 0 < 1+(x/s)^2 by positivity)
  simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  field_simp; ring

theorem F_alpha_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => F s x p) (density s a p*pp s a p) a := by
  have hu := (hasDerivAt_const a p).add (hasDerivAt_id a)
  have hv := (hasDerivAt_const a p).sub (hasDerivAt_id a)
  have hGu := (G_derivative s (p+a) hs).comp a hu
  have hGv := (G_derivative s (p-a) hs).comp a hv
  have hden := ((hasDerivAt_const a (s^2)).add (hu.pow 2)).mul
    ((hasDerivAt_const a (s^2)).add (hv.pow 2))
  have hd : D s a p ≠ 0 := (D_pos s a p hs).ne'
  have hq := ((hasDerivAt_id a).const_mul (2*s)).div hden hd
  have h := (hGu.sub hGv).add hq
  convert h using 1
  have h1 : s^2+(p+a)^2 ≠ 0 := ne_of_gt (by positivity)
  have h2 : s^2+(p-a)^2 ≠ 0 := ne_of_gt (by positivity)
  have h3 : s^2+p^2 ≠ 0 := ne_of_gt (by positivity)
  simp only [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  unfold density pp D
  field_simp
  ring

theorem F_tendsto_top (s p : ℝ) (hs : 0 < s) :
    Tendsto (fun a => F s a p) atTop (𝓝 (Real.pi/(2*s^2))) := by
  have hG1 : Tendsto (fun a : ℝ => (p+a)/(2*s*(s^2+(p+a)^2))) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => (p*z+1)*z/(2*s*(s^2*z^2+(p*z+1)^2))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hs.ne'])
    have h := hc.tendsto.comp tendsto_inv_atTop_zero
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [Function.comp_apply]
    have hq : 0 < s^2+(p+a)^2 := by positivity
    field_simp
  have hG2 : Tendsto (fun a : ℝ => (p-a)/(2*s*(s^2+(p-a)^2))) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => (p*z-1)*z/(2*s*(s^2*z^2+(p*z-1)^2))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hs.ne'])
    have h := hc.tendsto.comp tendsto_inv_atTop_zero
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [Function.comp_apply]
    have hq : 0 < s^2+(p-a)^2 := by positivity
    field_simp
  have hQ : Tendsto (fun a => 2*s*a/D s a p) atTop (𝓝 0) := by
    have hc : ContinuousAt
        (fun z : ℝ => 2*s*z^3/((s^2*z^2+(p*z+1)^2)*(s^2*z^2+(p*z-1)^2))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hs.ne'])
    have h := hc.tendsto.comp tendsto_inv_atTop_zero
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [Function.comp_apply]
    have hD := D_pos s a p hs
    unfold D at hD ⊢
    field_simp
  have hA1 := (arctan_top s p hs).div_const (2*s^2)
  have hA2 := (arctan_minus_top s p hs).div_const (2*s^2)
  have h := (((hG1.add hA1).sub (hG2.add hA2))).add hQ
  have he : 0+Real.pi/2/(2*s^2)-(0+-(Real.pi/2)/(2*s^2))+0=Real.pi/(2*s^2) := by
    field_simp; ring
  rw [he] at h
  apply h.congr
  intro a
  simp only [F, G]

theorem F_odd_alpha (s a p : ℝ) : F s (-a) p= -F s a p := by
  have hD : D s (-a) p=D s a p := by unfold D; ring
  unfold F
  rw [hD, show p+ -a=p-a by ring, show p- -a=p+a by ring]
  ring

theorem F_tendsto_bot (s p : ℝ) (hs : 0 < s) :
    Tendsto (fun a => F s a p) atBot (𝓝 (-(Real.pi/(2*s^2)))) := by
  have h := (F_tendsto_top s p hs).neg.comp tendsto_neg_atBot_atTop
  apply h.congr
  intro a
  simp only [Function.comp]
  rw [F_odd_alpha]
  ring

theorem pp_abs_le (s a p : ℝ) (hs : 0 < s) : |pp s a p| ≤ 2/s := by
  have hgb : ∀ x, 0 < g s x ∧ g s x ≤ 1/s := by
    intro x
    have hq : 0 < s^2+x^2 := by positivity
    constructor
    · unfold g; positivity
    · unfold g
      rw [div_le_div_iff₀ hq hs]
      nlinarith [sq_nonneg x]
  have hrep : pp s a p=g s (p+a)+g s (p-a)-g s p := by
    have hu : s^2+(p+a)^2 ≠ 0 := ne_of_gt (by positivity)
    have hv : s^2+(p-a)^2 ≠ 0 := ne_of_gt (by positivity)
    have hp : s^2+p^2 ≠ 0 := ne_of_gt (by positivity)
    unfold pp g D
    field_simp
    ring
  obtain ⟨u1, u2⟩ := hgb (p+a)
  obtain ⟨v1, v2⟩ := hgb (p-a)
  obtain ⟨w1, w2⟩ := hgb p
  rw [hrep, abs_le]
  constructor <;> linarith [show 2/s=1/s+1/s by ring]

theorem current_integrable (s p : ℝ) (hs : 0 < s) :
    Integrable (fun a => density s a p*pp s a p) := by
  have h2 : ∀ a, (s^2+p^2)*((s^2+(p+a)^2)*(s^2+(p-a)^2)) ≠ 0 := fun a => by positivity
  have hpp : Continuous (fun a => pp s a p) := by
    unfold pp D
    exact (by fun_prop : Continuous fun a : ℝ => s*((s^2+p^2)^2+4*a^2*p^2-a^4)).div
      (by fun_prop) h2
  have hcont := (density_continuous s p hs).mul hpp
  apply ((density_integrable s p hs).const_mul (2/s)).mono' hcont.aestronglyMeasurable
  filter_upwards with a
  show ‖density s a p*pp s a p‖ ≤ 2/s*density s a p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg s a p hs), mul_comm]
  exact mul_le_mul_of_nonneg_right (pp_abs_le s a p hs) (density_nonneg s a p hs)

/-- Skalaruhrfluss: das Integral von J^phi über alpha ist pi/sigma^2. -/
theorem clock_flux (s p : ℝ) (hs : 0 < s) :
    ∫ a, density s a p*pp s a p=Real.pi/s^2 := by
  rw [integral_of_hasDerivAt_of_tendsto (fun a => F_alpha_derivative s a p hs)
    (current_integrable s p hs) (F_tendsto_bot s p hs) (F_tendsto_top s p hs)]
  field_simp
  ring

/-- Mit Psi = (sigma/sqrt pi) Psi_0 ist der Gesamtfluss eins. -/
theorem normalized_flux (s p : ℝ) (hs : 0 < s) :
    ∫ a, (s/Real.sqrt Real.pi)^2*(density s a p*pp s a p)=1 := by
  rw [integral_const_mul, clock_flux s p hs, div_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp

end
end SpektralNorm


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
