import Lean
import Mathlib
/-
Beweis: Stromfunktion, kritische Stelle und globale implizite Stromkurve
Kapitel: 11
Baut auf: Bounce/UnifiedBounce; Bounce/Interferenz/InterferenzZustand
Aussage: Für sigma > 0 hat die Stromfunktion F = G(phi+alpha) - G(phi-alpha) + 2 sigma alpha/D die Ableitungen F_alpha = R_0^2 P_phi und F_phi = R_0^2 P_alpha, verschwindet bei alpha = 0, ist ungerade in alpha und gerade in phi, für alpha > 0 ist P_phi > 0 genau vor der einzigen kritischen Stelle alpha_crit^2 = 2 phi^2 + sqrt(sigma^4 + 2 sigma^2 phi^2 + 5 phi^4), F strebt für alpha gegen unendlich gegen L = pi/(2 sigma^2), zu jedem c in (0, L) gibt es genau ein alpha_c > 0 mit F = c, es liegt vor dem Maximum, eine differenzierbare Niveaukurve hat die Steigung -P_alpha/P_phi, die Lösung ist gerade in phi, und das Stromintegral über die Röhre (0, alpha_c) ist c.
-/



namespace Stromkurve
noncomputable section
open Filter Topology

def D (s a p : ℝ) := (s^2+(p+a)^2)*(s^2+(p-a)^2)
def density (s a p : ℝ) := 4*(s^2+p^2)/D s a p
def pa (s a p : ℝ) := -4*s*a*p/D s a p
def pp (s a p : ℝ) := s*((s^2+p^2)^2+4*a^2*p^2-a^4)/((s^2+p^2)*D s a p)
def G (s x : ℝ) := x/(2*s*(s^2+x^2))+Real.arctan (x/s)/(2*s^2)
def F (s a p : ℝ) := G s (p+a)-G s (p-a)+2*s*a/D s a p
def acrit2 (s p : ℝ) := 2*p^2+Real.sqrt (s^4+2*s^2*p^2+5*p^4)

theorem D_pos (s a p : ℝ) (hs : 0 < s) : 0 < D s a p := by
  unfold D; positivity

theorem density_pos (s a p : ℝ) (hs : 0 < s) : 0 < density s a p := by
  have := D_pos s a p hs
  unfold density; positivity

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

theorem G_odd (s x : ℝ) : G s (-x)= -G s x := by
  unfold G
  rw [neg_div, Real.arctan_neg]
  ring

theorem F_zero (s p : ℝ) : F s 0 p=0 := by
  unfold F; simp

theorem F_odd_alpha (s a p : ℝ) : F s (-a) p= -F s a p := by
  have hD : D s (-a) p=D s a p := by unfold D; ring
  unfold F
  rw [hD, show p+ -a=p-a by ring, show p- -a=p+a by ring]
  ring

theorem F_even_phi (s a p : ℝ) : F s a (-p)=F s a p := by
  have hD : D s a (-p)=D s a p := by unfold D; ring
  unfold F
  rw [hD, show -p+a= -(p-a) by ring, show -p-a= -(p+a) by ring, G_odd, G_odd]
  ring

/-- Ableitung der Stromfunktion längs einer differenzierbaren Kurve alpha(phi). -/
theorem F_curve_derivative (s y ad : ℝ) (al : ℝ → ℝ) (hs : 0 < s)
    (hal : HasDerivAt al ad y) :
    HasDerivAt (fun z => F s (al z) z)
      (density s (al y) y*(pp s (al y) y*ad+pa s (al y) y)) y := by
  have hu := (hasDerivAt_id y).add hal
  have hv := (hasDerivAt_id y).sub hal
  have hGu := (G_derivative s (y+al y) hs).comp y hu
  have hGv := (G_derivative s (y-al y) hs).comp y hv
  have hden := ((hasDerivAt_const y (s^2)).add (hu.pow 2)).mul
    ((hasDerivAt_const y (s^2)).add (hv.pow 2))
  have hd : D s (al y) y ≠ 0 := (D_pos s (al y) y hs).ne'
  have hq := (hal.const_mul (2*s)).div hden hd
  have h := (hGu.sub hGv).add hq
  convert h using 1
  have h1 : s^2+(y+al y)^2 ≠ 0 := ne_of_gt (by positivity)
  have h2 : s^2+(y-al y)^2 ≠ 0 := ne_of_gt (by positivity)
  have h3 : s^2+y^2 ≠ 0 := ne_of_gt (by positivity)
  simp only [Function.comp, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  unfold density pp pa D
  field_simp
  ring

/-- F_alpha = R_0^2 P_phi (phi fest). -/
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
  simp only [Function.comp, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  unfold density pp D
  field_simp
  ring

/-- F_phi = R_0^2 P_alpha (alpha fest). -/
theorem F_phi_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun y => F s a y) (density s a p*pa s a p) p := by
  have h := F_curve_derivative s p 0 (fun _ => a) hs (hasDerivAt_const p a)
  simpa using h

/-- Implizite Steigung: eine differenzierbare Niveaukurve F = c hat d alpha/d phi = -P_alpha/P_phi. -/
theorem implicit_slope (s y ad c : ℝ) (al : ℝ → ℝ) (hs : 0 < s)
    (hal : HasDerivAt al ad y) (hlevel : ∀ z, F s (al z) z=c)
    (hpp : pp s (al y) y ≠ 0) :
    ad= -pa s (al y) y/pp s (al y) y := by
  have h := F_curve_derivative s y ad al hs hal
  have hc : (fun z => F s (al z) z)=fun _ => c := funext hlevel
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const y c)
  have hd := (density_pos s (al y) y hs).ne'
  have hsum : pp s (al y) y*ad+pa s (al y) y=0 := by
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hd
    · exact h'
  field_simp
  linarith

/-- Vorzeichen von P_phi: positiv genau vor der kritischen Stelle. -/
theorem numerator_factor (s a p : ℝ) :
    (s^2+p^2)^2+4*a^2*p^2-a^4=
      -(a^2-acrit2 s p)*(a^2-2*p^2+Real.sqrt (s^4+2*s^2*p^2+5*p^4)) := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ s^4+2*s^2*p^2+5*p^4 by positivity)
  unfold acrit2
  linear_combination (-1:ℝ)*hr

theorem second_factor_pos (s a p : ℝ) (hs : 0 < s) :
    0 < a^2-2*p^2+Real.sqrt (s^4+2*s^2*p^2+5*p^4) := by
  have hlt : Real.sqrt ((2*p^2)^2) < Real.sqrt (s^4+2*s^2*p^2+5*p^4) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [pow_pos hs 4, sq_nonneg (s*p)]
  rw [Real.sqrt_sq (by positivity)] at hlt
  nlinarith [sq_nonneg a]

theorem pp_pos_iff (s a p : ℝ) (hs : 0 < s) : 0 < pp s a p ↔ a^2 < acrit2 s p := by
  have hD := D_pos s a p hs
  have hf := second_factor_pos s a p hs
  have hden : 0 < (s^2+p^2)*D s a p := by positivity
  unfold pp
  rw [numerator_factor, div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    by_contra hn
    have : 0 ≤ a^2-acrit2 s p := by linarith
    nlinarith [mul_nonneg this hf.le]
  · intro h
    have : 0 < -(a^2-acrit2 s p) := by linarith
    nlinarith [mul_pos this hf]

theorem pp_neg_iff (s a p : ℝ) (hs : 0 < s) : pp s a p < 0 ↔ acrit2 s p < a^2 := by
  have hD := D_pos s a p hs
  have hf := second_factor_pos s a p hs
  have hden : 0 < (s^2+p^2)*D s a p := by positivity
  unfold pp
  rw [numerator_factor, div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_contra hn
      push_neg at hn
      have : 0 ≤ -(a^2-acrit2 s p) := by linarith
      nlinarith [mul_nonneg (mul_nonneg hs.le this) hf.le]
    · linarith
  · intro h
    right
    refine ⟨?_, hden⟩
    have : 0 < a^2-acrit2 s p := by linarith
    nlinarith [mul_pos (mul_pos hs this) hf]

theorem acrit2_pos (s p : ℝ) (hs : 0 < s) : 0 < acrit2 s p := by
  unfold acrit2
  have : 0 < Real.sqrt (s^4+2*s^2*p^2+5*p^4) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Am Umkehrpunkt phi = 0 ist alpha_crit = sigma. -/
theorem acrit2_turn (s : ℝ) (hs : 0 < s) : acrit2 s 0=s^2 := by
  unfold acrit2
  have : s^4+2*s^2*0^2+5*0^4=(s^2)^2 := by ring
  rw [this, Real.sqrt_sq (by positivity)]
  ring

/-- Grenzwerte. -/
theorem rational_tendsto_top (s : ℝ) (hs : 0 < s) :
    Tendsto (fun y => y/(2*s*(s^2+y^2))) atTop (𝓝 0) := by
  have hk : Tendsto (fun z : ℝ => z/(2*s*(s^2*z^2+1))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => z/(2*s*(s^2*z^2+1))) :=
      continuous_id.div (by fun_prop) (fun z => by positivity)
    simpa using hc.tendsto 0
  have h := hk.comp tendsto_inv_atTop_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp

theorem rational_tendsto_bot (s : ℝ) (hs : 0 < s) :
    Tendsto (fun y => y/(2*s*(s^2+y^2))) atBot (𝓝 0) := by
  have hk : Tendsto (fun z : ℝ => z/(2*s*(s^2*z^2+1))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => z/(2*s*(s^2*z^2+1))) :=
      continuous_id.div (by fun_prop) (fun z => by positivity)
    simpa using hc.tendsto 0
  have h := hk.comp tendsto_inv_atBot_zero
  apply h.congr'
  filter_upwards [eventually_lt_atBot 0] with y hy
  simp only [Function.comp]
  have hy0 : y ≠ 0 := hy.ne
  field_simp

theorem G_tendsto_top (s : ℝ) (hs : 0 < s) :
    Tendsto (G s) atTop (𝓝 (Real.pi/(4*s^2))) := by
  have h1 := rational_tendsto_top s hs
  have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const hs)).div_const (2*s^2)
  have h := h1.add h2
  have he : (0:ℝ)+Real.pi/2/(2*s^2)=Real.pi/(4*s^2) := by
    field_simp; ring
  rw [he] at h
  exact h

theorem G_tendsto_bot (s : ℝ) (hs : 0 < s) :
    Tendsto (G s) atBot (𝓝 (-(Real.pi/(4*s^2)))) := by
  have h1 := rational_tendsto_bot s hs
  have h2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atBot_div_const hs)).div_const (2*s^2)
  have h := h1.add h2
  have he : (0:ℝ)+-(Real.pi/2)/(2*s^2)= -(Real.pi/(4*s^2)) := by
    field_simp; ring
  rw [he] at h
  exact h

theorem quotient_tendsto (s p : ℝ) (hs : 0 < s) :
    Tendsto (fun a => 2*s*a/D s a p) atTop (𝓝 0) := by
  have hk : Tendsto (fun z : ℝ => 2*s*z^3/((s^2*z^2+(p*z+1)^2)*(s^2*z^2+(p*z-1)^2)))
      (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => 2*s*z^3/((s^2*z^2+(p*z+1)^2)*(s^2*z^2+(p*z-1)^2))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto
  have h := hk.comp tendsto_inv_atTop_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp]
  have hy0 : y ≠ 0 := hy.ne'
  have hD := D_pos s y p hs
  unfold D at hD ⊢
  field_simp
  ring

/-- Für alpha gegen unendlich strebt F gegen L = pi/(2 sigma^2). -/
theorem F_tendsto_top (s p : ℝ) (hs : 0 < s) :
    Tendsto (fun a => F s a p) atTop (𝓝 (Real.pi/(2*s^2))) := by
  have hu : Tendsto (fun a : ℝ => p+a) atTop atTop := tendsto_atTop_add_const_left _ p tendsto_id
  have hv : Tendsto (fun a : ℝ => p-a) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ p tendsto_neg_atTop_atBot
  have h := (((G_tendsto_top s hs).comp hu).sub ((G_tendsto_bot s hs).comp hv)).add
    (quotient_tendsto s p hs)
  have he : Real.pi/(4*s^2)- -(Real.pi/(4*s^2))+0=Real.pi/(2*s^2) := by
    field_simp; ring
  rw [he] at h
  exact h

theorem F_tendsto_bot (s p : ℝ) (hs : 0 < s) :
    Tendsto (fun a => F s a p) atBot (𝓝 (-(Real.pi/(2*s^2)))) := by
  have h := (F_tendsto_top s p hs).neg.comp tendsto_neg_atBot_atTop
  apply h.congr
  intro a
  simp only [Function.comp]
  rw [F_odd_alpha]
  ring

theorem F_continuous (s p : ℝ) (hs : 0 < s) : Continuous (fun a => F s a p) :=
  continuous_iff_continuousAt.2 fun a => (F_alpha_derivative s a p hs).continuousAt

/-- Strikte Monotonie vor und hinter dem Maximum. -/
theorem F_strictMonoOn (s p : ℝ) (hs : 0 < s) :
    StrictMonoOn (fun a => F s a p) (Set.Icc 0 (Real.sqrt (acrit2 s p))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (F_continuous s p hs).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(F_alpha_derivative s x p hs).deriv]
  have hm := Real.sq_sqrt (acrit2_pos s p hs).le
  have hx2 : x^2 < acrit2 s p := by nlinarith [hx.1, hx.2]
  exact mul_pos (density_pos s x p hs) ((pp_pos_iff s x p hs).2 hx2)

theorem F_strictAntiOn (s p : ℝ) (hs : 0 < s) :
    StrictAntiOn (fun a => F s a p) (Set.Ici (Real.sqrt (acrit2 s p))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (F_continuous s p hs).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(F_alpha_derivative s x p hs).deriv]
  have hm := Real.sq_sqrt (acrit2_pos s p hs).le
  have hm0 := Real.sqrt_nonneg (acrit2 s p)
  have hx' : Real.sqrt (acrit2 s p) < x := hx
  have hx2 : acrit2 s p < x^2 := by nlinarith
  exact mul_neg_of_pos_of_neg (density_pos s x p hs) ((pp_neg_iff s x p hs).2 hx2)

/-- Hinter dem Maximum liegt F strikt über L. -/
theorem F_above_limit (s p x : ℝ) (hs : 0 < s) (hx : Real.sqrt (acrit2 s p) ≤ x) :
    Real.pi/(2*s^2) < F s x p := by
  have anti := F_strictAntiOn s p hs
  have hle : Real.pi/(2*s^2) ≤ F s (x+1) p := by
    apply le_of_tendsto (F_tendsto_top s p hs)
    filter_upwards [eventually_ge_atTop (x+1)] with b hb
    exact anti.antitoneOn (show x+1 ∈ Set.Ici _ from by simp only [Set.mem_Ici]; linarith)
      (show b ∈ Set.Ici _ from by simp only [Set.mem_Ici]; linarith) hb
  have hlt : F s (x+1) p < F s x p :=
    anti (show x ∈ Set.Ici _ from hx) (show x+1 ∈ Set.Ici _ from by simp only [Set.mem_Ici]; linarith)
      (by linarith)
  linarith

/-- Jede positive Lösung von F = c < L liegt vor dem Maximum, also P_phi > 0. -/
theorem solution_before_max (s p c a : ℝ) (hs : 0 < s) (hcL : c < Real.pi/(2*s^2))
    (hF : F s a p=c) :
    a < Real.sqrt (acrit2 s p) ∧ 0 < pp s a p := by
  have h1 : a < Real.sqrt (acrit2 s p) := by
    by_contra hn
    push_neg at hn
    have := F_above_limit s p a hs hn
    linarith
  refine ⟨h1, ?_⟩
  rcases le_or_gt 0 a with ha | ha
  · have hm := Real.sq_sqrt (acrit2_pos s p hs).le
    apply (pp_pos_iff s a p hs).2
    nlinarith
  · have hm := Real.sq_sqrt (acrit2_pos s p hs).le
    have hmono := F_strictMonoOn s p hs
    have hF0 : F s a p < 0 := by
      have := hmono (show (0:ℝ) ∈ Set.Icc 0 (Real.sqrt (acrit2 s p)) from
        ⟨le_refl 0, Real.sqrt_nonneg _⟩)
        (show -a ∈ Set.Icc 0 (Real.sqrt (acrit2 s p)) from ⟨by linarith, ?_⟩) (by linarith)
      · simp only [F_zero, F_odd_alpha] at this
        linarith
      · by_contra hn
        push_neg at hn
        have := F_above_limit s p (-a) hs hn.le
        rw [F_odd_alpha] at this
        have hpi : 0 < Real.pi/(2*s^2) := by positivity
        linarith
    by_contra
    have : 0 < c := by
      by_contra
      linarith
    linarith

/-- Zu jedem c in (0, L) gibt es genau ein alpha_c > 0 mit F(alpha_c, phi) = c. -/
theorem stream_curve_exists_unique (s p c : ℝ) (hs : 0 < s) (hc0 : 0 < c)
    (hcL : c < Real.pi/(2*s^2)) :
    ∃! a, 0 < a ∧ F s a p=c := by
  set m := Real.sqrt (acrit2 s p) with hm_def
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hFm : Real.pi/(2*s^2) < F s m p := F_above_limit s p m hs le_rfl
  have hivt := intermediate_value_Icc hm0 (F_continuous s p hs).continuousOn
  obtain ⟨a, ⟨ha0, ham⟩, hFa⟩ := hivt (show c ∈ Set.Icc (F s 0 p) (F s m p) from
    ⟨by rw [F_zero]; linarith, by linarith⟩)
  have hFa' : F s a p=c := hFa
  have hapos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h | h
    · rw [← h, F_zero] at hFa'; linarith
    · exact h
  refine ⟨a, ⟨hapos, hFa'⟩, ?_⟩
  rintro b ⟨hb0, hFb⟩
  have hbm := (solution_before_max s p c b hs hcL hFb).1
  exact (F_strictMonoOn s p hs).injOn ⟨hb0.le, hbm.le⟩ ⟨ha0, ham⟩ (by rw [hFb, hFa'])

/-- Die Lösung ist gerade in phi. -/
theorem stream_curve_even (s p c a b : ℝ) (hs : 0 < s) (hc0 : 0 < c)
    (hcL : c < Real.pi/(2*s^2)) (ha : 0 < a) (hb : 0 < b)
    (hFa : F s a p=c) (hFb : F s b (-p)=c) : a=b := by
  rw [F_even_phi] at hFb
  exact (stream_curve_exists_unique s p c hs hc0 hcL).unique ⟨ha, hFa⟩ ⟨hb, hFb⟩

/-- Steigung der Kurve: positiv für phi > 0, null bei phi = 0. -/
theorem curve_slope_sign (s a p : ℝ) (hs : 0 < s) (ha : 0 < a) (hp : 0 < p)
    (hpp : 0 < pp s a p) : 0 < -pa s a p/pp s a p := by
  have hD := D_pos s a p hs
  have hpa : pa s a p < 0 := by
    unfold pa
    apply div_neg_of_neg_of_pos _ hD
    have := mul_pos (mul_pos hs ha) hp
    linarith
  exact div_pos (by linarith) hpp

theorem curve_slope_turn (s a : ℝ) : pa s a 0=0 := by
  simp [pa]

theorem J_continuous (s p : ℝ) (hs : 0 < s) :
    Continuous (fun a => density s a p*pp s a p) := by
  have h1 : ∀ a, (s^2+(p+a)^2)*(s^2+(p-a)^2) ≠ 0 := fun a => by positivity
  have h2 : ∀ a, (s^2+p^2)*((s^2+(p+a)^2)*(s^2+(p-a)^2)) ≠ 0 := fun a => by positivity
  unfold density pp D
  exact ((continuous_const.div (by fun_prop) h1)).mul
    (((by fun_prop : Continuous fun a : ℝ => s*((s^2+p^2)^2+4*a^2*p^2-a^4))).div
      (by fun_prop) h2)

/-- Stromröhre: das Integral von J^phi über (0, alpha_c) ist c, und J^phi/c ist dort
    eine positive, auf eins normierte Dichte. -/
theorem tube_integral (s p c ac : ℝ) (hs : 0 < s) (hF : F s ac p=c) :
    ∫ a in (0:ℝ)..ac, density s a p*pp s a p=c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => F_alpha_derivative s x p hs)
    ((J_continuous s p hs).intervalIntegrable _ _), hF, F_zero, sub_zero]

theorem tube_measure (s p c ac : ℝ) (hs : 0 < s) (hc0 : 0 < c)
    (hcL : c < Real.pi/(2*s^2)) (hF : F s ac p=c) :
    (∫ a in (0:ℝ)..ac, density s a p*pp s a p/c)=1 ∧
      ∀ a, 0 < a → a < ac → 0 < density s a p*pp s a p/c := by
  constructor
  · rw [intervalIntegral.integral_div, tube_integral s p c ac hs hF]
    exact div_self hc0.ne'
  · intro a ha hac
    have hm := (solution_before_max s p c ac hs hcL hF).1
    have hsq := Real.sq_sqrt (acrit2_pos s p hs).le
    have ha2 : a^2 < acrit2 s p := by nlinarith
    exact div_pos (mul_pos (density_pos s a p hs) ((pp_pos_iff s a p hs).2 ha2)) hc0

/-- Die Normierung des Gesamtzustands kürzt sich aus dem bedingten Quotienten. -/
theorem normalization_cancels (lam J c : ℝ) (hl : lam ≠ 0) :
    (lam^2*J)/(lam^2*c)=J/c := by
  have : lam^2 ≠ 0 := pow_ne_zero 2 hl
  rw [mul_div_mul_left _ _ this]

end
end Stromkurve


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
