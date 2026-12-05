import Lean
import Mathlib
/-
Beweis: Differentiationslemma des Duhamel-Kerns auf dem Charakteristikdreieck
Kapitel: 12
Baut auf: keine
Aussage: Für stetiges g mit stetigen Ableitungen g_y, g_yy (und g_alpha für die dritte alpha-Ableitung) gilt für das orientierte Dreiecksintegral G(alpha,phi) = Integral von alpha_0 bis alpha über s des Integrals von phi-(alpha-s) bis phi+(alpha-s) über y von g(s,y) mit den Kantenintegralen E(h,+-) = Integral von alpha_0 bis alpha über [h(s,phi+(alpha-s)) +- h(s,phi-(alpha-s))]: d_alpha G = E(g,+), d_phi G = E(g,-), d_alpha^2 G = 2g + E(g_y,-), d_phi d_alpha G = d_alpha d_phi G = E(g_y,+), d_phi^2 G = E(g_y,-), DG = d_alpha^2 G - d_phi^2 G = 2g, d_alpha^3 G = 2g_alpha + E(g_yy,+), d_phi d_alpha^2 G = 2g_y + E(g_yy,-), d_alpha d_phi^2 G = E(g_yy,+), d_phi^3 G = E(g_yy,-); dazu G = d_alpha G = 0 auf der Cauchy-Linie und die Probe g = 1 mit G = (alpha-alpha_0)^2, E(1,-) = 0, E(1,+) = 2(alpha-alpha_0).
-/



open MeasureTheory Filter Topology Set Asymptotics

namespace DuhamelKern

/-! Leibniz-Regel für Parameterintegrale -/

/-- Ableitung unter dem Integral bei festen Grenzen: stetiger Integrand mit stetiger
Parameterableitung; die Majorante ist das Maximum auf einem Kompaktum. -/
theorem param_deriv (f f' : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ s x, HasDerivAt (fun x => f s x) (f' s x) x) (a b x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, f s x) (∫ s in a..b, f' s x₀) x₀ := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
    hf'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := fun x s => f s x) (F' := fun x s => f' s x)
    (x₀ := x₀) (bound := fun _ => C) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hf.uncurry_right x).aestronglyMeasurable)
    ((hf.uncurry_right x₀).intervalIntegrable a b)
    ((hf'.uncurry_right x₀).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have := hC (t, x) ⟨uIoc_subset_uIcc ht, Metric.ball_subset_closedBall hx⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hd t x)
  exact key.2

/-- Leibniz-Regel mit beweglicher oberer Grenze: Randterm f(x0,x0) plus Integral der
Parameterableitung. Der Rest ist durch den Mittelwertsatz von zweiter Ordnung klein. -/
theorem upper_deriv (f f' : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ s x, HasDerivAt (fun x => f s x) (f' s x) x) (a x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, f s x) (f x₀ x₀ + ∫ s in a..x₀, f' s x₀) x₀ := by
  set C : ℝ → ℝ := fun x => ∫ s in x₀..x, (f s x - f s x₀) with hCdef
  have hsplit : (fun x => ∫ s in a..x, f s x) =
      fun x => (∫ s in a..x₀, f s x) + ((∫ s in x₀..x, f s x₀) + C x) := by
    funext x
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hf.uncurry_right x).intervalIntegrable (μ := volume) a x₀)
      ((hf.uncurry_right x).intervalIntegrable (μ := volume) x₀ x)
    have h2 : C x = (∫ s in x₀..x, f s x) - ∫ s in x₀..x, f s x₀ :=
      intervalIntegral.integral_sub ((hf.uncurry_right x).intervalIntegrable x₀ x)
        ((hf.uncurry_right x₀).intervalIntegrable x₀ x)
    rw [h2, ← h1]
    ring
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod
    (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1))).exists_bound_of_continuousOn hf'.continuousOn
  have hC0 : HasDerivAt C 0 x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hCx : C x₀ = 0 := by simp [hCdef]
    simp only [hCx, sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ (isLittleO_pow_id (by norm_num))
    refine IsBigO.of_bound M ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hhabs : |h| < 1 := by simpa using hh
    have hpt : ∀ s ∈ uIoc x₀ (x₀ + h), ‖f s (x₀ + h) - f s x₀‖ ≤ M * |h| := by
      intro s hs
      have hs' : s ∈ Icc (x₀ - 1) (x₀ + 1) := by
        have := uIoc_subset_uIcc hs
        rw [mem_uIcc] at this
        rw [abs_lt] at hhabs
        constructor <;> rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hmvt := (convex_Icc (x₀ - 1) (x₀ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x => f s x) (f' := fun x => f' s x) (C := M)
        (fun x _ => (hd s x).hasDerivWithinAt)
        (fun x hx => hM (s, x) ⟨hs', hx⟩)
        (x := x₀) (y := x₀ + h) ⟨by linarith, by linarith⟩
        (by rw [abs_lt] at hhabs; exact ⟨by linarith, by linarith⟩)
      simpa using hmvt
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simp only [hCdef]
    calc ‖∫ s in x₀..x₀ + h, (f s (x₀ + h) - f s x₀)‖ ≤ M * |h| * |x₀ + h - x₀| := hint
      _ = M * ‖h ^ 2‖ := by
        rw [norm_pow, Real.norm_eq_abs]
        ring_nf
  rw [hsplit]
  have hA := param_deriv f f' hf hf' hd a x₀ x₀
  have hB := ((hf.uncurry_right x₀).integral_hasStrictDerivAt x₀ x₀).hasDerivAt
  convert hA.add (hB.add hC0) using 1
  ring

/-! Kantenintegrale und Dreiecksintegral -/

/-- Kantenintegral E(h,+) längs der beiden Charakteristiken c = phi+(alpha-s), b = phi-(alpha-s). -/
noncomputable def Eplus (h : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, (h s (φ + (α - s)) + h s (φ - (α - s)))

/-- Kantenintegral E(h,-). -/
noncomputable def Eminus (h : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, (h s (φ + (α - s)) - h s (φ - (α - s)))

/-- Orientiertes Integral über das in Richtung a zurückgenommene Charakteristikdreieck;
für alpha unter a sind beide Orientierungen umgekehrt, der Wert ist also das gewöhnliche
Flächenintegral über das fortgeschrittene Dreieck. -/
noncomputable def G (g : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, ∫ y in (φ - (α - s))..(φ + (α - s)), g s y

theorem cont_comp {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun p => h (u p) (v p) :=
  hh.comp (hu.prodMk hv)

theorem hasDerivAt_plus {h hy : ℝ → ℝ → ℝ} (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (s c x : ℝ) :
    HasDerivAt (fun x => h s (c + x)) (hy s (c + x)) x := by
  have := (hd s (c + x)).comp x ((hasDerivAt_id x).const_add c)
  simpa using this

theorem hasDerivAt_minus {h hy : ℝ → ℝ → ℝ} (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (s c x : ℝ) :
    HasDerivAt (fun x => h s (c - x)) (-hy s (c - x)) x := by
  have := (hd s (c - x)).comp x ((hasDerivAt_id x).const_sub c)
  simpa using this

theorem hasDerivAt_addc {h hy : ℝ → ℝ → ℝ} (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (s c x : ℝ) :
    HasDerivAt (fun x => h s (x + c)) (hy s (x + c)) x := by
  have := (hd s (x + c)).comp x ((hasDerivAt_id x).add_const c)
  simpa using this

theorem hasDerivAt_subc {h hy : ℝ → ℝ → ℝ} (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (s c x : ℝ) :
    HasDerivAt (fun x => h s (x - c)) (hy s (x - c)) x := by
  have := (hd s (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  simpa using this

variable {h hy : ℝ → ℝ → ℝ}

/-- alpha-Ableitung von E(h,+): Randterm 2h am Dreiecksgipfel plus E(h_y,-). -/
theorem Eplus_dalpha (hc : Continuous (Function.uncurry h))
    (hcy : Continuous (Function.uncurry hy)) (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (a α φ : ℝ) :
    HasDerivAt (fun x => Eplus h a x φ) (2 * h α φ + Eminus hy a α φ) α := by
  have key := upper_deriv (fun s x => h s (φ + (x - s)) + h s (φ - (x - s)))
    (fun s x => hy s (φ + (x - s)) - hy s (φ - (x - s)))
    (by
      show Continuous fun p : ℝ × ℝ => h p.1 (φ + (p.2 - p.1)) + h p.1 (φ - (p.2 - p.1))
      exact (cont_comp hc (by fun_prop) (by fun_prop)).add (cont_comp hc (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => hy p.1 (φ + (p.2 - p.1)) - hy p.1 (φ - (p.2 - p.1))
      exact (cont_comp hcy (by fun_prop) (by fun_prop)).sub (cont_comp hcy (by fun_prop) (by fun_prop)))
    (fun s x => by
      have h1 := hasDerivAt_plus hd s (φ - s) x
      have h2 := hasDerivAt_minus hd s (φ + s) x
      convert h1.add h2 using 1
      · funext x; simp only [Pi.add_apply]; ring_nf
      · ring_nf)
    a α
  convert key using 1
  simp only [sub_self, add_zero, sub_zero, Eminus]
  ring

/-- alpha-Ableitung von E(h,-): der Randterm verschwindet, es bleibt E(h_y,+). -/
theorem Eminus_dalpha (hc : Continuous (Function.uncurry h))
    (hcy : Continuous (Function.uncurry hy)) (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (a α φ : ℝ) :
    HasDerivAt (fun x => Eminus h a x φ) (Eplus hy a α φ) α := by
  have key := upper_deriv (fun s x => h s (φ + (x - s)) - h s (φ - (x - s)))
    (fun s x => hy s (φ + (x - s)) + hy s (φ - (x - s)))
    (by
      show Continuous fun p : ℝ × ℝ => h p.1 (φ + (p.2 - p.1)) - h p.1 (φ - (p.2 - p.1))
      exact (cont_comp hc (by fun_prop) (by fun_prop)).sub (cont_comp hc (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => hy p.1 (φ + (p.2 - p.1)) + hy p.1 (φ - (p.2 - p.1))
      exact (cont_comp hcy (by fun_prop) (by fun_prop)).add (cont_comp hcy (by fun_prop) (by fun_prop)))
    (fun s x => by
      have h1 := hasDerivAt_plus hd s (φ - s) x
      have h2 := hasDerivAt_minus hd s (φ + s) x
      convert h1.sub h2 using 1
      · funext x; simp only [Pi.sub_apply]; ring_nf
      · ring_nf)
    a α
  convert key using 1
  simp only [sub_self, add_zero, sub_zero, Eplus]
  ring

/-- phi-Ableitung von E(h,+): beide Grenzen bewegen sich mit +1, es entsteht E(h_y,+). -/
theorem Eplus_dphi (hc : Continuous (Function.uncurry h))
    (hcy : Continuous (Function.uncurry hy)) (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (a α φ : ℝ) :
    HasDerivAt (fun y => Eplus h a α y) (Eplus hy a α φ) φ := by
  have key := param_deriv (fun s x => h s (x + (α - s)) + h s (x - (α - s)))
    (fun s x => hy s (x + (α - s)) + hy s (x - (α - s)))
    (by
      show Continuous fun p : ℝ × ℝ => h p.1 (p.2 + (α - p.1)) + h p.1 (p.2 - (α - p.1))
      exact (cont_comp hc (by fun_prop) (by fun_prop)).add (cont_comp hc (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => hy p.1 (p.2 + (α - p.1)) + hy p.1 (p.2 - (α - p.1))
      exact (cont_comp hcy (by fun_prop) (by fun_prop)).add (cont_comp hcy (by fun_prop) (by fun_prop)))
    (fun s x => (hasDerivAt_addc hd s (α - s) x).add (hasDerivAt_subc hd s (α - s) x))
    a α φ
  exact key

/-- phi-Ableitung von E(h,-): E(h_y,-), kein Punkteterm. -/
theorem Eminus_dphi (hc : Continuous (Function.uncurry h))
    (hcy : Continuous (Function.uncurry hy)) (hd : ∀ s y, HasDerivAt (h s) (hy s y) y)
    (a α φ : ℝ) :
    HasDerivAt (fun y => Eminus h a α y) (Eminus hy a α φ) φ := by
  have key := param_deriv (fun s x => h s (x + (α - s)) - h s (x - (α - s)))
    (fun s x => hy s (x + (α - s)) - hy s (x - (α - s)))
    (by
      show Continuous fun p : ℝ × ℝ => h p.1 (p.2 + (α - p.1)) - h p.1 (p.2 - (α - p.1))
      exact (cont_comp hc (by fun_prop) (by fun_prop)).sub (cont_comp hc (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => hy p.1 (p.2 + (α - p.1)) - hy p.1 (p.2 - (α - p.1))
      exact (cont_comp hcy (by fun_prop) (by fun_prop)).sub (cont_comp hcy (by fun_prop) (by fun_prop)))
    (fun s x => (hasDerivAt_addc hd s (α - s) x).sub (hasDerivAt_subc hd s (α - s) x))
    a α φ
  exact key

/-- Stammfunktion in der zweiten Variablen. -/
noncomputable def prim (g : ℝ → ℝ → ℝ) (s u : ℝ) : ℝ := ∫ y in (0 : ℝ)..u, g s y

theorem prim_cont {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry (prim g)) := by
  show Continuous fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, g p.1 y
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun y => g p.1 y)
    (hg.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

theorem prim_deriv {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (s u : ℝ) :
    HasDerivAt (prim g s) (g s u) u :=
  ((hg.uncurry_left s).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem inner_eq {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (s b c : ℝ) :
    ∫ y in b..c, g s y = prim g s c - prim g s b := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left]
  · exact (hg.uncurry_left s).intervalIntegrable _ _
  · exact (hg.uncurry_left s).intervalIntegrable _ _

variable {g gy : ℝ → ℝ → ℝ}

/-- Erste alpha-Ableitung: d_alpha G = E(g,+); der Gipfelterm ist das leere Integral. -/
theorem G_dalpha (hg : Continuous (Function.uncurry g)) (a α φ : ℝ) :
    HasDerivAt (fun x => G g a x φ) (Eplus g a α φ) α := by
  have hfun : (fun x => G g a x φ) =
      fun x => ∫ s in a..x, (prim g s (φ + (x - s)) - prim g s (φ - (x - s))) := by
    funext x
    unfold G
    congr 1
    funext s
    exact inner_eq hg s _ _
  rw [hfun]
  have hP := prim_cont hg
  have key := upper_deriv (fun s x => prim g s (φ + (x - s)) - prim g s (φ - (x - s)))
    (fun s x => g s (φ + (x - s)) + g s (φ - (x - s)))
    (by
      show Continuous fun p : ℝ × ℝ => prim g p.1 (φ + (p.2 - p.1)) - prim g p.1 (φ - (p.2 - p.1))
      exact (cont_comp hP (by fun_prop) (by fun_prop)).sub (cont_comp hP (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => g p.1 (φ + (p.2 - p.1)) + g p.1 (φ - (p.2 - p.1))
      exact (cont_comp hg (by fun_prop) (by fun_prop)).add (cont_comp hg (by fun_prop) (by fun_prop)))
    (fun s x => by
      have h1 := hasDerivAt_plus (prim_deriv hg) s (φ - s) x
      have h2 := hasDerivAt_minus (prim_deriv hg) s (φ + s) x
      convert h1.sub h2 using 1
      · funext x; simp only [Pi.sub_apply]; ring_nf
      · ring_nf)
    a α
  convert key using 1
  simp only [sub_self, add_zero, sub_zero, Eplus]
  ring

/-- Erste phi-Ableitung: d_phi G = E(g,-), entschieden durch die Grenzbewegung +1 beider Grenzen. -/
theorem G_dphi (hg : Continuous (Function.uncurry g)) (a α φ : ℝ) :
    HasDerivAt (fun y => G g a α y) (Eminus g a α φ) φ := by
  have hfun : (fun y => G g a α y) =
      fun y => ∫ s in a..α, (prim g s (y + (α - s)) - prim g s (y - (α - s))) := by
    funext y
    unfold G
    congr 1
    funext s
    rw [inner_eq hg s]
  rw [hfun]
  have hP := prim_cont hg
  exact param_deriv (fun s x => prim g s (x + (α - s)) - prim g s (x - (α - s)))
    (fun s x => g s (x + (α - s)) - g s (x - (α - s)))
    (by
      show Continuous fun p : ℝ × ℝ => prim g p.1 (p.2 + (α - p.1)) - prim g p.1 (p.2 - (α - p.1))
      exact (cont_comp hP (by fun_prop) (by fun_prop)).sub (cont_comp hP (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => g p.1 (p.2 + (α - p.1)) - g p.1 (p.2 - (α - p.1))
      exact (cont_comp hg (by fun_prop) (by fun_prop)).sub (cont_comp hg (by fun_prop) (by fun_prop)))
    (fun s x => (hasDerivAt_addc (prim_deriv hg) s (α - s) x).sub
      (hasDerivAt_subc (prim_deriv hg) s (α - s) x))
    a α φ

/-! Probe g = 1 -/

/-- Die Dreiecksfläche ist (alpha - a)^2, unabhängig von phi. -/
theorem G_one (a α φ : ℝ) : G (fun _ _ => 1) a α φ = (α - a) ^ 2 := by
  unfold G
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h : ∀ s : ℝ, φ + (α - s) - (φ - (α - s)) = 2 * (α - s) := fun s => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x), integral_id]
  ring

theorem Eminus_one (a α φ : ℝ) : Eminus (fun _ _ => 1) a α φ = 0 := by
  simp [Eminus]

theorem Eplus_one (a α φ : ℝ) : Eplus (fun _ _ => 1) a α φ = 2 * (α - a) := by
  simp [Eplus]
  ring

/-! Höhere Ableitungen und Wellengleichung -/

/-- Partielle Ableitung in der ersten Variablen. -/
noncomputable def dA (F : ℝ → ℝ → ℝ) (α φ : ℝ) : ℝ := deriv (fun x => F x φ) α

/-- Partielle Ableitung in der zweiten Variablen. -/
noncomputable def dP (F : ℝ → ℝ → ℝ) (α φ : ℝ) : ℝ := deriv (fun y => F α y) φ

variable {gyy ga : ℝ → ℝ → ℝ}

theorem dA_G (hg : Continuous (Function.uncurry g)) (a : ℝ) :
    dA (G g a) = Eplus g a := by
  funext α φ; exact (G_dalpha hg a α φ).deriv

theorem dP_G (hg : Continuous (Function.uncurry g)) (a : ℝ) :
    dP (G g a) = Eminus g a := by
  funext α φ; exact (G_dphi hg a α φ).deriv

theorem dAA_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (a α φ : ℝ) :
    dA (dA (G g a)) α φ = 2 * g α φ + Eminus gy a α φ := by
  rw [dA_G hg]; exact (Eplus_dalpha hg hgy hd a α φ).deriv

theorem dPA_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (a α φ : ℝ) :
    dP (dA (G g a)) α φ = Eplus gy a α φ := by
  rw [dA_G hg]; exact (Eplus_dphi hg hgy hd a α φ).deriv

theorem dAP_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (a α φ : ℝ) :
    dA (dP (G g a)) α φ = Eplus gy a α φ := by
  rw [dP_G hg]; exact (Eminus_dalpha hg hgy hd a α φ).deriv

theorem dPP_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (a α φ : ℝ) :
    dP (dP (G g a)) α φ = Eminus gy a α φ := by
  rw [dP_G hg]; exact (Eminus_dphi hg hgy hd a α φ).deriv

/-- Wellengleichung des Duhamel-Kerns: DG = 2g. -/
theorem wave_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (a α φ : ℝ) :
    dA (dA (G g a)) α φ - dP (dP (G g a)) α φ = 2 * g α φ := by
  rw [dAA_G hg hgy hd, dPP_G hg hgy hd]; ring

theorem dAAA_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hgyy : Continuous (Function.uncurry gyy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (hdy : ∀ s y, HasDerivAt (gy s) (gyy s y) y)
    (hda : ∀ x y, HasDerivAt (fun x => g x y) (ga x y) x) (a α φ : ℝ) :
    dA (dA (dA (G g a))) α φ = 2 * ga α φ + Eplus gyy a α φ := by
  have e : dA (dA (G g a)) = fun x y => 2 * g x y + Eminus gy a x y := by
    funext x y; exact dAA_G hg hgy hd a x y
  rw [e]
  exact (((hda α φ).const_mul 2).add (Eminus_dalpha hgy hgyy hdy a α φ)).deriv

theorem dPAA_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hgyy : Continuous (Function.uncurry gyy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (hdy : ∀ s y, HasDerivAt (gy s) (gyy s y) y)
    (a α φ : ℝ) :
    dP (dA (dA (G g a))) α φ = 2 * gy α φ + Eminus gyy a α φ := by
  have e : dA (dA (G g a)) = fun x y => 2 * g x y + Eminus gy a x y := by
    funext x y; exact dAA_G hg hgy hd a x y
  rw [e]
  exact (((hd α φ).const_mul 2).add (Eminus_dphi hgy hgyy hdy a α φ)).deriv

theorem dAPP_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hgyy : Continuous (Function.uncurry gyy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (hdy : ∀ s y, HasDerivAt (gy s) (gyy s y) y)
    (a α φ : ℝ) :
    dA (dP (dP (G g a))) α φ = Eplus gyy a α φ := by
  have e : dP (dP (G g a)) = Eminus gy a := by
    funext x y; exact dPP_G hg hgy hd a x y
  rw [e]
  exact (Eminus_dalpha hgy hgyy hdy a α φ).deriv

theorem dPPP_G (hg : Continuous (Function.uncurry g)) (hgy : Continuous (Function.uncurry gy))
    (hgyy : Continuous (Function.uncurry gyy))
    (hd : ∀ s y, HasDerivAt (g s) (gy s y) y) (hdy : ∀ s y, HasDerivAt (gy s) (gyy s y) y)
    (a α φ : ℝ) :
    dP (dP (dP (G g a))) α φ = Eminus gyy a α φ := by
  have e : dP (dP (G g a)) = Eminus gy a := by
    funext x y; exact dPP_G hg hgy hd a x y
  rw [e]
  exact (Eminus_dphi hgy hgyy hdy a α φ).deriv

/-! Cauchy-Daten auf der Linie alpha = a -/

theorem G_start (g : ℝ → ℝ → ℝ) (a φ : ℝ) : G g a a φ = 0 := by
  simp [G]

theorem dA_G_start (hg : Continuous (Function.uncurry g)) (a φ : ℝ) :
    dA (G g a) a φ = 0 := by
  rw [dA_G hg]; simp [Eplus]

end DuhamelKern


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
