import Lean
import Mathlib
/-
Beweis: Analytische Verschiebung des minimalen Skalenfaktors durch das schwache massive Potential
Kapitel: 13
Baut auf: Bounce/Interferenz/InterferenzZustand; Bounce/Fortsetzung/DuhamelKern; Bounce/Fortsetzung/PotentialSchranken
Aussage: Für sigma > 0, hbar > 0, m ungleich 0, beta ungleich 0 und 0 < x < sigma hat der Ausgangszustand Psi_0 = f(phi+alpha) + f(phi-alpha) mit f(s) = 1/(sigma - i s) bei phi = 0 den reellen Wert A(x) = 2 sigma/(sigma^2+x^2) > 0 und die phi-Ableitung i B(x) mit B(x) = 2(sigma^2-x^2)/(sigma^2+x^2)^2 > 0 (B < 0 für x > sigma), Re Psi_0 > 0 und Im Psi_0(s,y) = 2y(sigma^2+y^2-s^2)/([sigma^2+(y+s)^2][sigma^2+(y-s)^2]); die erste Korrektur Psi_1 = -(1/hbar^2) G(P Psi_0) mit dem Dreiecksintegral G und P = e^(6s) m^2 y^2/(2 beta^2) ist bei phi = 0 reell, gleich r_1(x) = -(2/hbar^2) Integral_0^x Integral_0^(x-s) P Re Psi_0 < 0, ihre phi-Ableitung ist rein imaginär mit b_1(x) = -(2/hbar^2) Integral_0^x P(s,x-s) Im Psi_0(s,x-s) ds < 0; die erste Stromkorrektur ist J_1 = hbar(r_1 B + A b_1) < 0, J_0 = hbar A B > 0, F_1(x) = Integral_0^x J_1 < 0, und nach dem Satz über implizite Funktionen existiert für F_lam = F_0 + lam F_1 (allgemeiner für jede strikt differenzierbare Flussmarke mit diesen Ableitungen) eine Bahnminimumsfunktion alpha_min(lam) mit alpha_min(0) = x, F_lam(alpha_min(lam)) = c und Ableitung -F_1/J_0 > 0, sodass auch a_min = e^(alpha_min) mit positiver Ableitung a_min(0) (-F_1/J_0) wächst.
-/



open MeasureTheory Filter Topology Set Complex

namespace SkalenfaktorVerschiebung

noncomputable section

/-! Ausgangszustand und seine Werte bei phi = 0 -/

def f (s x : ℝ) : ℂ := 1 / ((s : ℂ) - I * x)
def psi0 (s a p : ℝ) : ℂ := f s (p + a) + f s (p - a)

/-- Real- und Imaginärteil von f und ihre Ableitungen. -/
def g (s x : ℝ) : ℝ := s / (s ^ 2 + x ^ 2)
def k (s x : ℝ) : ℝ := x / (s ^ 2 + x ^ 2)
def dg (s x : ℝ) : ℝ := -2 * s * x / (s ^ 2 + x ^ 2) ^ 2
def dk (s x : ℝ) : ℝ := (s ^ 2 - x ^ 2) / (s ^ 2 + x ^ 2) ^ 2

/-- Re Psi_0 und Im Psi_0. -/
def X (s a p : ℝ) : ℝ := g s (p + a) + g s (p - a)
def Y (s a p : ℝ) : ℝ := k s (p + a) + k s (p - a)

def A (s x : ℝ) : ℝ := 2 * s / (s ^ 2 + x ^ 2)
def B (s x : ℝ) : ℝ := 2 * (s ^ 2 - x ^ 2) / (s ^ 2 + x ^ 2) ^ 2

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

theorem psi0_real_form (s a p : ℝ) (hs : 0 < s) :
    psi0 s a p = (X s a p : ℂ) + (Y s a p : ℂ) * I := by
  unfold psi0 X Y
  rw [f_real_form s _ hs, f_real_form s _ hs]
  push_cast
  ring

/-- Psi_0(x,0) = A(x) ist reell und positiv. -/
theorem psi0_value (s x : ℝ) (hs : 0 < s) :
    psi0 s x 0 = (A s x : ℂ) ∧ 0 < A s x := by
  constructor
  · rw [psi0_real_form s x 0 hs]
    have hX : X s x 0 = A s x := by
      unfold X g A
      have h1 : (0 + x) ^ 2 = x ^ 2 := by ring
      have h2 : (0 - x) ^ 2 = x ^ 2 := by ring
      rw [h1, h2]
      ring
    have hY : Y s x 0 = 0 := by
      unfold Y k
      have h1 : (0 + x) ^ 2 = x ^ 2 := by ring
      have h2 : (0 - x) ^ 2 = x ^ 2 := by ring
      rw [h1, h2]
      ring
    rw [hX, hY]
    simp
  · unfold A
    positivity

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

/-- d_phi Psi_0(x,0) = i B(x). -/
theorem psi0_phi_derivative (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (fun p => psi0 s x p) (I * (B s x : ℂ)) 0 := by
  have hu := (hasDerivAt_id (0 : ℝ)).add_const x
  have hv := (hasDerivAt_id (0 : ℝ)).sub_const x
  have hX := ((hasDerivAt_g s (0 + x) hs).comp (0 : ℝ) hu).add
    ((hasDerivAt_g s (0 - x) hs).comp (0 : ℝ) hv)
  have hY := ((hasDerivAt_k s (0 + x) hs).comp (0 : ℝ) hu).add
    ((hasDerivAt_k s (0 - x) hs).comp (0 : ℝ) hv)
  have h := (hX.ofReal_comp).add ((hY.ofReal_comp).mul_const I)
  have hfun : (fun p => psi0 s x p) = fun p => ((X s x p : ℝ) : ℂ) + ((Y s x p : ℝ) : ℂ) * I := by
    funext p
    exact psi0_real_form s x p hs
  rw [hfun]
  convert h using 1
  have h1 : dg s (0 + x) + dg s (0 - x) = 0 := by
    unfold dg
    have e1 : (0 + x) ^ 2 = x ^ 2 := by ring
    have e2 : (0 - x) ^ 2 = x ^ 2 := by ring
    rw [e1, e2]
    ring
  have h2 : dk s (0 + x) + dk s (0 - x) = B s x := by
    unfold dk B
    have e1 : (0 + x) ^ 2 = x ^ 2 := by ring
    have e2 : (0 - x) ^ 2 = x ^ 2 := by ring
    rw [e1, e2]
    ring
  simp only [id, Function.comp_def, mul_one]
  rw [show ((dg s (0 + x) : ℂ) + (dg s (0 - x) : ℂ)) = ((dg s (0 + x) + dg s (0 - x) : ℝ) : ℂ) by
    push_cast; ring]
  rw [show ((dk s (0 + x) : ℂ) + (dk s (0 - x) : ℂ)) = ((dk s (0 + x) + dk s (0 - x) : ℝ) : ℂ) by
    push_cast; ring]
  rw [h1, h2]
  push_cast
  ring

theorem B_pos (s x : ℝ) (hs : 0 < s) (hx0 : 0 ≤ x) (hx : x < s) : 0 < B s x := by
  unfold B
  have : 0 < s ^ 2 - x ^ 2 := by nlinarith
  positivity

theorem B_neg (s x : ℝ) (hs : 0 < s) (hx : s < x) : B s x < 0 := by
  unfold B
  have h1 : s ^ 2 - x ^ 2 < 0 := by nlinarith
  have h2 : 0 < (s ^ 2 + x ^ 2) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) h2

theorem X_pos (s a p : ℝ) (hs : 0 < s) : 0 < X s a p := by
  unfold X g
  positivity

/-- Im Psi_0(s,y) = 2y(sigma^2+y^2-s^2)/([sigma^2+(y+s)^2][sigma^2+(y-s)^2]). -/
theorem Y_formula (σ s y : ℝ) (hσ : 0 < σ) :
    Y σ s y = 2 * y * (σ ^ 2 + y ^ 2 - s ^ 2) / ((σ ^ 2 + (y + s) ^ 2) * (σ ^ 2 + (y - s) ^ 2)) := by
  unfold Y k
  have h1 : σ ^ 2 + (y + s) ^ 2 ≠ 0 := by positivity
  have h2 : σ ^ 2 + (y - s) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Auf der Kante y = x - s mit 0 <= s < x < sigma ist Im Psi_0 > 0. -/
theorem Y_edge_pos (σ x s : ℝ) (hσ : 0 < σ) (hs : 0 ≤ s) (hsx : s < x) (hx : x < σ) :
    0 < Y σ s (x - s) := by
  rw [Y_formula σ s (x - s) hσ]
  have hfac : σ ^ 2 - x ^ 2 ≤ σ ^ 2 + (x - s) ^ 2 - s ^ 2 := by nlinarith
  have hpos : 0 < σ ^ 2 - x ^ 2 := by nlinarith
  have hy : 0 < x - s := by linarith
  have hnum : 0 < 2 * (x - s) * (σ ^ 2 + (x - s) ^ 2 - s ^ 2) := by
    have : 0 < σ ^ 2 + (x - s) ^ 2 - s ^ 2 := by linarith
    positivity
  positivity

/-- Paritäten: Re Psi_0 gerade, Im Psi_0 ungerade in phi. -/
theorem X_even (σ s y : ℝ) : X σ s (-y) = X σ s y := by
  unfold X g
  have e1 : (-y + s) ^ 2 = (y - s) ^ 2 := by ring
  have e2 : (-y - s) ^ 2 = (y + s) ^ 2 := by ring
  rw [e1, e2]
  ring

theorem Y_odd (σ s y : ℝ) : Y σ s (-y) = -Y σ s y := by
  unfold Y k
  have e1 : (-y + s) ^ 2 = (y - s) ^ 2 := by ring
  have e2 : (-y - s) ^ 2 = (y + s) ^ 2 := by ring
  rw [e1, e2]
  ring

/-! Störungspotential und Integranden -/

def P (β m s y : ℝ) : ℝ := Real.exp (6 * s) * m ^ 2 * y ^ 2 / (2 * β ^ 2)

def hR (β m σ s y : ℝ) : ℝ := P β m s y * X σ s y
def hI (β m σ s y : ℝ) : ℝ := P β m s y * Y σ s y

theorem P_nonneg (β m s y : ℝ) : 0 ≤ P β m s y := by
  unfold P
  positivity

theorem P_pos (β m s y : ℝ) (hβ : β ≠ 0) (hm : m ≠ 0) (hy : y ≠ 0) : 0 < P β m s y := by
  unfold P
  have : 0 < m ^ 2 := by positivity
  have : 0 < y ^ 2 := by positivity
  have : 0 < β ^ 2 := by positivity
  positivity

theorem P_even (β m s y : ℝ) : P β m s (-y) = P β m s y := by
  unfold P
  ring

theorem hR_even (β m σ s y : ℝ) : hR β m σ s (-y) = hR β m σ s y := by
  unfold hR
  rw [P_even, X_even]

theorem hI_odd (β m σ s y : ℝ) : hI β m σ s (-y) = -hI β m σ s y := by
  unfold hI
  rw [P_even, Y_odd]
  ring

theorem g_cont (σ : ℝ) (hσ : 0 < σ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    Continuous fun q => g σ (u q) := by
  unfold g
  exact continuous_const.div (continuous_const.add (hu.pow 2)) (fun q => by positivity)

theorem k_cont (σ : ℝ) (hσ : 0 < σ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    Continuous fun q => k σ (u q) := by
  unfold k
  exact hu.div (continuous_const.add (hu.pow 2)) (fun q => by positivity)

theorem P_cont (β m : ℝ) : Continuous (Function.uncurry (P β m)) := by
  show Continuous fun q : ℝ × ℝ => Real.exp (6 * q.1) * m ^ 2 * q.2 ^ 2 / (2 * β ^ 2)
  fun_prop

theorem hR_cont (β m σ : ℝ) (hσ : 0 < σ) : Continuous (Function.uncurry (hR β m σ)) := by
  show Continuous fun q : ℝ × ℝ => P β m q.1 q.2 * (g σ (q.2 + q.1) + g σ (q.2 - q.1))
  exact (P_cont β m).mul ((g_cont σ hσ (by fun_prop)).add (g_cont σ hσ (by fun_prop)))

theorem hI_cont (β m σ : ℝ) (hσ : 0 < σ) : Continuous (Function.uncurry (hI β m σ)) := by
  show Continuous fun q : ℝ × ℝ => P β m q.1 q.2 * (k σ (q.2 + q.1) + k σ (q.2 - q.1))
  exact (P_cont β m).mul ((k_cont σ hσ (by fun_prop)).add (k_cont σ hσ (by fun_prop)))

/-! Symmetrische Integrale -/

theorem sym_integral (h : ℝ → ℝ) (hc : Continuous h) (L : ℝ) :
    ∫ y in -L..L, h y = (∫ y in (0 : ℝ)..L, h (-y)) + ∫ y in (0 : ℝ)..L, h y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_neg (fun y => h y)]
  simp

theorem even_integral (h : ℝ → ℝ) (hc : Continuous h) (he : ∀ y, h (-y) = h y) (L : ℝ) :
    ∫ y in -L..L, h y = 2 * ∫ y in (0 : ℝ)..L, h y := by
  rw [sym_integral h hc L]
  simp only [he]
  ring

theorem odd_integral (h : ℝ → ℝ) (hc : Continuous h) (ho : ∀ y, h (-y) = -h y) (L : ℝ) :
    ∫ y in -L..L, h y = 0 := by
  rw [sym_integral h hc L]
  simp only [ho, intervalIntegral.integral_neg]
  ring

/-! Dreiecksintegral und Leibniz-Regel (wie im Duhamel-Kern) -/

/-- Orientiertes Dreiecksintegral über dem Charakteristikdreieck mit Spitze (alpha, phi). -/
def G (h : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, ∫ y in (φ - (α - s))..(φ + (α - s)), h s y

/-- Kantenintegral E(h,-). -/
def Eminus (h : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, (h s (φ + (α - s)) - h s (φ - (α - s)))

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

def prim (h : ℝ → ℝ → ℝ) (s u : ℝ) : ℝ := ∫ y in (0 : ℝ)..u, h s y

theorem prim_cont {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) :
    Continuous (Function.uncurry (prim h)) := by
  show Continuous fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, h p.1 y
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun y => h p.1 y)
    (hh.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

theorem prim_deriv {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (s u : ℝ) :
    HasDerivAt (prim h s) (h s u) u :=
  ((hh.uncurry_left s).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem inner_eq {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (s b c : ℝ) :
    ∫ y in b..c, h s y = prim h s c - prim h s b := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left]
  · exact (hh.uncurry_left s).intervalIntegrable _ _
  · exact (hh.uncurry_left s).intervalIntegrable _ _

theorem cont_comp {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun p => h (u p) (v p) :=
  hh.comp (hu.prodMk hv)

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

/-- d_phi G = E(h,-) (Leibniz-Regel mit beweglichen Grenzen). -/
theorem G_dphi {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (a α φ : ℝ) :
    HasDerivAt (fun y => G h a α y) (Eminus h a α φ) φ := by
  have hfun : (fun y => G h a α y) =
      fun y => ∫ s in a..α, (prim h s (y + (α - s)) - prim h s (y - (α - s))) := by
    funext y
    unfold G
    congr 1
    funext s
    rw [inner_eq hh s]
  rw [hfun]
  have hP := prim_cont hh
  exact param_deriv (fun s x => prim h s (x + (α - s)) - prim h s (x - (α - s)))
    (fun s x => h s (x + (α - s)) - h s (x - (α - s)))
    (by
      show Continuous fun p : ℝ × ℝ => prim h p.1 (p.2 + (α - p.1)) - prim h p.1 (p.2 - (α - p.1))
      exact (cont_comp hP (by fun_prop) (by fun_prop)).sub (cont_comp hP (by fun_prop) (by fun_prop)))
    (by
      show Continuous fun p : ℝ × ℝ => h p.1 (p.2 + (α - p.1)) - h p.1 (p.2 - (α - p.1))
      exact (cont_comp hh (by fun_prop) (by fun_prop)).sub (cont_comp hh (by fun_prop) (by fun_prop)))
    (fun s x => (hasDerivAt_addc (prim_deriv hh) s (α - s) x).sub
      (hasDerivAt_subc (prim_deriv hh) s (α - s) x))
    a α φ

/-! Erste Korrektur bei phi = 0 -/

/-- r_1(x) = -(2/hbar^2) Integral_0^x Integral_0^(x-s) P Re Psi_0. -/
def r1 (ħ β m σ x : ℝ) : ℝ := -(2 / ħ ^ 2) * ∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..(x - s), hR β m σ s y

/-- b_1(x) = -(2/hbar^2) Integral_0^x P(s,x-s) Im Psi_0(s,x-s) ds. -/
def b1 (ħ β m σ x : ℝ) : ℝ := -(2 / ħ ^ 2) * ∫ s in (0 : ℝ)..x, hI β m σ s (x - s)

/-- Re Psi_1(x,0) = -(1/hbar^2) G(P Re Psi_0)(x,0) = r_1(x) (Symmetrie des Charakteristikintervalls). -/
theorem re_psi1_value (ħ β m σ x : ℝ) (hσ : 0 < σ) :
    -(1 / ħ ^ 2) * G (hR β m σ) 0 x 0 = r1 ħ β m σ x := by
  unfold G r1
  have hin : ∀ s : ℝ, (∫ y in (0 - (x - s))..(0 + (x - s)), hR β m σ s y) =
      2 * ∫ y in (0 : ℝ)..(x - s), hR β m σ s y := by
    intro s
    rw [zero_sub, zero_add]
    exact even_integral (fun y => hR β m σ s y) ((hR_cont β m σ hσ).uncurry_left s)
      (fun y => hR_even β m σ s y) (x - s)
  simp only [hin, intervalIntegral.integral_const_mul]
  ring

/-- Im Psi_1(x,0) = 0: der Integrand P Im Psi_0 ist ungerade. -/
theorem im_psi1_value (ħ β m σ x : ℝ) (hσ : 0 < σ) :
    -(1 / ħ ^ 2) * G (hI β m σ) 0 x 0 = 0 := by
  unfold G
  have hin : ∀ s : ℝ, (∫ y in (0 - (x - s))..(0 + (x - s)), hI β m σ s y) = 0 := by
    intro s
    rw [zero_sub, zero_add]
    exact odd_integral (fun y => hI β m σ s y) ((hI_cont β m σ hσ).uncurry_left s)
      (fun y => hI_odd β m σ s y) (x - s)
  simp only [hin, intervalIntegral.integral_zero, mul_zero]

/-- d_phi Re Psi_1(x,0) = 0. -/
theorem re_psi1_dphi (ħ β m σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun φ => -(1 / ħ ^ 2) * G (hR β m σ) 0 x φ) 0 0 := by
  have h := (G_dphi (hR_cont β m σ hσ) 0 x 0).const_mul (-(1 / ħ ^ 2))
  convert h using 1
  unfold Eminus
  have hin : ∀ s : ℝ, hR β m σ s (0 + (x - s)) - hR β m σ s (0 - (x - s)) = 0 := by
    intro s
    rw [zero_sub, hR_even, zero_add, sub_self]
  simp only [hin, intervalIntegral.integral_zero, mul_zero]

/-- d_phi Im Psi_1(x,0) = b_1(x) (Leibniz, bewegliche Grenzen, ungerader Integrand). -/
theorem im_psi1_dphi (ħ β m σ x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun φ => -(1 / ħ ^ 2) * G (hI β m σ) 0 x φ) (b1 ħ β m σ x) 0 := by
  have h := (G_dphi (hI_cont β m σ hσ) 0 x 0).const_mul (-(1 / ħ ^ 2))
  convert h using 1
  unfold Eminus b1
  have hin : ∀ s : ℝ, hI β m σ s (0 + (x - s)) - hI β m σ s (0 - (x - s)) =
      2 * hI β m σ s (x - s) := by
    intro s
    rw [zero_sub, hI_odd, zero_add]
    ring
  simp only [hin, intervalIntegral.integral_const_mul]
  ring

/-! Vorzeichen von r_1 und b_1 -/

theorem inner_pos (β m σ x s : ℝ) (hσ : 0 < σ) (hβ : β ≠ 0) (hm : m ≠ 0) (hs : s < x) :
    0 < ∫ y in (0 : ℝ)..(x - s), hR β m σ s y := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact ((hR_cont β m σ hσ).uncurry_left s).intervalIntegrable _ _
  · intro y hy
    exact mul_pos (P_pos β m s y hβ hm (ne_of_gt hy.1)) (X_pos σ s y hσ)
  · linarith

theorem outer_cont (β m σ x : ℝ) (hσ : 0 < σ) :
    Continuous fun s => ∫ y in (0 : ℝ)..(x - s), hR β m σ s y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s y => hR β m σ s y) (hR_cont β m σ hσ) (continuous_const.sub continuous_id)

theorem r1_neg (ħ β m σ x : ℝ) (hħ : ħ ≠ 0) (hσ : 0 < σ) (hβ : β ≠ 0) (hm : m ≠ 0)
    (hx : 0 < x) : r1 ħ β m σ x < 0 := by
  unfold r1
  have hI : 0 < ∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..(x - s), hR β m σ s y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (outer_cont β m σ x hσ).intervalIntegrable _ _
    · intro s hs
      exact inner_pos β m σ x s hσ hβ hm hs.2
    · exact hx
  have hc : 0 < 2 / ħ ^ 2 := by positivity
  nlinarith

theorem edge_cont (β m σ x : ℝ) (hσ : 0 < σ) : Continuous fun s => hI β m σ s (x - s) :=
  cont_comp (hI_cont β m σ hσ) continuous_id (continuous_const.sub continuous_id)

theorem b1_neg (ħ β m σ x : ℝ) (hħ : ħ ≠ 0) (hσ : 0 < σ) (hβ : β ≠ 0) (hm : m ≠ 0)
    (hx : 0 < x) (hxσ : x < σ) : b1 ħ β m σ x < 0 := by
  unfold b1
  have hI : 0 < ∫ s in (0 : ℝ)..x, hI β m σ s (x - s) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (edge_cont β m σ x hσ).intervalIntegrable _ _
    · intro s hs
      have hy : x - s ≠ 0 := by linarith [hs.2]
      exact mul_pos (P_pos β m s (x - s) hβ hm hy) (Y_edge_pos σ x s hσ hs.1.le hs.2 hxσ)
    · exact hx
  have hc : 0 < 2 / ħ ^ 2 := by positivity
  nlinarith

/-! Strom- und Flusskorrektur -/

/-- J^phi_lam = hbar Im(conj(Psi_0 + lam Psi_1)(d_phi Psi_0 + lam d_phi Psi_1)) mit Psi_0 = A,
Psi_1 = r_1 (reell), d_phi Psi_0 = i B, d_phi Psi_1 = c + i b_1: die Entwicklung ist
hbar A B + lam hbar (r_1 B + A b_1) + lam^2 hbar r_1 b_1. -/
theorem current_expansion (ħ lam a b r c d : ℝ) :
    ħ * ((starRingEnd ℂ) ((a : ℂ) + lam * r) * (I * b + lam * ((c : ℂ) + I * d))).im =
      ħ * (a * b) + lam * (ħ * (r * b + a * d)) + lam ^ 2 * (ħ * (r * d)) := by
  simp only [map_add, map_mul, Complex.conj_ofReal, mul_im, add_re, add_im, mul_re, ofReal_re,
    ofReal_im, I_re, I_im]
  ring

def J0 (ħ σ x : ℝ) : ℝ := ħ * (A σ x * B σ x)
def J1 (ħ β m σ x : ℝ) : ℝ := ħ * (r1 ħ β m σ x * B σ x + A σ x * b1 ħ β m σ x)

theorem J0_pos (ħ σ x : ℝ) (hħ : 0 < ħ) (hσ : 0 < σ) (hx : 0 ≤ x) (hxσ : x < σ) :
    0 < J0 ħ σ x := by
  unfold J0
  have hA : 0 < A σ x := by unfold A; positivity
  have hB := B_pos σ x hσ hx hxσ
  positivity

theorem J1_neg (ħ β m σ x : ℝ) (hħ : 0 < ħ) (hσ : 0 < σ) (hβ : β ≠ 0) (hm : m ≠ 0)
    (hx : 0 < x) (hxσ : x < σ) : J1 ħ β m σ x < 0 := by
  unfold J1
  have hA : 0 < A σ x := by unfold A; positivity
  have hB := B_pos σ x hσ hx.le hxσ
  have hr := r1_neg ħ β m σ x hħ.ne' hσ hβ hm hx
  have hb := b1_neg ħ β m σ x hħ.ne' hσ hβ hm hx hxσ
  have h1 : r1 ħ β m σ x * B σ x < 0 := mul_neg_of_neg_of_pos hr hB
  have h2 : A σ x * b1 ħ β m σ x < 0 := mul_neg_of_pos_of_neg hA hb
  nlinarith

theorem A_cont (σ : ℝ) (hσ : 0 < σ) : Continuous (A σ) := by
  unfold A
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)

theorem B_cont (σ : ℝ) (hσ : 0 < σ) : Continuous (B σ) := by
  unfold B
  exact (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun x => by positivity)

theorem r1_cont (ħ β m σ : ℝ) (hσ : 0 < σ) : Continuous (r1 ħ β m σ) := by
  unfold r1
  have hin : Continuous (Function.uncurry fun (x s : ℝ) => ∫ y in (0 : ℝ)..(x - s), hR β m σ s y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) y => hR β m σ q.2 y)
      ((hR_cont β m σ hσ).comp (continuous_fst.snd.prodMk continuous_snd))
      (continuous_fst.sub continuous_snd)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hin continuous_id)

theorem b1_cont (ħ β m σ : ℝ) (hσ : 0 < σ) : Continuous (b1 ħ β m σ) := by
  unfold b1
  have hin : Continuous (Function.uncurry fun (x s : ℝ) => hI β m σ s (x - s)) := by
    show Continuous fun q : ℝ × ℝ => hI β m σ q.2 (q.1 - q.2)
    exact cont_comp (hI_cont β m σ hσ) continuous_snd (continuous_fst.sub continuous_snd)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hin continuous_id)

theorem J1_cont (ħ β m σ : ℝ) (hσ : 0 < σ) : Continuous (J1 ħ β m σ) := by
  unfold J1
  exact continuous_const.mul (((r1_cont ħ β m σ hσ).mul (B_cont σ hσ)).add
    ((A_cont σ hσ).mul (b1_cont ħ β m σ hσ)))

theorem J0_cont (ħ σ : ℝ) (hσ : 0 < σ) : Continuous (J0 ħ σ) := by
  unfold J0
  exact continuous_const.mul ((A_cont σ hσ).mul (B_cont σ hσ))

/-- F_1(x,0) = Integral_0^x J_1(s,0) ds < 0. -/
def F1 (ħ β m σ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, J1 ħ β m σ s
def F0 (ħ σ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, J0 ħ σ s

theorem F1_neg (ħ β m σ x : ℝ) (hħ : 0 < ħ) (hσ : 0 < σ) (hβ : β ≠ 0) (hm : m ≠ 0)
    (hx : 0 < x) (hxσ : x < σ) : F1 ħ β m σ x < 0 := by
  unfold F1
  have h : 0 < ∫ s in (0 : ℝ)..x, -J1 ħ β m σ s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (J1_cont ħ β m σ hσ).neg.intervalIntegrable _ _
    · intro s hs
      have := J1_neg ħ β m σ s hħ hσ hβ hm hs.1 (lt_trans hs.2 hxσ)
      linarith
    · exact hx
  rw [intervalIntegral.integral_neg] at h
  linarith

/-! Satz über implizite Funktionen und Vorzeichen der Verschiebung -/

theorem invertible_partial (F1v J0v : ℝ) (hJ : J0v ≠ 0) :
    ((F1v • ContinuousLinearMap.fst ℝ ℝ ℝ + J0v • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 J0v hJ), ?_⟩
  ext
  simp

/-- Allgemeine Fassung: Hat die Flussmarke Phi(lam, alpha) = F_lam(alpha, 0) bei (0, x) die
strikte Ableitung F_1 d lam + J_0 d alpha mit J_0 > 0 und F_1 < 0, so gibt es eine Funktion
alpha_min mit alpha_min(0) = x, Phi(lam, alpha_min(lam)) = Phi(0, x) nahe lam = 0 und
alpha_min'(0) = -F_1/J_0 > 0; für a_min = e^(alpha_min) ist a_min'(0) = a_min(0) (-F_1/J_0) > 0. -/
theorem minimum_shift (Φ : ℝ × ℝ → ℝ) (x F1v J0v : ℝ)
    (hΦ : HasStrictFDerivAt Φ (F1v • ContinuousLinearMap.fst ℝ ℝ ℝ +
      J0v • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), x))
    (hJ : 0 < J0v) (hF : F1v < 0) :
    ∃ αm : ℝ → ℝ, αm 0 = x ∧ (∀ᶠ l in 𝓝 (0 : ℝ), Φ (l, αm l) = Φ (0, x)) ∧
      HasDerivAt αm (-F1v / J0v) 0 ∧ 0 < -F1v / J0v ∧
      HasDerivAt (fun l => Real.exp (αm l)) (Real.exp x * (-F1v / J0v)) 0 ∧
      0 < Real.exp x * (-F1v / J0v) := by
  have hinv := invertible_partial F1v J0v hJ.ne'
  set ψ := hΦ.implicitFunctionOfProdDomain hinv with hψ
  have h0 : ψ 0 = x := eq_of_tendsto_nhds (hΦ.tendsto_implicitFunctionOfProdDomain hinv)
  have hev : ∀ᶠ l in 𝓝 (0 : ℝ), Φ (l, ψ l) = Φ (0, x) :=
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
    (hasDerivAt_const (0 : ℝ) (Φ (0, x))).congr_of_eventuallyEq hev
  have huniq := hcomp.unique hconst
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at huniq
  have hdv : d = -F1v / J0v := by
    field_simp
    linarith
  have hpos : 0 < -F1v / J0v := div_pos (by linarith) hJ
  refine ⟨ψ, h0, hev, hdv ▸ hd, hpos, ?_, mul_pos (Real.exp_pos x) hpos⟩
  have he := (Real.hasDerivAt_exp (ψ 0)).comp (0 : ℝ) (hdv ▸ hd)
  rw [h0] at he
  exact he

/-- Konkrete Fassung im Modell erster Ordnung F_lam = F_0 + lam F_1 mit F_0, F_1 als Integrale
von J_0 und J_1: die Ableitung bei (0, x) ist F_1(x) d lam + J_0(x) d alpha. -/
theorem model_strict_deriv (ħ β m σ x : ℝ) (hσ : 0 < σ) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => F0 ħ σ q.2 + q.1 * F1 ħ β m σ q.2)
      (F1 ħ β m σ x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        J0 ħ σ x • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), x) := by
  have h0 : HasStrictDerivAt (F0 ħ σ) (J0 ħ σ x) x :=
    (J0_cont ħ σ hσ).integral_hasStrictDerivAt 0 x
  have h1 : HasStrictDerivAt (F1 ħ β m σ) (J1 ħ β m σ x) x :=
    (J1_cont ħ β m σ hσ).integral_hasStrictDerivAt 0 x
  have hs0 := h0.hasStrictFDerivAt.comp ((0 : ℝ), x) (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), x)))
  have hs1 := h1.hasStrictFDerivAt.comp ((0 : ℝ), x) (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), x)))
  have hm := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), x))).mul hs1
  have hsum := hs0.add hm
  convert hsum using 1
  ext q
  · simp
  · simp

/-- Hauptsatz von §13.5: Das schwache positive massive Potential vergrößert in erster Ordnung
den minimalen Skalenfaktor. -/
theorem minimal_scale_factor_grows (ħ β m σ x : ℝ) (hħ : 0 < ħ) (hσ : 0 < σ) (hβ : β ≠ 0)
    (hm : m ≠ 0) (hx : 0 < x) (hxσ : x < σ) :
    ∃ αm : ℝ → ℝ, αm 0 = x ∧
      (∀ᶠ l in 𝓝 (0 : ℝ), F0 ħ σ (αm l) + l * F1 ħ β m σ (αm l) = F0 ħ σ x) ∧
      HasDerivAt αm (-F1 ħ β m σ x / J0 ħ σ x) 0 ∧ 0 < -F1 ħ β m σ x / J0 ħ σ x ∧
      HasDerivAt (fun l => Real.exp (αm l)) (Real.exp x * (-F1 ħ β m σ x / J0 ħ σ x)) 0 ∧
      0 < Real.exp x * (-F1 ħ β m σ x / J0 ħ σ x) := by
  obtain ⟨αm, h0, hev, hd, hpos, he, hepos⟩ := minimum_shift _ x _ _
    (model_strict_deriv ħ β m σ x hσ) (J0_pos ħ σ x hħ hσ hx.le hxσ)
    (F1_neg ħ β m σ x hħ hσ hβ hm hx hxσ)
  refine ⟨αm, h0, ?_, hd, hpos, he, hepos⟩
  filter_upwards [hev] with l hl
  simpa using hl

end

end SkalenfaktorVerschiebung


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
