import Lean
import Mathlib
/-
Beweis: Der exakte gemeinsame Interferenzzustand und seine Phasengradienten
Kapitel: 11
Baut auf: Bounce/UnifiedBounce
Aussage: Für sigma > 0 ist Psi_0 = f(phi+alpha) + f(phi-alpha) mit f(s) = 1/(sigma - i s) gleich 2(sigma - i phi)/((sigma - i phi)^2 + alpha^2), jeder Summand löst die Wheeler-DeWitt-Gleichung, der Zustand ist kein Produkt, |Psi_0|^2 = 4(sigma^2+phi^2)/D ist positiv, die Ströme Im(Psi* d Psi) sind R_0^2 P_alpha und R_0^2 P_phi, mit g(s) = sigma/(sigma^2+s^2) gilt P_alpha = g(u) - g(v) und P_phi = g(u) + g(v) - g(phi) samt |P_alpha| <= 1/sigma und |P_phi| <= 2/sigma, und bei phi = 0 ist J^phi für |alpha| > sigma negativ.
-/



namespace InterferenzZustand
noncomputable section
open Complex

def D (s a p : ℝ) := (s^2+(p+a)^2)*(s^2+(p-a)^2)
def density (s a p : ℝ) := 4*(s^2+p^2)/D s a p
def pa (s a p : ℝ) := -4*s*a*p/D s a p
def pp (s a p : ℝ) := s*((s^2+p^2)^2+4*a^2*p^2-a^4)/((s^2+p^2)*D s a p)

/-- Bausteine: f(x) = g(x) + i B(x). -/
def g (s x : ℝ) := s/(s^2+x^2)
def B (s x : ℝ) := x/(s^2+x^2)
def dg (s x : ℝ) := -2*s*x/(s^2+x^2)^2
def dB (s x : ℝ) := (s^2-x^2)/(s^2+x^2)^2

def f (s x : ℝ) : ℂ := 1/((s:ℂ)-I*x)
def psi0 (s a p : ℝ) : ℂ := f s (p+a)+f s (p-a)

/-- Real- und Imaginärteil von Psi_0 sowie ihre Ableitungen. -/
def X (s a p : ℝ) := g s (p+a)+g s (p-a)
def Y (s a p : ℝ) := B s (p+a)+B s (p-a)

theorem pos_sum (s x : ℝ) (hs : 0 < s) : 0 < s^2+x^2 := by positivity

theorem f_real_form (s x : ℝ) (hs : 0 < s) :
    f s x=(g s x : ℂ)+(B s x : ℂ)*I := by
  have hne : (s:ℂ)-I*x ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hq : (s^2+x^2 : ℝ) ≠ 0 := (pos_sum s x hs).ne'
  unfold f
  rw [div_eq_iff hne]
  apply Complex.ext
  · simp only [one_re, mul_re, add_re, add_im, sub_re, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    unfold g B
    field_simp
    ring
  · simp only [one_im, mul_re, add_re, add_im, sub_re, sub_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    unfold g B
    field_simp
    ring

theorem psi0_real_form (s a p : ℝ) (hs : 0 < s) :
    psi0 s a p=(X s a p : ℂ)+(Y s a p : ℂ)*I := by
  unfold psi0 X Y
  rw [f_real_form s _ hs, f_real_form s _ hs]
  push_cast
  ring

/-- Geschlossene Form: Psi_0 = 2(sigma - i phi)/((sigma - i phi)^2 + alpha^2). -/
theorem psi0_closed_form (s a p : ℝ) (hs : 0 < s) :
    psi0 s a p=2*((s:ℂ)-I*p)/(((s:ℂ)-I*p)^2+(a:ℂ)^2) := by
  have h1 : (s:ℂ)-I*((p+a:ℝ):ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : (s:ℂ)-I*((p-a:ℝ):ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hprod : ((s:ℂ)-I*p)^2+(a:ℂ)^2=((s:ℂ)-I*((p+a:ℝ):ℂ))*((s:ℂ)-I*((p-a:ℝ):ℂ)) := by
    push_cast
    linear_combination (a:ℂ)^2*I_sq
  rw [hprod]
  unfold psi0 f
  field_simp
  push_cast
  ring

theorem denominator_forms (s a p : ℝ) :
    D s a p=(s^2+a^2-p^2)^2+4*s^2*p^2 := by
  dsimp [D]; ring

theorem denominator_positive (s a p : ℝ) (hs : 0 < s) : 0 < D s a p := by
  dsimp [D]; positivity

/-- |Psi_0|^2 = R_0^2 = 4(sigma^2+phi^2)/D, positiv: keine Knoten. -/
theorem normSq_psi0 (s a p : ℝ) (hs : 0 < s) :
    Complex.normSq (psi0 s a p)=density s a p ∧ 0 < density s a p := by
  have hD := denominator_positive s a p hs
  have hu := pos_sum s (p+a) hs
  have hv := pos_sum s (p-a) hs
  constructor
  · rw [psi0_real_form s a p hs, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    unfold X Y g B density D
    field_simp
    ring
  · unfold density
    positivity

/-- Ableitungen der Bausteine. -/
theorem hasDerivAt_g (s x : ℝ) (hs : 0 < s) : HasDerivAt (g s) (dg s x) x := by
  have hq := (pos_sum s x hs).ne'
  have h := (hasDerivAt_const x s).div ((hasDerivAt_const x (s^2)).add ((hasDerivAt_id x).pow 2)) hq
  convert h using 1
  simp [dg]
  field_simp

theorem hasDerivAt_B (s x : ℝ) (hs : 0 < s) : HasDerivAt (B s) (dB s x) x := by
  have hq := (pos_sum s x hs).ne'
  have h := (hasDerivAt_id x).div ((hasDerivAt_const x (s^2)).add ((hasDerivAt_id x).pow 2)) hq
  convert h using 1
  simp [dB]
  field_simp
  ring

/-- Ableitung von Psi_0 nach alpha und nach phi (komplex, über Real- und Imaginärteil). -/
theorem psi0_alpha_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => psi0 s x p)
      (((dg s (p+a)-dg s (p-a) : ℝ) : ℂ)+((dB s (p+a)-dB s (p-a) : ℝ) : ℂ)*I) a := by
  have hu := (hasDerivAt_id a).const_add p
  have hv := (hasDerivAt_id a).const_sub p
  have hX := ((hasDerivAt_g s (p+a) hs).comp a hu).add ((hasDerivAt_g s (p-a) hs).comp a hv)
  have hY := ((hasDerivAt_B s (p+a) hs).comp a hu).add ((hasDerivAt_B s (p-a) hs).comp a hv)
  have h := (hX.ofReal_comp).add ((hY.ofReal_comp).mul_const I)
  have hfun : (fun x => psi0 s x p)=fun x => ((X s x p : ℝ) : ℂ)+((Y s x p : ℝ) : ℂ)*I := by
    funext x; exact psi0_real_form s x p hs
  rw [hfun]
  convert h using 1
  push_cast
  ring

theorem psi0_phi_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun y => psi0 s a y)
      (((dg s (p+a)+dg s (p-a) : ℝ) : ℂ)+((dB s (p+a)+dB s (p-a) : ℝ) : ℂ)*I) p := by
  have hu := (hasDerivAt_id p).add_const a
  have hv := (hasDerivAt_id p).sub_const a
  have hX := ((hasDerivAt_g s (p+a) hs).comp p hu).add ((hasDerivAt_g s (p-a) hs).comp p hv)
  have hY := ((hasDerivAt_B s (p+a) hs).comp p hu).add ((hasDerivAt_B s (p-a) hs).comp p hv)
  have h := (hX.ofReal_comp).add ((hY.ofReal_comp).mul_const I)
  have hfun : (fun y => psi0 s a y)=fun y => ((X s a y : ℝ) : ℂ)+((Y s a y : ℝ) : ℂ)*I := by
    funext y; exact psi0_real_form s a y hs
  rw [hfun]
  convert h using 1
  push_cast
  ring

/-- Strom in alpha-Richtung: Im(Psi_0^* d_alpha Psi_0) = R_0^2 P_alpha. -/
theorem current_alpha (s a p : ℝ) (hs : 0 < s) :
    (starRingEnd ℂ (psi0 s a p)*
      (((dg s (p+a)-dg s (p-a) : ℝ) : ℂ)+((dB s (p+a)-dB s (p-a) : ℝ) : ℂ)*I)).im=
      density s a p*pa s a p := by
  rw [psi0_real_form s a p hs]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, mul_re, I_re, I_im, neg_re, neg_im]
  have hu := (pos_sum s (p+a) hs).ne'
  have hv := (pos_sum s (p-a) hs).ne'
  have hp := (pos_sum s p hs).ne'
  unfold X Y g B dg dB density pa D
  field_simp
  ring

/-- Strom in phi-Richtung: J^phi = Im(Psi_0^* d_phi Psi_0) = R_0^2 P_phi. -/
theorem current_phi (s a p : ℝ) (hs : 0 < s) :
    (starRingEnd ℂ (psi0 s a p)*
      (((dg s (p+a)+dg s (p-a) : ℝ) : ℂ)+((dB s (p+a)+dB s (p-a) : ℝ) : ℂ)*I)).im=
      density s a p*pp s a p := by
  rw [psi0_real_form s a p hs]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, mul_re, I_re, I_im, neg_re, neg_im]
  have hu := (pos_sum s (p+a) hs).ne'
  have hv := (pos_sum s (p-a) hs).ne'
  have hp := (pos_sum s p hs).ne'
  unfold X Y g B dg dB density pp D
  field_simp
  ring

/-- Jeder Summand h(phi+alpha), h(phi-alpha) erfüllt (d_alpha^2 - d_phi^2) = 0. -/
theorem wdw_plus (h : ℝ → ℂ) (a p : ℝ) :
    deriv (fun x => deriv (fun y => h (p+y)) x) a=
      deriv (fun y => deriv (fun z => h (z+a)) y) p := by
  have e1 : (fun x => deriv (fun y => h (p+y)) x)=fun x => deriv h (p+x) := by
    funext x; exact deriv_comp_const_add h p x
  have e2 : (fun y => deriv (fun z => h (z+a)) y)=fun y => deriv h (y+a) := by
    funext y; exact deriv_comp_add_const h a y
  rw [e1, e2, deriv_comp_const_add, deriv_comp_add_const, add_comm]

theorem wdw_minus (h : ℝ → ℂ) (a p : ℝ) :
    deriv (fun x => deriv (fun y => h (p-y)) x) a=
      deriv (fun y => deriv (fun z => h (z-a)) y) p := by
  have e1 : (fun x => deriv (fun y => h (p-y)) x)=fun x => -deriv h (p-x) := by
    funext x; exact deriv_comp_const_sub h p x
  have e2 : (fun y => deriv (fun z => h (z-a)) y)=fun y => deriv h (y-a) := by
    funext y; exact deriv_comp_sub_const h a y
  rw [e1, e2, deriv.fun_neg, deriv_comp_const_sub, deriv_comp_sub_const, neg_neg]

/-- Der gemeinsame Zustand ist kein Produkt A(alpha) B(phi) (Beispiel sigma = 1). -/
theorem psi0_not_product :
    ¬ ∃ A Bf : ℝ → ℂ, ∀ a p, psi0 1 a p=A a*Bf p := by
  rintro ⟨A, Bf, h⟩
  have key : psi0 1 0 0*psi0 1 1 1=psi0 1 1 0*psi0 1 0 1 := by
    rw [h 0 0, h 1 1, h 1 0, h 0 1]; ring
  simp only [psi0, f_real_form 1 _ one_pos] at key
  have him := congrArg Complex.im key
  norm_num [g, B] at him

/-- Bei phi = 0 ist J^phi für |alpha| > sigma negativ. -/
theorem current_phi_negative (s a : ℝ) (hs : 0 < s) (ha : s^2 < a^2) :
    density s a 0*pp s a 0 < 0 := by
  have hD := denominator_positive s a 0 hs
  have hd : 0 < density s a 0 := by unfold density; positivity
  have hp : pp s a 0 < 0 := by
    unfold pp
    apply div_neg_of_neg_of_pos
    · have : (s^2+0^2)^2+4*a^2*0^2-a^4=(s^2-a^2)*(s^2+a^2) := by ring
      rw [this]
      have h1 : s^2-a^2 < 0 := by linarith
      have h2 : 0 < s^2+a^2 := by positivity
      nlinarith [mul_neg_of_neg_of_pos h1 h2]
    · positivity
  exact mul_neg_of_pos_of_neg hd hp

/-- Darstellung der Phasengradienten durch g. -/
theorem pa_via_g (s a p : ℝ) (hs : 0 < s) : pa s a p=g s (p+a)-g s (p-a) := by
  have hu := (pos_sum s (p+a) hs).ne'
  have hv := (pos_sum s (p-a) hs).ne'
  unfold pa g D
  field_simp
  ring

theorem pp_via_g (s a p : ℝ) (hs : 0 < s) : pp s a p=g s (p+a)+g s (p-a)-g s p := by
  have hu := (pos_sum s (p+a) hs).ne'
  have hv := (pos_sum s (p-a) hs).ne'
  have hp := (pos_sum s p hs).ne'
  unfold pp g D
  field_simp
  ring

theorem g_bounds (s x : ℝ) (hs : 0 < s) : 0 < g s x ∧ g s x ≤ 1/s := by
  have hq := pos_sum s x hs
  constructor
  · unfold g; positivity
  · unfold g
    rw [div_le_div_iff₀ hq hs]
    nlinarith [sq_nonneg x]

/-- Schranken |P_alpha| <= 1/sigma und |P_phi| <= 2/sigma. -/
theorem momentum_bounds (s a p : ℝ) (hs : 0 < s) :
    |pa s a p| ≤ 1/s ∧ |pp s a p| ≤ 2/s := by
  obtain ⟨u1, u2⟩ := g_bounds s (p+a) hs
  obtain ⟨v1, v2⟩ := g_bounds s (p-a) hs
  obtain ⟨w1, w2⟩ := g_bounds s p hs
  have h2 : 2/s=1/s+1/s := by ring
  rw [pa_via_g s a p hs, pp_via_g s a p hs]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

end
end InterferenzZustand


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
