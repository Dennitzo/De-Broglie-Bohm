import Lean
import Mathlib
/-
Beweis: Krümmungsschranken, Eigenzeit und Vollständigkeitskern der Interferenzbahn
Kapitel: 11
Baut auf: Bounce/Interferenz/InterferenzZustand; Bounce/Interferenz/Stromkurve; Bounce/UnifiedBounce
Aussage: Mit g(s) = sigma/(sigma^2+s^2), P_alpha = g(u) - g(v), P_phi = g(u) + g(v) - g(phi) und Q = (P_alpha^2 - P_phi^2)/2 gilt |Q_alpha| <= 6/sigma^3; auf einer Bahn mit alpha >= alpha_0 folgen |H| <= beta e^(-3 alpha_0)/sigma und |Hdot| <= beta^2 e^(-6 alpha_0)(6/sigma^3 + 3/sigma^2) und damit beschränkte Krümmungsinvarianten; dt/dphi = e^(3 alpha)/(beta P_phi) ist für 0 < P_phi <= 2/sigma positiv nach unten beschränkt, sodass Eigenzeit, zeitartige Eigenzeit und affiner Nullparameter in beide Richtungen unbeschränkt sind; für sigma = beta = 1 und alpha_0 = 1/2 ist c = 26/25 + arctan(1/2) < pi/2 und die Bounce-Werte sind (96/125)e^(-3), (576/125)e^(-3), 12 (96/125)^2 e^(-6) und (9/50) e^(-3).
-/



namespace BounceSchranken
noncomputable section
open Filter Topology

def g (s x : ℝ) := s/(s^2+x^2)
def dg (s x : ℝ) := -2*s*x/(s^2+x^2)^2
def Pa (s a p : ℝ) := g s (p+a)-g s (p-a)
def Pp (s a p : ℝ) := g s (p+a)+g s (p-a)-g s p
def Qf (s a p : ℝ) := ((Pa s a p)^2-(Pp s a p)^2)/2
def Qa (s a p : ℝ) := Pa s a p*(dg s (p+a)+dg s (p-a))-Pp s a p*(dg s (p+a)-dg s (p-a))

theorem hasDerivAt_g (s x : ℝ) (hs : 0 < s) : HasDerivAt (g s) (dg s x) x := by
  have hq : s^2+x^2 ≠ 0 := ne_of_gt (by positivity)
  have h := (hasDerivAt_const x s).div ((hasDerivAt_const x (s^2)).add ((hasDerivAt_id x).pow 2)) hq
  convert h using 1
  simp [dg]
  field_simp

theorem g_bounds (s x : ℝ) (hs : 0 < s) : 0 < g s x ∧ g s x ≤ 1/s := by
  have hq : 0 < s^2+x^2 := by positivity
  constructor
  · unfold g; positivity
  · unfold g
    rw [div_le_div_iff₀ hq hs]
    nlinarith [sq_nonneg x]

theorem dg_bound (s x : ℝ) (hs : 0 < s) : |dg s x| ≤ 1/s^2 := by
  have hq : 0 < s^2+x^2 := by positivity
  unfold dg
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (s^2+x^2)^2), div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |(-2*s*x)| ≤ s^2+x^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s+x), sq_nonneg (s-x)]
  have h2 : s^2 ≤ s^2+x^2 := by nlinarith [sq_nonneg x]
  calc |(-2*s*x)| *s^2 ≤ (s^2+x^2)*(s^2+x^2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 1*(s^2+x^2)^2 := by ring

/-- Q_alpha als echte Ableitung von Q = (P_alpha^2 - P_phi^2)/2 nach alpha. -/
theorem Q_alpha_derivative (s a p : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => Qf s x p) (Qa s a p) a := by
  have hu := (hasDerivAt_id a).const_add p
  have hv := (hasDerivAt_id a).const_sub p
  have hgu := (hasDerivAt_g s (p+a) hs).comp a hu
  have hgv := (hasDerivAt_g s (p-a) hs).comp a hv
  have hPa := hgu.sub hgv
  have hPp := (hgu.add hgv).sub_const (g s p)
  have h := ((hPa.pow 2).sub (hPp.pow 2)).div_const 2
  convert h using 1
  simp only [Qa, Pa, Pp, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
  ring

/-- |Q_alpha| <= 6/sigma^3. -/
theorem Q_alpha_bound (s a p : ℝ) (hs : 0 < s) : |Qa s a p| ≤ 6/s^3 := by
  obtain ⟨u1, u2⟩ := g_bounds s (p+a) hs
  obtain ⟨v1, v2⟩ := g_bounds s (p-a) hs
  obtain ⟨w1, w2⟩ := g_bounds s p hs
  have hA : |Pa s a p| ≤ 1/s := by
    unfold Pa; rw [abs_le]; constructor <;> linarith
  have hP : |Pp s a p| ≤ 2/s := by
    unfold Pp; rw [abs_le]; constructor <;> linarith [show 2/s=1/s+1/s by ring]
  have du := dg_bound s (p+a) hs
  have dv := dg_bound s (p-a) hs
  have hs1 : |dg s (p+a)+dg s (p-a)| ≤ 2/s^2 := by
    calc _ ≤ |dg s (p+a)| + |dg s (p-a)| := abs_add_le _ _
      _ ≤ 1/s^2+1/s^2 := add_le_add du dv
      _ = 2/s^2 := by ring
  have hs2 : |dg s (p+a)-dg s (p-a)| ≤ 2/s^2 := by
    calc _ ≤ |dg s (p+a)| + |dg s (p-a)| := abs_sub _ _
      _ ≤ 1/s^2+1/s^2 := add_le_add du dv
      _ = 2/s^2 := by ring
  unfold Qa
  calc _ ≤ |Pa s a p*(dg s (p+a)+dg s (p-a))| + |Pp s a p*(dg s (p+a)-dg s (p-a))| := abs_sub _ _
    _ = |Pa s a p| *|dg s (p+a)+dg s (p-a)| + |Pp s a p| *|dg s (p+a)-dg s (p-a)| := by
        rw [abs_mul, abs_mul]
    _ ≤ (1/s)*(2/s^2)+(2/s)*(2/s^2) := by
        apply add_le_add
        · exact mul_le_mul hA hs1 (abs_nonneg _) (by positivity)
        · exact mul_le_mul hP hs2 (abs_nonneg _) (by positivity)
    _ = 6/s^3 := by field_simp; ring

/-- |H| <= beta e^(-3 alpha_0)/sigma für H = -beta e^(-3 alpha) P_alpha, alpha >= alpha_0. -/
theorem hubble_bound (b s a a0 P : ℝ) (hb : 0 < b) (hP : |P| ≤ 1/s) (ha : a0 ≤ a) :
    |-b*Real.exp (-3*a)*P| ≤ b*Real.exp (-3*a0)/s := by
  have he : Real.exp (-3*a) ≤ Real.exp (-3*a0) := Real.exp_le_exp.2 (by linarith)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
  calc b*Real.exp (-3*a)*|P| ≤ b*Real.exp (-3*a0)*(1/s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he hb.le) hP (abs_nonneg _) (by positivity)
    _ = b*Real.exp (-3*a0)/s := by ring

/-- |Hdot| <= beta^2 e^(-6 alpha_0)(6/sigma^3 + 3/sigma^2) für Hdot = -3H^2 + beta^2 e^(-6 alpha) Q_alpha. -/
theorem hdot_bound (b s a a0 P Q : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hP : |P| ≤ 1/s) (hQ : |Q| ≤ 6/s^3) (ha : a0 ≤ a) :
    |-3*(-b*Real.exp (-3*a)*P)^2+b^2*Real.exp (-3*a)^2*Q| ≤
      b^2*Real.exp (-3*a0)^2*(6/s^3+3/s^2) := by
  have hH := hubble_bound b s a a0 P hb hP ha
  have he : Real.exp (-3*a) ≤ Real.exp (-3*a0) := Real.exp_le_exp.2 (by linarith)
  have he2 : Real.exp (-3*a)^2 ≤ Real.exp (-3*a0)^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le he 2
  have hH2 : (-b*Real.exp (-3*a)*P)^2 ≤ (b*Real.exp (-3*a0)/s)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  calc _ ≤ |-3*(-b*Real.exp (-3*a)*P)^2| + |b^2*Real.exp (-3*a)^2*Q| := abs_add_le _ _
    _ = 3*(-b*Real.exp (-3*a)*P)^2+b^2*Real.exp (-3*a)^2*|Q| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < b^2),
          abs_of_nonneg (sq_nonneg (Real.exp (-3*a))), abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 3),
          abs_of_nonneg (sq_nonneg _)]
    _ ≤ 3*(b*Real.exp (-3*a0)/s)^2+b^2*Real.exp (-3*a0)^2*(6/s^3) := by
        apply add_le_add
        · linarith
        · exact mul_le_mul (mul_le_mul_of_nonneg_left he2 (by positivity)) hQ (abs_nonneg _)
            (by positivity)
    _ = b^2*Real.exp (-3*a0)^2*(6/s^3+3/s^2) := by field_simp; ring

/-- Beschränkte Krümmungsinvarianten R = 6(Hdot + 2H^2) und K = 12((Hdot+H^2)^2 + H^4). -/
theorem curvature_bounds (H Hd h0 d0 : ℝ) (hH : |H| ≤ h0) (hD : |Hd| ≤ d0) :
    |6*(Hd+2*H^2)| ≤ 6*(d0+2*h0^2) ∧
      0 ≤ 12*((Hd+H^2)^2+H^4) ∧ 12*((Hd+H^2)^2+H^4) ≤ 12*((d0+h0^2)^2+h0^4) := by
  have hh0 : 0 ≤ h0 := le_trans (abs_nonneg _) hH
  have hH2 : H^2 ≤ h0^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  have hH4 : H^4 ≤ h0^4 := by
    rw [show H^4=(H^2)^2 by ring, show h0^4=(h0^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hH2 2
  have hs : |Hd+H^2| ≤ d0+h0^2 := by
    calc _ ≤ |Hd| + |H^2| := abs_add_le _ _
      _ ≤ d0+h0^2 := by rw [abs_of_nonneg (sq_nonneg H)]; linarith
  refine ⟨?_, by positivity, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc _ ≤ |Hd| + |2*H^2| := abs_add_le _ _
      _ ≤ d0+2*h0^2 := by
        rw [abs_of_nonneg (show (0:ℝ) ≤ 2*H^2 by positivity)]
        linarith [le_abs_self Hd]
  · have hs2 : (Hd+H^2)^2 ≤ (d0+h0^2)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith

/-- Am Bounce (H = 0): R = 6 Hdot und K = 12 Hdot^2. -/
theorem bounce_curvature (Hd : ℝ) :
    6*(Hd+2*(0:ℝ)^2)=6*Hd ∧ 12*((Hd+(0:ℝ)^2)^2+(0:ℝ)^4)=12*Hd^2 := by
  constructor <;> ring

/-- Eigenzeitrate dt/dphi = e^(3 alpha)/(beta P_phi), positiv nach unten beschränkt. -/
theorem proper_time_rate (b s a a0 P : ℝ) (hb : 0 < b) (hs : 0 < s) (hP0 : 0 < P)
    (hP : P ≤ 2/s) (ha : a0 ≤ a) :
    1/(b*Real.exp (-3*a)*P)=Real.exp (3*a)/(b*P) ∧
      s*Real.exp (3*a0)/(2*b) ≤ Real.exp (3*a)/(b*P) := by
  have hE : 0 < Real.exp (3*a) := Real.exp_pos _
  constructor
  · rw [show Real.exp (-3*a)=(Real.exp (3*a))⁻¹ by rw [← Real.exp_neg]; ring_nf]
    field_simp
  · have he0 : Real.exp (3*a0) ≤ Real.exp (3*a) := Real.exp_le_exp.2 (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsP : s*P ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hP hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left he0 (by positivity : (0:ℝ) ≤ b*s*P),
      mul_le_mul_of_nonneg_left hsP (by positivity : (0:ℝ) ≤ b*Real.exp (3*a))]

/-- Eine Funktion mit Ableitung >= k > 0 ist in beide Richtungen unbeschränkt. -/
theorem unbounded_of_deriv_ge (T T' : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hT : ∀ x, HasDerivAt T (T' x) x) (hge : ∀ x, k ≤ T' x) :
    Tendsto T atTop atTop ∧ Tendsto T atBot atBot := by
  have hcont : Continuous T := continuous_iff_continuousAt.2 fun x => (hT x).continuousAt
  have hdiff : DifferentiableOn ℝ T (interior Set.univ) :=
    fun x _ => (hT x).differentiableAt.differentiableWithinAt
  have hmv : ∀ x y, x ≤ y → k*(y-x) ≤ T y-T x := by
    intro x y hxy
    apply Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hcont.continuousOn hdiff
    · intro z _; rw [(hT z).deriv]; exact hge z
    · exact Set.mem_univ _
    · exact Set.mem_univ _
    · exact hxy
  constructor
  · have hlin : Tendsto (fun x => T 0+k*x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hk tendsto_id)
    apply tendsto_atTop_mono' _ _ hlin
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := hmv 0 x hx
    linarith
  · have hlin : Tendsto (fun x => T 0+k*x) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (Tendsto.const_mul_atBot hk tendsto_id)
    apply tendsto_atBot_mono' _ _ hlin
    filter_upwards [eventually_le_atBot 0] with x hx
    have := hmv x 0 hx
    linarith

/-- Zeitartige Geodäten: d tau/dt = (1 + P^2/a^2)^(-1/2) ist für a >= a_min > 0 positiv nach unten beschränkt. -/
theorem timelike_rate_lower (P a amin : ℝ) (hmin : 0 < amin) (ha : amin ≤ a) :
    0 < 1/Real.sqrt (1+P^2/amin^2) ∧
      1/Real.sqrt (1+P^2/amin^2) ≤ 1/Real.sqrt (1+P^2/a^2) := by
  have ha0 : 0 < a := lt_of_lt_of_le hmin ha
  constructor
  · have : 0 < Real.sqrt (1+P^2/amin^2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  · apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    have : P^2/a^2 ≤ P^2/amin^2 :=
      div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (pow_le_pow_left₀ hmin.le ha 2)
    linarith

/-- Stromfunktion bei sigma = 1 (wie in Bounce/Interferenz/Stromkurve). -/
def G (s x : ℝ) := x/(2*s*(s^2+x^2))+Real.arctan (x/s)/(2*s^2)
def D (s a p : ℝ) := (s^2+(p+a)^2)*(s^2+(p-a)^2)
def F (s a p : ℝ) := G s (p+a)-G s (p-a)+2*s*a/D s a p

/-- Beispiel sigma = beta = 1, alpha_0 = 1/2: c = 26/25 + arctan(1/2) < pi/2. -/
theorem example_height : F 1 (1/2) 0=26/25+Real.arctan (1/2) := by
  unfold F G D
  rw [show (0:ℝ)-1/2= -(1/2) by ring, show (-(1/2:ℝ))/1= -(1/2) by ring, Real.arctan_neg]
  norm_num
  ring

theorem arctan_half_lt : Real.arctan (1/2) < 1/2 := by
  have h0 : 0 < Real.arctan (1/2) := Real.arctan_pos.2 (by norm_num)
  have h1 := Real.lt_tan h0 (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan] at h1

theorem example_height_lt : F 1 (1/2) 0 < Real.pi/2 := by
  rw [example_height]
  have := arctan_half_lt
  have := Real.pi_gt_d2
  linarith

theorem arctan_two_gt : 26/25 < Real.arctan 2 := by
  have h := Real.arctan_inv_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [show (1/2:ℝ)⁻¹=2 by norm_num] at h
  rw [h]
  have := arctan_half_lt
  have := Real.pi_gt_d2
  linarith

/-- Bounce-Werte: Hdot_0 = (96/125) e^(-3), R_0, K_0, rho_F0 für sigma = beta = 1, alpha_0 = 1/2. -/
theorem example_bounce_values :
    4*1^2*(1/2:ℝ)*(1^2-(1/2)^2)*Real.exp (-6*(1/2))/(1^2+(1/2)^2)^3=96/125*Real.exp (-3) ∧
      6*(96/125*Real.exp (-3))=576/125*Real.exp (-3) ∧
      12*(96/125*Real.exp (-3))^2=12*(96/125)^2*Real.exp (-6) ∧
      (1*Real.exp (-3*(1/2))*((1^2-(1/2)^2)/(1*(1^2+(1/2)^2))))^2/(2*1)=9/50*Real.exp (-3) := by
  refine ⟨?_, by ring, ?_, ?_⟩
  · rw [show (-6:ℝ)*(1/2)=-3 by norm_num]; ring
  · rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
  · rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; norm_num; ring

theorem exp_neg_three_bounds : 0.049786 < Real.exp (-3) ∧ Real.exp (-3) < 0.049788 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 1^3=Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp (-3)=1/(Real.exp 1)^3 := by
    rw [h3, Real.exp_neg, one_div]
  rw [he]
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hp hp]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hp hp]

/-- Numerische Werte: Hdot_0 ~ 0,0382, R_0 ~ 0,2294, K_0 ~ 0,0175, rho_F0 ~ 0,00896, a_min ~ 1,6487. -/
theorem example_numerics :
    |96/125*Real.exp (-3)-0.0382| < 0.00005 ∧
      |576/125*Real.exp (-3)-0.2294| < 0.00005 ∧
      |12*(96/125*Real.exp (-3))^2-0.0175| < 0.00005 ∧
      |9/50*Real.exp (-3)-0.00896| < 0.000005 ∧
      |Real.exp (1/2)-1.6487| < 0.00005 := by
  obtain ⟨l, u⟩ := exp_neg_three_bounds
  have hpos : 0 < Real.exp (-3) := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> linarith
  · have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    have hsq : Real.exp (1/2)^2=Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : 0 < Real.exp (1/2) := Real.exp_pos _
    rw [abs_lt]; constructor <;> nlinarith

end
end BounceSchranken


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
