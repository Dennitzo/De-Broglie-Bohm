import Lean
import Mathlib
/-
Beweis: Orthonormalität und Laplace-Eigenwerte der reellen Torusbasis
Kapitel: 4
Baut auf: Quantenfeld/Moden/Halbmenge
Aussage: Auf dem Torus (0, 2 pi]^3 mit V = (2 pi)^3 gilt für ganzzahlige Wellenvektoren das Integral von exp(i m x) gleich V für m = 0 und sonst 0; daraus sind e_0 = V^{-1/2}, e_{n,c} = sqrt(2/V) cos(n x) und e_{n,s} = sqrt(2/V) sin(n x) für n, n' aus der Halbmenge orthonormal, die Gradienten-Gram-Matrix ist |n|^2 delta (Integral grad e_a mal grad e_b = |k_b|^2 delta_ab), und es gilt -Laplace e = |n|^2 e entlang der drei Koordinatenrichtungen.
-/



namespace TorusOrthonormal

open MeasureTheory Complex

noncomputable section

/-- Gitterpunkte n in Z^3. -/
abbrev Gitter := Fin 3 → ℤ

/-- Lebesgue-Maß auf dem Fundamentalbereich (0, 2 pi]^3 des Torus. -/
def torusMass : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 (2*Real.pi)))

instance : IsFiniteMeasure torusMass := by unfold torusMass; infer_instance

/-- Phase n x. -/
def phase (n : Gitter) (x : Fin 3 → ℝ) : ℝ := ∑ j, (n j : ℝ) * x j

theorem phase_sub (n n' : Gitter) (x : Fin 3 → ℝ) :
    phase (n - n') x = phase n x - phase n' x := by
  simp [phase, sub_mul, Finset.sum_sub_distrib]

theorem phase_add (n n' : Gitter) (x : Fin 3 → ℝ) :
    phase (n + n') x = phase n x + phase n' x := by
  simp [phase, add_mul, Finset.sum_add_distrib]

theorem continuous_phase (n : Gitter) : Continuous (phase n) := by
  unfold phase; fun_prop

/-- Eindimensionales Grundintegral. -/
theorem eindim (k : ℤ) :
    ∫ t in Set.Ioc 0 (2*Real.pi), Complex.exp ((k:ℂ) * (t:ℂ) * I) =
      if k = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have hrw : (fun t : ℝ => Complex.exp ((k:ℂ) * (t:ℂ) * I)) =
        fun t : ℝ => Complex.exp (((k:ℂ) * I) * (t:ℂ)) := by
      funext t; ring_nf
    rw [hrw, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k:ℂ) * I * (2 * (Real.pi : ℂ))) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; ring
    simp [h1]

/-- Charakterintegral auf dem Torus. -/
theorem charakter (m : Gitter) :
    ∫ x, Complex.exp ((phase m x : ℂ) * I) ∂torusMass =
      if m = 0 then (((2*Real.pi)^3 : ℝ) : ℂ) else 0 := by
  have hrw : (fun x : Fin 3 → ℝ => Complex.exp ((phase m x : ℂ) * I)) =
      fun x => ∏ j, Complex.exp ((m j : ℂ) * (x j : ℂ) * I) := by
    funext x
    rw [← Complex.exp_sum]
    congr 1
    simp [phase, Finset.sum_mul]
  rw [hrw]
  unfold torusMass
  rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) => Complex.exp ((m j : ℂ) * (t : ℂ) * I))]
  simp_rw [eindim]
  split_ifs with hm
  · subst hm
    simp
  · have : ∃ j, m j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (funext hc)
    obtain ⟨j, hj⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

theorem integrable_exp (m : Gitter) :
    Integrable (fun x => Complex.exp ((phase m x : ℂ) * I)) torusMass := by
  apply Integrable.of_bound _ 1
  · filter_upwards with x
    rw [Complex.norm_exp_ofReal_mul_I]
  · have := continuous_phase m
    exact (by fun_prop : Continuous fun x => Complex.exp ((phase m x : ℂ) * I)).aestronglyMeasurable

theorem integrable_cos (m : Gitter) :
    Integrable (fun x => Real.cos (phase m x)) torusMass := by
  apply Integrable.of_bound _ 1
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · have := continuous_phase m
    exact (by fun_prop : Continuous fun x => Real.cos (phase m x)).aestronglyMeasurable

theorem integrable_sin (m : Gitter) :
    Integrable (fun x => Real.sin (phase m x)) torusMass := by
  apply Integrable.of_bound _ 1
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · have := continuous_phase m
    exact (by fun_prop : Continuous fun x => Real.sin (phase m x)).aestronglyMeasurable

/-- Kosinusintegral: V für m = 0, sonst 0. -/
theorem cos_integral (m : Gitter) :
    ∫ x, Real.cos (phase m x) ∂torusMass = if m = 0 then (2*Real.pi)^3 else 0 := by
  have h := integral_re (integrable_exp m)
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  rw [h, charakter]
  split_ifs
  · exact Complex.ofReal_re _
  · simp

/-- Sinusintegral verschwindet stets. -/
theorem sin_integral (m : Gitter) :
    ∫ x, Real.sin (phase m x) ∂torusMass = 0 := by
  have h := integral_im (integrable_exp m)
  simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at h
  rw [h, charakter]
  split_ifs
  · exact Complex.ofReal_im _
  · simp

/-- Erste nichtverschwindende Komponente positiv (Halbmenge). -/
def positiv (n : Gitter) : Prop :=
  0 < n 0 ∨ (n 0 = 0 ∧ (0 < n 1 ∨ (n 1 = 0 ∧ 0 < n 2)))

/-- Zwei Elemente der Halbmenge summieren nie zu null. -/
theorem halb_summe_ne_null (n n' : Gitter) (hn : positiv n) (hn' : positiv n') :
    n + n' ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.add_apply, Pi.zero_apply] at h0 h1 h2
  unfold positiv at hn hn'
  omega

theorem positiv_ne_null (n : Gitter) (hn : positiv n) : n ≠ 0 := by
  rintro rfl
  simp [positiv] at hn

/-- Volumen V = (2 pi)^3. -/
def V : ℝ := (2*Real.pi)^3

theorem V_pos : 0 < V := by unfold V; positivity

theorem cos_cos (n n' : Gitter) (hs : n + n' ≠ 0) :
    ∫ x, Real.cos (phase n x) * Real.cos (phase n' x) ∂torusMass =
      if n = n' then V/2 else 0 := by
  have hrw : (fun x => Real.cos (phase n x) * Real.cos (phase n' x)) =
      fun x => (1/2:ℝ) * Real.cos (phase (n - n') x) + (1/2:ℝ) * Real.cos (phase (n + n') x) := by
    funext x
    rw [phase_sub, phase_add, Real.cos_sub, Real.cos_add]; ring
  rw [hrw, integral_add ((integrable_cos _).const_mul _) ((integrable_cos _).const_mul _),
    integral_const_mul, integral_const_mul, cos_integral, cos_integral, if_neg hs]
  by_cases h : n = n'
  · subst h; simp [V]; ring
  · have : n - n' ≠ 0 := sub_ne_zero.mpr h
    simp [this, h]

theorem sin_sin (n n' : Gitter) (hs : n + n' ≠ 0) :
    ∫ x, Real.sin (phase n x) * Real.sin (phase n' x) ∂torusMass =
      if n = n' then V/2 else 0 := by
  have hrw : (fun x => Real.sin (phase n x) * Real.sin (phase n' x)) =
      fun x => (1/2:ℝ) * Real.cos (phase (n - n') x) - (1/2:ℝ) * Real.cos (phase (n + n') x) := by
    funext x
    rw [phase_sub, phase_add, Real.cos_sub, Real.cos_add]; ring
  rw [hrw, integral_sub ((integrable_cos _).const_mul _) ((integrable_cos _).const_mul _),
    integral_const_mul, integral_const_mul, cos_integral, cos_integral, if_neg hs]
  by_cases h : n = n'
  · subst h; simp [V]; ring
  · have : n - n' ≠ 0 := sub_ne_zero.mpr h
    simp [this, h]

theorem cos_sin (n n' : Gitter) :
    ∫ x, Real.cos (phase n x) * Real.sin (phase n' x) ∂torusMass = 0 := by
  have hrw : (fun x => Real.cos (phase n x) * Real.sin (phase n' x)) =
      fun x => (1/2:ℝ) * Real.sin (phase (n + n') x) - (1/2:ℝ) * Real.sin (phase (n - n') x) := by
    funext x
    rw [phase_sub, phase_add, Real.sin_sub, Real.sin_add]; ring
  rw [hrw, integral_sub ((integrable_sin _).const_mul _) ((integrable_sin _).const_mul _),
    integral_const_mul, integral_const_mul, sin_integral, sin_integral]
  ring

/-- Normierte Basisfunktionen. -/
def e0 (_x : Fin 3 → ℝ) : ℝ := 1/Real.sqrt V
def ec (n : Gitter) (x : Fin 3 → ℝ) : ℝ := Real.sqrt (2/V) * Real.cos (phase n x)
def es (n : Gitter) (x : Fin 3 → ℝ) : ℝ := Real.sqrt (2/V) * Real.sin (phase n x)

theorem sqrt_sq_2V : Real.sqrt (2/V) * Real.sqrt (2/V) = 2/V :=
  Real.mul_self_sqrt (by have := V_pos; positivity)

theorem norm_e0 : ∫ x, e0 x * e0 x ∂torusMass = 1 := by
  have hc := cos_integral 0
  simp only [phase, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    Real.cos_zero, if_true] at hc
  have hV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt (le_of_lt V_pos)
  have hrw : (fun x => e0 x * e0 x) = fun _ => (1/V) * (1:ℝ) := by
    funext x; unfold e0; rw [div_mul_div_comm, hV]; ring
  rw [hrw, integral_const_mul, hc]
  unfold V
  field_simp

theorem e0_ec (n : Gitter) (hn : positiv n) : ∫ x, e0 x * ec n x ∂torusMass = 0 := by
  have hrw : (fun x => e0 x * ec n x) =
      fun x => (1/Real.sqrt V * Real.sqrt (2/V)) * Real.cos (phase n x) := by
    funext x; unfold e0 ec; ring
  rw [hrw, integral_const_mul, cos_integral, if_neg (positiv_ne_null n hn), mul_zero]

theorem e0_es (n : Gitter) : ∫ x, e0 x * es n x ∂torusMass = 0 := by
  have hrw : (fun x => e0 x * es n x) =
      fun x => (1/Real.sqrt V * Real.sqrt (2/V)) * Real.sin (phase n x) := by
    funext x; unfold e0 es; ring
  rw [hrw, integral_const_mul, sin_integral, mul_zero]

theorem ec_ec (n n' : Gitter) (hn : positiv n) (hn' : positiv n') :
    ∫ x, ec n x * ec n' x ∂torusMass = if n = n' then 1 else 0 := by
  have hrw : (fun x => ec n x * ec n' x) =
      fun x => (Real.sqrt (2/V) * Real.sqrt (2/V)) * (Real.cos (phase n x) * Real.cos (phase n' x)) := by
    funext x; unfold ec; ring
  rw [hrw, integral_const_mul, cos_cos n n' (halb_summe_ne_null n n' hn hn'), sqrt_sq_2V]
  have := V_pos
  split_ifs
  · field_simp
  · simp

theorem es_es (n n' : Gitter) (hn : positiv n) (hn' : positiv n') :
    ∫ x, es n x * es n' x ∂torusMass = if n = n' then 1 else 0 := by
  have hrw : (fun x => es n x * es n' x) =
      fun x => (Real.sqrt (2/V) * Real.sqrt (2/V)) * (Real.sin (phase n x) * Real.sin (phase n' x)) := by
    funext x; unfold es; ring
  rw [hrw, integral_const_mul, sin_sin n n' (halb_summe_ne_null n n' hn hn'), sqrt_sq_2V]
  have := V_pos
  split_ifs
  · field_simp
  · simp

theorem ec_es (n n' : Gitter) : ∫ x, ec n x * es n' x ∂torusMass = 0 := by
  have hrw : (fun x => ec n x * es n' x) =
      fun x => (Real.sqrt (2/V) * Real.sqrt (2/V)) * (Real.cos (phase n x) * Real.sin (phase n' x)) := by
    funext x; unfold ec es; ring
  rw [hrw, integral_const_mul, cos_sin, mul_zero]

/-- Gradienten-Gram-Matrix der Kosinusmoden: grad e_{n,c} = -n sqrt(2/V) sin(n x),
also Summe_j Integral d_j e_{n,c} d_j e_{n',c} = |n|^2 delta_{n n'}. -/
theorem grad_cc (n n' : Gitter) (hn : positiv n) (hn' : positiv n') :
    ∑ j, ∫ x, (-(n j : ℝ)*es n x)*(-(n' j : ℝ)*es n' x) ∂torusMass =
      if n = n' then ∑ j, ((n j : ℝ))^2 else 0 := by
  have h : ∀ j, ∫ x, (-(n j : ℝ)*es n x)*(-(n' j : ℝ)*es n' x) ∂torusMass =
      ((n j : ℝ)*(n' j : ℝ))*∫ x, es n x*es n' x ∂torusMass := by
    intro j
    rw [← integral_const_mul]
    congr 1; funext x; ring
  simp_rw [h, es_es n n' hn hn']
  split_ifs with hnn
  · subst hnn; simp [pow_two]
  · simp

/-- Gradienten-Gram-Matrix der Sinusmoden: |n|^2 delta_{n n'}. -/
theorem grad_ss (n n' : Gitter) (hn : positiv n) (hn' : positiv n') :
    ∑ j, ∫ x, ((n j : ℝ)*ec n x)*((n' j : ℝ)*ec n' x) ∂torusMass =
      if n = n' then ∑ j, ((n j : ℝ))^2 else 0 := by
  have h : ∀ j, ∫ x, ((n j : ℝ)*ec n x)*((n' j : ℝ)*ec n' x) ∂torusMass =
      ((n j : ℝ)*(n' j : ℝ))*∫ x, ec n x*ec n' x ∂torusMass := by
    intro j
    rw [← integral_const_mul]
    congr 1; funext x; ring
  simp_rw [h, ec_ec n n' hn hn']
  split_ifs with hnn
  · subst hnn; simp [pow_two]
  · simp

/-- Gemischte Gradienten-Gram-Einträge verschwinden. -/
theorem grad_cs (n n' : Gitter) :
    ∑ j, ∫ x, (-(n j : ℝ)*es n x)*((n' j : ℝ)*ec n' x) ∂torusMass = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have h : (fun x => (-(n j : ℝ)*es n x)*((n' j : ℝ)*ec n' x)) =
      fun x => (-(n j : ℝ)*(n' j : ℝ))*(ec n' x*es n x) := by
    funext x; ring
  rw [h, integral_const_mul, ec_es, mul_zero]

/-- Phase entlang der Koordinatenlinie x + s e_j. -/
theorem phase_linie (n : Gitter) (x : Fin 3 → ℝ) (j : Fin 3) (s : ℝ) :
    phase n (x + Pi.single j s) = phase n x + (n j : ℝ) * s := by
  simp only [phase, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Zweite Ableitung von cos entlang der Linie j: -n_j^2 cos(n x). -/
theorem cos_linie_zweite (n : Gitter) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s => Real.cos (phase n (x + Pi.single j s)))
        (-(n j : ℝ) * Real.sin (phase n x)) 0 ∧
      HasDerivAt (fun s => -(n j : ℝ) * Real.sin (phase n (x + Pi.single j s)))
        (-(n j : ℝ)^2 * Real.cos (phase n x)) 0 := by
  simp_rw [phase_linie]
  have hl : HasDerivAt (fun s : ℝ => phase n x + (n j : ℝ) * s) (n j : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (n j : ℝ)).const_add (phase n x)
  constructor
  · convert hl.cos using 1; simp; ring
  · convert hl.sin.const_mul (-(n j : ℝ)) using 1; simp; ring

/-- Laplace-Eigenwert: Summe der zweiten Linienableitungen ist -|n|^2 cos(n x). -/
theorem laplace_cos (n : Gitter) (x : Fin 3 → ℝ) :
    ∑ j, (-(n j : ℝ)^2 * Real.cos (phase n x)) =
      -(∑ j, ((n j : ℝ))^2) * Real.cos (phase n x) := by
  rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]

theorem sin_linie_zweite (n : Gitter) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s => Real.sin (phase n (x + Pi.single j s)))
        ((n j : ℝ) * Real.cos (phase n x)) 0 ∧
      HasDerivAt (fun s => (n j : ℝ) * Real.cos (phase n (x + Pi.single j s)))
        (-(n j : ℝ)^2 * Real.sin (phase n x)) 0 := by
  simp_rw [phase_linie]
  have hl : HasDerivAt (fun s : ℝ => phase n x + (n j : ℝ) * s) (n j : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (n j : ℝ)).const_add (phase n x)
  constructor
  · convert hl.sin using 1; simp; ring
  · convert hl.cos.const_mul ((n j : ℝ)) using 1; simp; ring

end

end TorusOrthonormal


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
