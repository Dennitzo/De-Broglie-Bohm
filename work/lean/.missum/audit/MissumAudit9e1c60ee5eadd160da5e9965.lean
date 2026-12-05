import Lean
import Mathlib
/-
Beweis: Globale affine Bahn, Jacobian, Produktkontinuität und Quantenpotential des Produktzustands
Kapitel: 4
Baut auf: Quantenfeld/QuantumFieldGaussian; Quantenfeld/QuantumFieldDynamics
Aussage: Erfüllt q auf ganz R die Führung q' = p + (sigma'/sigma)(q - mu) mit mu' = p und sigma größer 0, so gilt q(t) = mu(t) + (sigma(t)/sigma(0))(q(0) - mu(0)); die affine Flussabbildung hat die positive Jacobi-Determinante Produkt sigma_a(t)/sigma_a(0) und transportiert die Produktdichte, rho_K(F_t(q), t) det DF_t = rho_K(q, 0); erfüllt jeder Faktor seine Kontinuitätsgleichung, so erfüllt das Produkt die volle Kontinuitätsgleichung auf R^D; und das Quantenpotential der Produktamplitude ist die Summe der Modenbeiträge 1/(4 sigma_a^2) - (q_a - mu_a)^2/(8 sigma_a^4).
-/



namespace GaussProduktfluss

noncomputable section

/-- Globale Lösung der Führung aus der Konstanz der standardisierten Koordinate. -/
theorem globale_loesung (q mu sigma p sd : ℝ → ℝ)
    (hpos : ∀ t, 0 < sigma t)
    (hq : ∀ t, HasDerivAt q (p t + sd t/sigma t*(q t - mu t)) t)
    (hmu : ∀ t, HasDerivAt mu (p t) t)
    (hsig : ∀ t, HasDerivAt sigma (sd t) t) (t : ℝ) :
    q t = mu t + sigma t/sigma 0*(q 0 - mu 0) := by
  have hd : ∀ u, HasDerivAt (fun v => (q v - mu v)/sigma v) 0 u := by
    intro u
    have hs : sigma u ≠ 0 := ne_of_gt (hpos u)
    convert ((hq u).sub (hmu u)).div (hsig u) hs using 1
    simp only [Pi.sub_apply]
    field_simp; ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  have hs : sigma t ≠ 0 := ne_of_gt (hpos t)
  have hs0 : sigma 0 ≠ 0 := ne_of_gt (hpos 0)
  simp only at hc
  field_simp at hc
  field_simp
  linarith

/-- Jacobi-Determinante der diagonalen affinen Flussabbildung. -/
theorem jacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (sig sig0 : ι → ℝ)
    (hs : ∀ a, 0 < sig a) (hs0 : ∀ a, 0 < sig0 a) :
    (Matrix.diagonal (fun a => sig a/sig0 a)).det = ∏ a, sig a/sig0 a ∧
      0 < (Matrix.diagonal (fun a => sig a/sig0 a)).det := by
  rw [Matrix.det_diagonal]
  exact ⟨rfl, Finset.prod_pos (fun a _ => div_pos (hs a) (hs0 a))⟩

/-- Normierte Gaußdichte einer Mode. -/
def dichte (mu sig x : ℝ) : ℝ := 1/(Real.sqrt (2*Real.pi)*sig)*Real.exp (-(x-mu)^2/(2*sig^2))

/-- Einmodentransport unter der affinen Abbildung. -/
theorem mode_transport (mu mu0 sig sig0 x : ℝ) (hs : 0 < sig) (hs0 : 0 < sig0) :
    dichte mu sig (mu + sig/sig0*(x-mu0))*(sig/sig0) = dichte mu0 sig0 x := by
  unfold dichte
  have h1 : -(mu + sig/sig0*(x-mu0) - mu)^2/(2*sig^2) = -(x-mu0)^2/(2*sig0^2) := by
    field_simp; ring
  rw [h1]
  have hp : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- Äquivarianz der Produktdichte: rho_K(F_t q, t) det DF_t = rho_K(q, 0). -/
theorem produkt_transport {ι : Type*} [Fintype ι] (mu mu0 sig sig0 x : ι → ℝ)
    (hs : ∀ a, 0 < sig a) (hs0 : ∀ a, 0 < sig0 a) :
    (∏ a, dichte (mu a) (sig a) (mu a + sig a/sig0 a*(x a - mu0 a)))*(∏ a, sig a/sig0 a) =
      ∏ a, dichte (mu0 a) (sig0 a) (x a) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  exact mode_transport _ _ _ _ _ (hs a) (hs0 a)

/-- Produkt entlang der Koordinatenlinie a. -/
theorem produkt_linie {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ → ℝ)
    (q : ι → ℝ) (a : ι) (x : ℝ) :
    ∏ b, g b (Function.update q a x b) = g a x * ∏ b ∈ Finset.univ.erase a, g b (q b) := by
  have h : (fun b => g b (Function.update q a x b)) =
      Function.update (fun b => g b (q b)) a (g a x) := by
    funext b
    exact Function.apply_update (fun b => g b) q a x b
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]

/-- Ortsableitung des Produktflusses entlang a. -/
theorem fluss_linie {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ → ℝ) (v : ℝ → ℝ)
    (q : ι → ℝ) (a : ι) (J : ℝ) (hJ : HasDerivAt (fun x => g a x * v x) J (q a)) :
    HasDerivAt (fun x => (∏ b, g b (Function.update q a x b))*v x)
      (J*∏ b ∈ Finset.univ.erase a, g b (q b)) (q a) := by
  have h : (fun x => (∏ b, g b (Function.update q a x b))*v x) =
      fun x => (g a x * v x)*∏ b ∈ Finset.univ.erase a, g b (q b) := by
    funext x; rw [produkt_linie]; ring
  rw [h]
  exact hJ.mul_const _

/-- Kontinuität des Produkts: erfüllen die Faktoren f_a(t) = rho_a(q_a, t) ihre
Gleichung f_a' + J_a = 0 mit J_a = d/dq_a (rho_a v_a), so verschwindet
d/dt rho_K + Summe d/dq_a (rho_K v_a). -/
theorem produkt_kontinuitaet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (g : ι → ℝ → ℝ) (v : ι → ℝ → ℝ) (J : ι → ℝ)
    (q : ι → ℝ) (t : ℝ)
    (hf : ∀ a, HasDerivAt (f a) (f' a) t)
    (hfg : ∀ a, f a t = g a (q a))
    (hJ : ∀ a, HasDerivAt (fun x => g a x * v a x) (J a) (q a))
    (hkont : ∀ a, f' a + J a = 0) :
    ∃ rt : ℝ, ∃ rx : ι → ℝ,
      HasDerivAt (fun u => ∏ a, f a u) rt t ∧
      (∀ a, HasDerivAt (fun x => (∏ b, g b (Function.update q a x b))*v a x) (rx a) (q a)) ∧
      rt + ∑ a, rx a = 0 := by
  have ht := HasDerivAt.finsetProd (u := Finset.univ) (fun a _ => hf a)
  refine ⟨∑ a, (∏ j ∈ Finset.univ.erase a, f j t) • f' a,
    fun a => J a*∏ b ∈ Finset.univ.erase a, g b (q b), ?_,
    fun a => fluss_linie g (v a) q a (J a) (hJ a), ?_⟩
  · have hfun : (∏ a, f a) = fun u => ∏ a, f a u := by
      funext u; exact Finset.prod_apply u _ _
    rw [← hfun]; exact ht
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    have hp : ∏ j ∈ Finset.univ.erase a, f j t = ∏ b ∈ Finset.univ.erase a, g b (q b) :=
      Finset.prod_congr rfl (fun b _ => hfg b)
    rw [hp, smul_eq_mul]
    linear_combination (∏ b ∈ Finset.univ.erase a, g b (q b)) * hkont a

/-- Gaußamplitude einer Mode und ihre Ableitungen. -/
def amplitude (mu sig x : ℝ) : ℝ := Real.exp (-(x-mu)^2/(4*sig^2))

theorem amplitude_erste (mu sig x : ℝ) (hs : sig ≠ 0) :
    HasDerivAt (amplitude mu sig) (-(x-mu)/(2*sig^2)*amplitude mu sig x) x := by
  have h := ((((hasDerivAt_id x).sub_const mu).pow 2).neg.div_const (4*sig^2)).exp
  convert h using 1
  simp [amplitude]; field_simp; ring

theorem amplitude_zweite (mu sig x : ℝ) (hs : sig ≠ 0) :
    HasDerivAt (fun y => -(y-mu)/(2*sig^2)*amplitude mu sig y)
      (((x-mu)^2/(4*sig^4) - 1/(2*sig^2))*amplitude mu sig x) x := by
  have hl : HasDerivAt (fun y => -(y-mu)/(2*sig^2)) (-1/(2*sig^2)) x := by
    have := (((hasDerivAt_id x).sub_const mu).neg).div_const (2*sig^2)
    simpa using this
  convert hl.mul (amplitude_erste mu sig x hs) using 1
  field_simp; ring

/-- Quantenpotential der Produktamplitude als Summe der Modenbeiträge:
-(1/(2R)) Summe d_a^2 R = Summe (1/(4 sigma_a^2) - (q_a - mu_a)^2/(8 sigma_a^4)). -/
theorem produkt_quantenpotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu sig q : ι → ℝ) (hs : ∀ a, sig a ≠ 0) :
    (∀ a, HasDerivAt (fun x => ∏ b, amplitude (mu b) (sig b) (Function.update q a x b))
        ((-(q a - mu a)/(2*(sig a)^2))*∏ b, amplitude (mu b) (sig b) (q b)) (q a) ∧
      HasDerivAt (fun x => (-(x - mu a)/(2*(sig a)^2)*amplitude (mu a) (sig a) x)*
          ∏ b ∈ Finset.univ.erase a, amplitude (mu b) (sig b) (q b))
        ((((q a - mu a)^2/(4*(sig a)^4) - 1/(2*(sig a)^2)))*∏ b, amplitude (mu b) (sig b) (q b))
        (q a)) ∧
    -(1/(2*∏ b, amplitude (mu b) (sig b) (q b)))*
        ∑ a, (((q a - mu a)^2/(4*(sig a)^4) - 1/(2*(sig a)^2)))*∏ b, amplitude (mu b) (sig b) (q b) =
      ∑ a, (1/(4*(sig a)^2) - (q a - mu a)^2/(8*(sig a)^4)) := by
  have hR : 0 < ∏ b, amplitude (mu b) (sig b) (q b) :=
    Finset.prod_pos (fun b _ => Real.exp_pos _)
  have hsplit : ∀ a, ∏ b, amplitude (mu b) (sig b) (q b) =
      amplitude (mu a) (sig a) (q a) * ∏ b ∈ Finset.univ.erase a, amplitude (mu b) (sig b) (q b) := by
    intro a
    rw [mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  refine ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · have h : (fun x => ∏ b, amplitude (mu b) (sig b) (Function.update q a x b)) =
        fun x => amplitude (mu a) (sig a) x * ∏ b ∈ Finset.univ.erase a, amplitude (mu b) (sig b) (q b) := by
      funext x
      exact produkt_linie (fun b => amplitude (mu b) (sig b)) q a x
    rw [h, hsplit a]
    convert (amplitude_erste (mu a) (sig a) (q a) (hs a)).mul_const
      (∏ b ∈ Finset.univ.erase a, amplitude (mu b) (sig b) (q b)) using 1
    ring
  · rw [hsplit a]
    convert (amplitude_zweite (mu a) (sig a) (q a) (hs a)).mul_const
      (∏ b ∈ Finset.univ.erase a, amplitude (mu b) (sig b) (q b)) using 1
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have ha := hs a
    field_simp
    ring

end

end GaussProduktfluss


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
