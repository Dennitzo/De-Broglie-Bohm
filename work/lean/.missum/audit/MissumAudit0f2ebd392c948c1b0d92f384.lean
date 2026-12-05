import Lean
import Mathlib
/-
Beweis: Reflexionssymmetrie der Fortsetzung und lokale Bounce-Umkehrstelle
Kapitel: 13
Baut auf: Bounce/Bahnfortsetzung/Bahninvariant; Bounce/Fortsetzung/DuhamelKern; Bounce/Fortsetzung/NeumannBanach; Bounce/UnifiedBounce
Aussage: Für sigma > 0 gilt f(-s) = conj f(s) und Psi_0(alpha,-phi) = conj Psi_0(alpha,phi), insbesondere für die Cauchy-Daten bei alpha = 0; das Dreiecksintegral erfüllt G(h)(alpha,-phi) = G(h o Spiegelung)(alpha,phi), sodass der Duhamel-Operator mit in phi geradem Potential P mit der Konjugationsspiegelung (Re u, Im u)(alpha,phi) -> (Re u, -Im u)(alpha,-phi) vertauscht; vertauscht ein linearer Operator T mit einer linearen Abbildung C und ist C Psi_0 = Psi_0, so sind alle Iterierten Psi_n = Psi_0 + lam T Psi_(n-1) und (bei stetigem C) ihr Grenzwert C-invariant; aus Psi(alpha,-phi) = conj Psi(alpha,phi) folgen d_phi Psi(alpha,-phi) = -conj d_phi Psi(alpha,phi), d_alpha Psi(alpha,-phi) = conj d_alpha Psi(alpha,phi), |Psi|^2 gerade, J^phi = hbar Im(conj Psi d_phi Psi) gerade und J^alpha = -hbar Im(conj Psi d_alpha Psi) ungerade in phi; dann ist F gerade, jede durch F(alpha_c(phi),phi) = c bei in alpha injektivem F bestimmte Bahn gerade, ihre Ableitung bei phi = 0 null, eine bei lam = 0 positive, in lam stetige zweite Ableitung bleibt für kleine |lam| positiv, und für alpha(t) = A(phi(t)) mit A'(0) = 0, phi(t_b) = 0 ist H = A'(phi) phi' bei t_b null mit H'(t_b) = A''(0) phi'(t_b)^2 > 0 für A''(0) > 0 und phi'(t_b) ungleich 0.
-/



open MeasureTheory Filter Topology Set Complex

namespace Reflexion

noncomputable section

/-! Konjugationssymmetrie des Ausgangszustands -/

def f (s x : ℝ) : ℂ := 1 / ((s : ℂ) - I * x)
def psi0 (s a p : ℝ) : ℂ := f s (p + a) + f s (p - a)

theorem f_reflect (s x : ℝ) : f s (-x) = (starRingEnd ℂ) (f s x) := by
  unfold f
  simp only [map_div₀, map_one, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I,
    ofReal_neg]
  ring_nf

theorem psi0_reflect (s a p : ℝ) : psi0 s a (-p) = (starRingEnd ℂ) (psi0 s a p) := by
  unfold psi0
  rw [map_add, ← f_reflect, ← f_reflect]
  have h1 : -p + a = -(p - a) := by ring
  have h2 : -p - a = -(p + a) := by ring
  rw [h1, h2]
  ring

/-- Cauchy-Daten bei alpha = 0: konjugationssymmetrisch, nicht reell. -/
theorem cauchy_reflect (s p : ℝ) : psi0 s 0 (-p) = (starRingEnd ℂ) (psi0 s 0 p) :=
  psi0_reflect s 0 p

/-! Duhamel-Operator und Spiegelung -/

def G (h : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ :=
  ∫ s in a..α, ∫ y in (φ - (α - s))..(φ + (α - s)), h s y

theorem G_reflect (h : ℝ → ℝ → ℝ) (a α φ : ℝ) :
    G h a α (-φ) = G (fun s y => h s (-y)) a α φ := by
  unfold G
  congr 1
  funext s
  rw [intervalIntegral.integral_comp_neg (fun y => h s y)]
  congr 1 <;> ring

theorem G_neg (h : ℝ → ℝ → ℝ) (a α φ : ℝ) :
    G (fun s y => -h s y) a α φ = -G h a α φ := by
  unfold G
  simp only [intervalIntegral.integral_neg]

/-- Duhamel-Operator T u = -(1/hbar^2) G(P u). -/
def T (ħ : ℝ) (P u : ℝ → ℝ → ℝ) (a α φ : ℝ) : ℝ := -(1 / ħ ^ 2) * G (fun s y => P s y * u s y) a α φ

/-- Realteil: T(u o Spiegelung)(alpha,phi) = (T u)(alpha,-phi) bei geradem P. -/
theorem T_reflect_re (ħ : ℝ) (P u : ℝ → ℝ → ℝ) (hP : ∀ s y, P s (-y) = P s y) (a α φ : ℝ) :
    T ħ P (fun s y => u s (-y)) a α φ = T ħ P u a α (-φ) := by
  unfold T
  rw [G_reflect]
  simp only [hP]

/-- Imaginärteil: T(-(v o Spiegelung))(alpha,phi) = -(T v)(alpha,-phi) bei geradem P. -/
theorem T_reflect_im (ħ : ℝ) (P v : ℝ → ℝ → ℝ) (hP : ∀ s y, P s (-y) = P s y) (a α φ : ℝ) :
    T ħ P (fun s y => -v s (-y)) a α φ = -T ħ P v a α (-φ) := by
  unfold T
  rw [G_reflect]
  simp only [hP]
  have : (fun s y => P s y * -v s (-y)) = fun s y => -(P s y * v s (-y)) := by
    funext s y
    ring
  rw [this, G_neg]
  ring

/-! Invarianz der Neumann-Iterierten und des Grenzwerts -/

theorem iterates_symmetric {V : Type*} [AddCommGroup V] [Module ℝ V] (C Tm : V →ₗ[ℝ] V)
    (hCT : ∀ v, C (Tm v) = Tm (C v)) (x0 : V) (hx0 : C x0 = x0) (l : ℝ) (Ψ : ℕ → V)
    (h0 : Ψ 0 = x0) (hs : ∀ n, Ψ (n + 1) = x0 + l • Tm (Ψ n)) : ∀ n, C (Ψ n) = Ψ n := by
  intro n
  induction n with
  | zero => rw [h0, hx0]
  | succ n ih => rw [hs n, map_add, map_smul, hCT, ih, hx0]

theorem limit_symmetric {V : Type*} [TopologicalSpace V] [T2Space V] (C : V → V)
    (hC : Continuous C) (Ψ : ℕ → V) (x : V) (hlim : Tendsto Ψ atTop (𝓝 x))
    (hinv : ∀ n, C (Ψ n) = Ψ n) : C x = x := by
  have h1 : Tendsto (fun n => C (Ψ n)) atTop (𝓝 (C x)) := (hC.tendsto x).comp hlim
  simp only [hinv] at h1
  exact tendsto_nhds_unique h1 hlim

/-! Folgerungen für Ableitungen und Ströme -/

theorem dphi_reflect (Ψ : ℝ → ℝ → ℂ) (Dp : ℝ → ℝ → ℂ)
    (hsym : ∀ a p, Ψ a (-p) = (starRingEnd ℂ) (Ψ a p))
    (hd : ∀ a p, HasDerivAt (fun q => Ψ a q) (Dp a p) p) (a p : ℝ) :
    Dp a (-p) = -(starRingEnd ℂ) (Dp a p) := by
  have h1 : HasDerivAt (fun q => Ψ a (-q)) ((-1 : ℝ) • Dp a (-p)) p :=
    (hd a (-p)).scomp p (hasDerivAt_neg p)
  have h2 : HasDerivAt (fun q => Ψ a (-q)) (star (Dp a p)) p := by
    have := (hd a p).star
    simp only [hsym]
    exact this
  have h3 := h1.unique h2
  have h4 : (-1 : ℝ) • Dp a (-p) = -Dp a (-p) := by simp
  rw [h4] at h3
  have : Dp a (-p) = -star (Dp a p) := by rw [← h3]; ring
  exact this

theorem dalpha_reflect (Ψ : ℝ → ℝ → ℂ) (Da : ℝ → ℝ → ℂ)
    (hsym : ∀ a p, Ψ a (-p) = (starRingEnd ℂ) (Ψ a p))
    (hd : ∀ a p, HasDerivAt (fun x => Ψ x p) (Da a p) a) (a p : ℝ) :
    Da a (-p) = (starRingEnd ℂ) (Da a p) := by
  have h1 := hd a (-p)
  have h2 : HasDerivAt (fun x => Ψ x (-p)) (star (Da a p)) a := by
    have := (hd a p).star
    simp only [hsym]
    exact this
  exact h1.unique h2

/-- |Psi|^2 gerade, J^phi gerade, J^alpha ungerade in phi. -/
theorem currents_parity (ħ : ℝ) (Ψ Ψm Dp Dpm Da Dam : ℂ) (hΨ : Ψm = (starRingEnd ℂ) Ψ)
    (hp : Dpm = -(starRingEnd ℂ) Dp) (ha : Dam = (starRingEnd ℂ) Da) :
    Complex.normSq Ψm = Complex.normSq Ψ ∧
      ħ * ((starRingEnd ℂ) Ψm * Dpm).im = ħ * ((starRingEnd ℂ) Ψ * Dp).im ∧
      -(ħ * ((starRingEnd ℂ) Ψm * Dam).im) = -(-(ħ * ((starRingEnd ℂ) Ψ * Da).im)) := by
  subst hΨ hp ha
  refine ⟨Complex.normSq_conj Ψ, ?_, ?_⟩
  · simp only [Complex.conj_conj, mul_im, neg_re, neg_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.conj_conj, mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- F(alpha,phi) = Integral_0^alpha J^phi(s,phi) ds ist gerade in phi. -/
theorem F_even (Jp : ℝ → ℝ → ℝ) (hJ : ∀ s p, Jp s (-p) = Jp s p) (a p : ℝ) :
    ∫ s in (0 : ℝ)..a, Jp s (-p) = ∫ s in (0 : ℝ)..a, Jp s p := by
  simp only [hJ]

/-- Bahnen gleicher Flussmarke sind gerade in phi. -/
theorem trajectory_even (F : ℝ → ℝ → ℝ) (αc : ℝ → ℝ) (c : ℝ)
    (hinj : ∀ p, Function.Injective (fun a => F a p)) (heven : ∀ a p, F a (-p) = F a p)
    (hlev : ∀ p, F (αc p) p = c) (p : ℝ) : αc (-p) = αc p := by
  apply hinj p
  show F (αc (-p)) p = F (αc p) p
  rw [← heven, hlev, hlev]

/-- Eine gerade differenzierbare Funktion hat bei 0 die Ableitung 0. -/
theorem even_deriv_zero (h : ℝ → ℝ) (d : ℝ) (hd : HasDerivAt h d 0) (he : ∀ x, h (-x) = h x) :
    d = 0 := by
  have h1 : HasDerivAt (fun x => h (-x)) (-d) 0 := by
    have hd' : HasDerivAt h d (-0) := by rw [neg_zero]; exact hd
    have := hd'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa using this
  have h2 : HasDerivAt (fun x => h (-x)) d 0 := by
    simp only [he]
    exact hd
  have := h1.unique h2
  linarith

/-- Nichtentartung bleibt erhalten: eine in lam stetige, bei 0 positive Größe ist nahe 0 positiv. -/
theorem nondegenerate_persists (κ : ℝ → ℝ) (hκ : ContinuousAt κ 0) (h0 : 0 < κ 0) :
    ∀ᶠ l in 𝓝 (0 : ℝ), 0 < κ l :=
  hκ.eventually (lt_mem_nhds h0)

/-- Bounce als Umkehrstelle: alpha = A o phi, H = A'(phi) phi', A'(0) = 0, phi(t_b) = 0:
H(t_b) = 0 und H'(t_b) = A''(0) phi'(t_b)^2 > 0. -/
theorem bounce_turning_point (A A1 ph v : ℝ → ℝ) (tb A2 w : ℝ)
    (hA : ∀ x, HasDerivAt A (A1 x) x) (hA1 : HasDerivAt A1 A2 0) (hA10 : A1 0 = 0)
    (hph : ∀ t, HasDerivAt ph (v t) t) (hv : HasDerivAt v w tb) (hb : ph tb = 0)
    (hA2 : 0 < A2) (hvb : v tb ≠ 0) :
    (∀ t, HasDerivAt (fun u => A (ph u)) (A1 (ph t) * v t) t) ∧
      A1 (ph tb) * v tb = 0 ∧
      HasDerivAt (fun u => A1 (ph u) * v u) (A2 * v tb ^ 2) tb ∧ 0 < A2 * v tb ^ 2 := by
  refine ⟨fun t => ?_, by rw [hb, hA10, zero_mul], ?_, by positivity⟩
  · have := (hA (ph t)).comp t (hph t)
    simpa [mul_comm] using this
  · have hA1' : HasDerivAt A1 A2 (ph tb) := by rw [hb]; exact hA1
    have h := (hA1'.comp tb (hph tb)).mul hv
    convert h using 1
    rw [Function.comp_apply, hb, hA10]
    ring

end

end Reflexion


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
