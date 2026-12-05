import Lean
import Mathlib
/-
Beweis: Koeffizientenvergleich der Gaußlösung in der Schrödingergleichung einer Mode
Kapitel: 4
Baut auf: Quantenfeld/QuantumFieldGaussian; Quantenfeld/QuantumFieldDynamics
Aussage: Für Psi = exp(L) mit L = -alpha y^2/2 + i(p y + theta) - log(2 pi sigma^2)/4, y = q - mu, alpha = 1/(2 sigma^2) - i b, b = sigma'/sigma und sigma größer 0 ist i Psi_t + Psi''/2 - omega^2 q^2 Psi/2 gleich Psi mal einem quadratischen Polynom R(y); R verschwindet für alle y genau dann, wenn mu' = p, p' = -omega^2 mu, theta' = (p^2 - omega^2 mu^2)/2 - 1/(4 sigma^2) und die Ermakov-Gleichung sigma'' + omega^2 sigma = 1/(4 sigma^3) gelten; dabei ist der quadratische Koeffizient die Riccati-Gleichung i alpha' = alpha^2 - omega^2, deren Imaginärteil eine Identität ist.
-/



namespace GaussKoeffizienten

open Complex

noncomputable section

/-- Komplexe Breite alpha = 1/(2 sigma^2) - i b. -/
def alpha (sig b : ℝ) : ℂ := ((1/(2*sig^2) : ℝ) : ℂ) - I*b

/-- Logarithmus des Gaußzustands an der Stelle q. -/
def logPsi (mu p theta sig b q : ℝ) : ℂ :=
  -alpha sig b*((q-mu : ℝ) : ℂ)^2/2 + I*((p*(q-mu)+theta : ℝ) : ℂ) -
    ((Real.log (2*Real.pi*sig^2)/4 : ℝ) : ℂ)

/-- Ableitung von exp(L) und zweite Ableitung: Psi'' = Psi (L'^2 + L''). -/
theorem exp_erste (L L1 : ℝ → ℂ) (q : ℝ) (h : HasDerivAt L (L1 q) q) :
    HasDerivAt (fun x => Complex.exp (L x)) (Complex.exp (L q) * L1 q) q := by
  convert h.cexp using 1

theorem exp_zweite (L L1 : ℝ → ℂ) (L2 : ℂ) (q : ℝ) (h : HasDerivAt L (L1 q) q)
    (h1 : HasDerivAt L1 L2 q) :
    HasDerivAt (fun x => Complex.exp (L x) * L1 x) (Complex.exp (L q) * ((L1 q)^2 + L2)) q := by
  convert (h.cexp).mul h1 using 1
  ring

/-- Erste Ortsableitung des Logarithmus. -/
theorem logPsi_ort (mu p theta sig b q : ℝ) :
    HasDerivAt (logPsi mu p theta sig b)
      (-alpha sig b*((q-mu : ℝ) : ℂ) + I*p) q := by
  have hy : HasDerivAt (fun x : ℝ => ((x-mu : ℝ) : ℂ)) 1 q := by
    simpa using ((hasDerivAt_id q).sub_const mu).ofReal_comp
  have hP : HasDerivAt (fun x : ℝ => ((p*(x-mu)+theta : ℝ) : ℂ)) p q := by
    have := ((((hasDerivAt_id q).sub_const mu).const_mul p).add_const theta).ofReal_comp
    simpa using this
  have h := (((hy.pow 2).const_mul (-alpha sig b)).div_const 2).add (hP.const_mul I)
  have h2 := h.sub_const ((Real.log (2*Real.pi*sig^2)/4 : ℝ) : ℂ)
  convert h2 using 1
  push_cast; ring

/-- Zweite Ortsableitung: L'' = -alpha. -/
theorem logPsi_ort_zwei (mu p sig b q : ℝ) :
    HasDerivAt (fun x : ℝ => -alpha sig b*((x-mu : ℝ) : ℂ) + I*p) (-alpha sig b) q := by
  have hy : HasDerivAt (fun x : ℝ => ((x-mu : ℝ) : ℂ)) 1 q := by
    simpa using ((hasDerivAt_id q).sub_const mu).ofReal_comp
  convert (hy.const_mul (-alpha sig b)).add_const (I*p) using 1
  ring

/-- Zeitableitung von alpha. -/
theorem alpha_zeit (sig b : ℝ → ℝ) (t sd bd : ℝ) (hs : sig t ≠ 0)
    (hsig : HasDerivAt sig sd t) (hb : HasDerivAt b bd t) :
    HasDerivAt (fun u => alpha (sig u) (b u)) (((-sd/(sig t)^3 : ℝ) : ℂ) - I*bd) t := by
  have hden : HasDerivAt (fun u => 2*(sig u)^2) (2*(2*sig t*sd)) t := by
    convert (hsig.pow 2).const_mul 2 using 1; ring
  have hne : 2*(sig t)^2 ≠ 0 := by positivity
  have hA := ((hasDerivAt_const t (1:ℝ)).div hden hne).ofReal_comp
  have hB := hb.ofReal_comp.const_mul I
  convert hA.sub hB using 1
  push_cast; field_simp; ring

/-- Zeitableitung des Logarithmus bei festem q. -/
theorem logPsi_zeit (mu p theta sig b : ℝ → ℝ) (t q md pd thd sd bd : ℝ) (hs : sig t ≠ 0)
    (hmu : HasDerivAt mu md t) (hp : HasDerivAt p pd t) (hth : HasDerivAt theta thd t)
    (hsig : HasDerivAt sig sd t) (hb : HasDerivAt b bd t) :
    HasDerivAt (fun u => logPsi (mu u) (p u) (theta u) (sig u) (b u) q)
      (-(((-sd/(sig t)^3 : ℝ) : ℂ) - I*bd)*((q-mu t : ℝ) : ℂ)^2/2 +
        alpha (sig t) (b t)*((q-mu t : ℝ) : ℂ)*md +
        I*((pd*(q-mu t) - p t*md + thd : ℝ) : ℂ) - ((sd/(2*sig t) : ℝ) : ℂ)) t := by
  have hy : HasDerivAt (fun u => ((q-mu u : ℝ) : ℂ)) ((-md : ℝ) : ℂ) t := by
    simpa using ((hasDerivAt_const t q).sub hmu).ofReal_comp
  have hP : HasDerivAt (fun u => ((p u*(q-mu u)+theta u : ℝ) : ℂ))
      ((pd*(q-mu t) - p t*md + thd : ℝ) : ℂ) t := by
    have := ((hp.mul ((hasDerivAt_const t q).sub hmu)).add hth).ofReal_comp
    convert this using 1
    simp only [Pi.sub_apply]
    push_cast; ring
  have hlogarg : HasDerivAt (fun u => 2*Real.pi*(sig u)^2) (2*Real.pi*(2*sig t*sd)) t := by
    convert (hsig.pow 2).const_mul (2*Real.pi) using 1; ring
  have hne : 2*Real.pi*(sig t)^2 ≠ 0 := by positivity
  have hlog := ((hlogarg.log hne).div_const 4).ofReal_comp
  have hal := alpha_zeit sig b t sd bd hs hsig hb
  have h := (((hal.neg.mul (hy.pow 2)).div_const 2).add (hP.const_mul I)).sub hlog
  convert h using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  push_cast; field_simp; ring

/-- Residuum R(y) = i L_t + (L'' + L'^2)/2 - omega^2 (mu + y)^2/2. -/
def residuum (omega mu md p pd thd sig sd b bd y : ℝ) : ℂ :=
  I*(-(((-sd/sig^3 : ℝ) : ℂ) - I*bd)*(y:ℂ)^2/2 + alpha sig b*(y:ℂ)*md +
      I*((pd*y - p*md + thd : ℝ) : ℂ) - ((sd/(2*sig) : ℝ) : ℂ)) +
    (-alpha sig b + (-alpha sig b*(y:ℂ) + I*p)^2)/2 - ((omega^2*(mu+y)^2/2 : ℝ) : ℂ)

/-- Der Schrödinger-Ausdruck des Gaußzustands ist Psi mal R(q - mu). -/
theorem schroedinger_faktor (omega mu md p pd thd theta sig sd b bd q : ℝ) :
    I*(Complex.exp (logPsi mu p theta sig b q)*
        (-(((-sd/sig^3 : ℝ) : ℂ) - I*bd)*((q-mu : ℝ) : ℂ)^2/2 +
          alpha sig b*((q-mu : ℝ) : ℂ)*md +
          I*((pd*(q-mu) - p*md + thd : ℝ) : ℂ) - ((sd/(2*sig) : ℝ) : ℂ))) +
      (Complex.exp (logPsi mu p theta sig b q)*
        ((-alpha sig b*((q-mu : ℝ) : ℂ) + I*p)^2 + -alpha sig b))/2 -
      ((omega^2*q^2/2 : ℝ) : ℂ)*Complex.exp (logPsi mu p theta sig b q) =
    Complex.exp (logPsi mu p theta sig b q) * residuum omega mu md p pd thd sig sd b bd (q-mu) := by
  unfold residuum
  have hq : mu + (q - mu) = q := by ring
  rw [hq]
  ring

/-- Schrödinger-Ausdruck aus den tatsächlichen Ableitungen: i Psi_t + Psi''/2 - omega^2 q^2 Psi/2
ist Psi mal R(q - mu). -/
theorem schroedinger_gauss (mu p theta sig b : ℝ → ℝ) (t q omega md pd thd sd bd : ℝ)
    (hs : sig t ≠ 0)
    (hmu : HasDerivAt mu md t) (hp : HasDerivAt p pd t) (hth : HasDerivAt theta thd t)
    (hsig : HasDerivAt sig sd t) (hb : HasDerivAt b bd t) :
    I*deriv (fun u => Complex.exp (logPsi (mu u) (p u) (theta u) (sig u) (b u) q)) t +
        deriv (fun x => deriv (fun z => Complex.exp (logPsi (mu t) (p t) (theta t) (sig t) (b t) z)) x) q/2 -
        ((omega^2*q^2/2 : ℝ) : ℂ)*Complex.exp (logPsi (mu t) (p t) (theta t) (sig t) (b t) q) =
      Complex.exp (logPsi (mu t) (p t) (theta t) (sig t) (b t) q) *
        residuum omega (mu t) md (p t) pd thd (sig t) sd (b t) bd (q - mu t) := by
  rw [((logPsi_zeit mu p theta sig b t q md pd thd sd bd hs hmu hp hth hsig hb).cexp).deriv]
  have hd : (fun x => deriv (fun z => Complex.exp (logPsi (mu t) (p t) (theta t) (sig t) (b t) z)) x) =
      fun x => Complex.exp (logPsi (mu t) (p t) (theta t) (sig t) (b t) x) *
        (-alpha (sig t) (b t)*((x-mu t : ℝ) : ℂ) + I*(p t)) := by
    funext x
    exact (exp_erste _ (fun z => -alpha (sig t) (b t)*((z-mu t : ℝ) : ℂ) + I*(p t)) x
      (logPsi_ort (mu t) (p t) (theta t) (sig t) (b t) x)).deriv
  rw [hd, (exp_zweite _ (fun z => -alpha (sig t) (b t)*((z-mu t : ℝ) : ℂ) + I*(p t)) _ q
      (logPsi_ort (mu t) (p t) (theta t) (sig t) (b t) q)
      (logPsi_ort_zwei (mu t) (p t) (sig t) (b t) q)).deriv]
  rw [← schroedinger_faktor omega (mu t) md (p t) pd thd (theta t) (sig t) sd (b t) bd q]
  ring

/-- Zerlegung von R in reelle und imaginäre Koeffizienten. -/
theorem residuum_koeffizienten (omega mu md p pd thd sig sd b bd y : ℝ) :
    residuum omega mu md p pd thd sig sd b bd y =
      (((p*md - thd - 1/(4*sig^2) - p^2/2 - omega^2*mu^2/2 : ℝ) : ℂ) +
          I*((-sd/(2*sig) + b/2 : ℝ) : ℂ)) +
        (((b*(md-p) - pd - omega^2*mu : ℝ) : ℂ) + I*(((md-p)/(2*sig^2) : ℝ) : ℂ))*(y:ℂ) +
        (((-bd/2 + (1/(4*sig^4) - b^2)/2 - omega^2/2 : ℝ) : ℂ) +
          I*((sd/(2*sig^3) - b/(2*sig^2) : ℝ) : ℂ))*(y:ℂ)^2 := by
  unfold residuum alpha
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Ein quadratisches Polynom verschwindet identisch genau dann, wenn seine Koeffizienten verschwinden. -/
theorem polynom_null (c0 c1 c2 : ℂ) :
    (∀ y : ℝ, c0 + c1*(y:ℂ) + c2*(y:ℂ)^2 = 0) ↔ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
  constructor
  · intro h
    have h0 : c0 = 0 := by simpa using h 0
    have h1 : c0 + c1 + c2 = 0 := by simpa using h 1
    have h2 : c0 - c1 + c2 = 0 := by
      have := h (-1)
      push_cast at this
      linear_combination this
    refine ⟨h0, ?_, ?_⟩
    · linear_combination h1/2 - h2/2
    · linear_combination h1/2 + h2/2 - h0
  · rintro ⟨h0, h1, h2⟩ y
    rw [h0, h1, h2]; ring

theorem komplex_null (a c : ℝ) : ((a : ℂ) + I*(c : ℂ) = 0) ↔ (a = 0 ∧ c = 0) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    exact ⟨hr, hi⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Koeffizientenvergleich: R verschwindet identisch genau dann, wenn die
Mittelpunkt-, Phasen- und Ermakov-Gleichungen gelten (b = sigma'/sigma,
b' = (sigma'' sigma - sigma'^2)/sigma^2). -/
theorem koeffizientenvergleich (omega mu md p pd thd sig sd sdd : ℝ) (hs : 0 < sig) :
    (∀ y : ℝ, residuum omega mu md p pd thd sig sd (sd/sig) ((sdd*sig - sd^2)/sig^2) y = 0) ↔
      (md = p ∧ pd = -omega^2*mu ∧ thd = (p^2 - omega^2*mu^2)/2 - 1/(4*sig^2) ∧
        sdd + omega^2*sig = 1/(4*sig^3)) := by
  have hs0 : sig ≠ 0 := ne_of_gt hs
  simp_rw [residuum_koeffizienten]
  rw [polynom_null, komplex_null, komplex_null, komplex_null]
  have hb0 : -sd/(2*sig) + sd/sig/2 = 0 := by field_simp; ring
  have hb2 : sd/(2*sig^3) - sd/sig/(2*sig^2) = 0 := by field_simp; ring
  constructor
  · rintro ⟨⟨ha0, _⟩, ⟨ha1, hb1⟩, ⟨ha2, _⟩⟩
    have hmd : md = p := by
      have : (md - p) = 0 := by
        field_simp at hb1; linarith
      linarith
    subst hmd
    refine ⟨rfl, by linarith, by linarith, ?_⟩
    field_simp at ha2
    field_simp
    linarith
  · rintro ⟨hmd, hpd, hth, herm⟩
    subst hmd
    refine ⟨⟨by rw [hth]; ring, hb0⟩, ⟨by rw [hpd]; ring, by simp⟩, ⟨?_, hb2⟩⟩
    have hsdd : sdd = 1/(4*sig^3) - omega^2*sig := by linarith
    rw [hsdd]
    field_simp
    ring

/-- Riccati-Form des quadratischen Koeffizienten: i alpha' = alpha^2 - omega^2,
mit alpha' = -sigma'/sigma^3 - i b'. Der Imaginärteil ist für b = sigma'/sigma
eine Identität; der Realteil ist b' = 1/(4 sigma^4) - omega^2 - b^2. -/
theorem riccati (omega sig sd bd : ℝ) (hs : sig ≠ 0) :
    (I*(((-sd/sig^3 : ℝ) : ℂ) - I*bd) = (alpha sig (sd/sig))^2 - (omega : ℂ)^2) ↔
      bd = 1/(4*sig^4) - omega^2 - (sd/sig)^2 := by
  have hrw : I*(((-sd/sig^3 : ℝ) : ℂ) - I*bd) - ((alpha sig (sd/sig))^2 - (omega : ℂ)^2) =
      ((bd - (1/(4*sig^4) - omega^2 - (sd/sig)^2) : ℝ) : ℂ) + I*((0 : ℝ) : ℂ) := by
    have hc : (sig : ℂ) ≠ 0 := by exact_mod_cast hs
    unfold alpha
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [← sub_eq_zero, hrw, komplex_null]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; exact ⟨by linarith, rfl⟩

end

end GaussKoeffizienten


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
