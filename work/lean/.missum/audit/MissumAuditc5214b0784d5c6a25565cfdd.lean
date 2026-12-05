import Lean
import Mathlib
/-
Beweis: Variablenwechsel, Legendre-Transformation und Feldgleichungen des reduzierten Modells
Kapitel: 11
Baut auf: GeometrieFeld/FLRW/UnifiedWard
Aussage: Für die reduzierte Lagrangefunktion mit positivem Lapse gelten die Impulsumrechnungen, die Legendre-Transformation ergibt den Hamiltonconstraint, die Laplace-Beltrami-Ordnung erzeugt keine ersten Ableitungen, und die Variation von L_Q nach Lapse, Geometrie und Feld liefert Friedmann-, Beschleunigungs- und Feldgleichung sowie am Bounce die Kompensation der Dichten und die Verletzung der Nullenergiebedingung.
-/



namespace ReduktionLegendre
noncomputable section

/-- Reduzierte klassische Lagrangefunktion; `ad`, `pd` sind die Zeitableitungen. -/
def lag (b N x ad pd : ℝ) : ℝ := Real.exp (3*x)/(2*b*N)*(-ad^2+pd^2)

/-- Lagrangefunktion mit Quantenpotential `Q` als Funktion der Geometrievariable. -/
def lagQ (b N x ad pd Q : ℝ) : ℝ := lag b N x ad pd - b*N*Real.exp (-3*x)*Q

/-- Feldimpuls nach Reskalierung: p_phi = p_Phi / sqrt beta. -/
theorem phi_momentum_rescale (b e N Pd : ℝ) (hb : 0 < b) (hN : N ≠ 0) :
    e*(Real.sqrt b*Pd)/(b*N)=(e*Pd/N)/Real.sqrt b := by
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq : Real.sqrt b^2=b := Real.sq_sqrt hb.le
  rw [← hsq]
  field_simp

/-- Wechsel auf den Skalenfaktor: alpha = log a hat die Ableitung adot / a. -/
theorem log_scale_derivative (a : ℝ → ℝ) (t ad : ℝ) (ha : 0 < a t)
    (hd : HasDerivAt a ad t) :
    HasDerivAt (fun s => Real.log (a s)) (ad/a t) t :=
  hd.log ha.ne'

/-- Geometrieimpuls in Skalenfaktorform und p_alpha = a p_a mit beta = kappa/6. -/
theorem alpha_momentum_scale (k N a ad : ℝ) (hk : k ≠ 0) (hN : N ≠ 0) (ha : 0 < a) :
    -(Real.exp (3*Real.log a))/((k/6)*N)*(ad/a)=-6*a^2*ad/(k*N) ∧
      -6*a^2*ad/(k*N)=a*(-6*a*ad/(k*N)) := by
  have he : Real.exp (3*Real.log a)=a^3 := by
    rw [show (3:ℝ)*Real.log a=Real.log (a^3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  constructor
  · rw [he]; field_simp
  · ring

/-- Impulse als partielle Ableitungen der Lagrangefunktion. -/
theorem momentum_alpha (b N x ad pd : ℝ) :
    HasDerivAt (fun y => lag b N x y pd) (-(Real.exp (3*x))/(b*N)*ad) ad := by
  have h := (((hasDerivAt_id ad).pow 2).neg.add_const (pd^2)).const_mul
    (Real.exp (3*x)/(2*b*N))
  convert h using 1
  · funext y; simp [lag]; ring
  · simp; ring

theorem momentum_phi (b N x ad pd : ℝ) :
    HasDerivAt (fun y => lag b N x ad y) (Real.exp (3*x)/(b*N)*pd) pd := by
  have h := (((hasDerivAt_id pd).pow 2).const_add (-ad^2)).const_mul
    (Real.exp (3*x)/(2*b*N))
  convert h using 1
  · funext y; simp [lag]
  · simp; ring

/-- Legendre-Transformation: H = N beta e^(-3 alpha) (-p_alpha^2 + p_phi^2)/2. -/
theorem legendre_hamiltonian (b N x ad pd : ℝ) (hb : b ≠ 0) (hN : N ≠ 0) :
    (-(Real.exp (3*x))/(b*N)*ad)*ad+(Real.exp (3*x)/(b*N)*pd)*pd-lag b N x ad pd=
      N*b*Real.exp (-3*x)*
        ((-(-(Real.exp (3*x))/(b*N)*ad)^2+(Real.exp (3*x)/(b*N)*pd)^2)/2) := by
  have he : Real.exp (-3*x)*Real.exp (3*x)=1 := by
    rw [← Real.exp_add]; simp
  have hE : Real.exp (3*x) ≠ 0 := (Real.exp_pos _).ne'
  dsimp [lag]
  field_simp
  linear_combination (-(ad^2*b*N*Real.exp (3*x)) + pd^2*b*N*Real.exp (3*x))*he

/-- Führung: aus den Impulsen folgen die Geschwindigkeiten. -/
theorem guidance_from_momenta (b N x ad pd Sa Sp : ℝ) (hb : b ≠ 0) (hN : N ≠ 0)
    (ha : -(Real.exp (3*x))/(b*N)*ad=Sa) (hp : Real.exp (3*x)/(b*N)*pd=Sp) :
    ad= -b*N*Real.exp (-3*x)*Sa ∧ pd=b*N*Real.exp (-3*x)*Sp := by
  have he : Real.exp (-3*x)*Real.exp (3*x)=1 := by
    rw [← Real.exp_add]; simp
  subst ha hp
  constructor
  · field_simp; linear_combination (-ad)*he
  · field_simp; linear_combination (-pd)*he

/-- Konfigurationsmetrik: sqrt|det M| M^{AB} = diag(-1,1). -/
theorem laplace_beltrami_coefficients (b E : ℝ) (hb : 0 < b) (hE : 0 < E) :
    Real.sqrt |(-E/b)*(E/b)|*(-(b/E))= -1 ∧ Real.sqrt |(-E/b)*(E/b)|*(b/E)=1 := by
  have h : Real.sqrt |(-E/b)*(E/b)|=E/b := by
    rw [show |(-E/b)*(E/b)|=(E/b)^2 by
      rw [show (-E/b)*(E/b)=-((E/b)^2) by ring, abs_neg, abs_of_nonneg (by positivity)]]
    exact Real.sqrt_sq (by positivity)
  rw [h]
  constructor <;> field_simp

/-- Divergenzform des Laplace-Beltrami-Operators: keine ersten Ableitungen,
    und -Delta/2 Psi = 0 ist äquivalent zu Psi_aa - Psi_pp = 0. -/
theorem laplace_beltrami_wdw (b E Paa Ppp : ℝ) (Pa : ℝ → ℝ) (Pp : ℝ → ℝ) (x y : ℝ)
    (hb : 0 < b) (hE : 0 < E)
    (ha : HasDerivAt Pa Paa x) (hp : HasDerivAt Pp Ppp y) :
    HasDerivAt (fun z => Real.sqrt |(-E/b)*(E/b)|*(-(b/E))*Pa z) (-Paa) x ∧
      HasDerivAt (fun z => Real.sqrt |(-E/b)*(E/b)|*(b/E)*Pp z) Ppp y ∧
      (-(b/E*(-Paa+Ppp))/2=0 ↔ Paa-Ppp=0) := by
  obtain ⟨h1, h2⟩ := laplace_beltrami_coefficients b E hb hE
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simpa using ha.const_mul (-1:ℝ)
  · rw [h2]; simpa using hp
  · have hbE : b/E ≠ 0 := by positivity
    constructor
    · intro h
      have : b/E*(-Paa+Ppp)=0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hbE
      · linarith
    · intro h
      have : -Paa+Ppp=0 := by linarith
      rw [this]; simp

/-- Variation nach dem Lapse bei N = 1. -/
theorem lapse_variation (b x ad pd Q : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun N => lagQ b N x ad pd Q)
      (-(Real.exp (3*x))/(2*b)*(-ad^2+pd^2)-b*Real.exp (-3*x)*Q) 1 := by
  have h1 : HasDerivAt (fun N : ℝ => Real.exp (3*x)/(2*b)*(-ad^2+pd^2)*N⁻¹)
      (Real.exp (3*x)/(2*b)*(-ad^2+pd^2)*(-(1:ℝ)^2⁻¹)) 1 :=
    (hasDerivAt_inv (one_ne_zero)).const_mul _
  have h2 := (hasDerivAt_id (1:ℝ)).const_mul (b*Real.exp (-3*x)*Q)
  convert h1.sub h2 using 1
  · funext N
    simp only [lagQ, lag, id]
    by_cases hN : N=0
    · subst hN; simp
    · field_simp
  · simp

/-- Lapse-Constraint gleich Friedmann-Gleichung H^2 = phidot^2 + 2 beta^2 e^(-6 alpha) Q. -/
theorem lapse_constraint_friedmann (b x ad pd Q : ℝ) (hb : b ≠ 0) :
    -(Real.exp (3*x))/(2*b)*(-ad^2+pd^2)-b*Real.exp (-3*x)*Q=0 ↔
      ad^2=pd^2+2*b^2*Real.exp (-3*x)^2*Q := by
  have he : Real.exp (-3*x)*Real.exp (3*x)=1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (3*x) := Real.exp_pos _
  constructor
  · intro h
    have h' := congrArg (fun z => z*(2*b*Real.exp (-3*x))) h
    simp only [zero_mul] at h'
    field_simp at h'
    linear_combination h'+(-(ad^2*Real.exp (-3*x))+pd^2*Real.exp (-3*x))*he
  · intro h
    have hEne : Real.exp (3*x) ≠ 0 := hE.ne'
    have hu : Real.exp (-3*x)=1/Real.exp (3*x) := by
      field_simp; linarith
    rw [hu] at h ⊢
    field_simp
    rw [h]
    field_simp
    ring

/-- Partielle Ableitung von L_Q nach der Geometrievariable bei N = 1. -/
theorem alpha_partial (b ad pd x Qa : ℝ) (Q : ℝ → ℝ) (hQ : HasDerivAt Q Qa x) :
    HasDerivAt (fun y => lagQ b 1 y ad pd (Q y))
      (3*Real.exp (3*x)/(2*b)*(-ad^2+pd^2)+3*b*Real.exp (-3*x)*Q x-b*Real.exp (-3*x)*Qa) x := by
  have h1 := (((hasDerivAt_id x).const_mul 3).exp).mul_const ((-ad^2+pd^2)/(2*b))
  have h2 := ((((hasDerivAt_id x).const_mul (-3)).exp).mul hQ).const_mul b
  convert h1.sub h2 using 1
  · funext y; simp [lagQ, lag]; ring
  · simp; ring

/-- Partielle Ableitung von L_Q nach dem Feld bei N = 1. -/
theorem phi_partial (b ad pd x y Qp : ℝ) (Q : ℝ → ℝ) (hQ : HasDerivAt Q Qp y) :
    HasDerivAt (fun z => lagQ b 1 x ad pd (Q z)) (-b*Real.exp (-3*x)*Qp) y := by
  have h := (hQ.const_mul (b*Real.exp (-3*x))).const_sub (lag b 1 x ad pd)
  convert h using 1
  · funext z; simp [lagQ]; ring
  · ring

/-- Zeitableitung des Geometrieimpulses -e^(3 alpha) alphadot / beta bei N = 1. -/
theorem alpha_momentum_time (b t ad add : ℝ) (al v : ℝ → ℝ)
    (hal : HasDerivAt al ad t) (hv : HasDerivAt v add t) (hva : v t=ad) :
    HasDerivAt (fun s => -(Real.exp (3*al s))/b*v s)
      (-(3*ad^2*Real.exp (3*al t)+Real.exp (3*al t)*add)/b) t := by
  have h := ((((hal.const_mul 3).exp).neg).div_const b).mul hv
  convert h using 1
  rw [hva]; ring

/-- Zeitableitung des Feldimpulses e^(3 alpha) phidot / beta bei N = 1. -/
theorem phi_momentum_time (b t ad pd pdd : ℝ) (al w : ℝ → ℝ)
    (hal : HasDerivAt al ad t) (hw : HasDerivAt w pdd t) (hwp : w t=pd) :
    HasDerivAt (fun s => Real.exp (3*al s)/b*w s)
      ((3*ad*Real.exp (3*al t)*pd+Real.exp (3*al t)*pdd)/b) t := by
  have h := ((((hal.const_mul 3).exp)).div_const b).mul hw
  convert h using 1
  rw [hwp]; ring

/-- Euler-Lagrange in der Geometrie plus Constraint ergibt Hdot + 3H^2 = beta^2 e^(-6 alpha) Q_alpha. -/
theorem acceleration_equation (b x ad pd add Q Qa : ℝ) (hb : b ≠ 0)
    (hc : ad^2=pd^2+2*b^2*Real.exp (-3*x)^2*Q)
    (hel : -(3*ad^2*Real.exp (3*x)+Real.exp (3*x)*add)/b=
      3*Real.exp (3*x)/(2*b)*(-ad^2+pd^2)+3*b*Real.exp (-3*x)*Q-b*Real.exp (-3*x)*Qa) :
    add+3*ad^2=b^2*Real.exp (-3*x)^2*Qa := by
  have he : Real.exp (-3*x)*Real.exp (3*x)=1 := by
    rw [← Real.exp_add]; simp
  field_simp at hel
  linear_combination (-(Real.exp (-3*x)))*hel/b^0+
    (3/2:ℝ)*hc+(-(3*b^2*Real.exp (-3*x)*Q)+b^2*Real.exp (-3*x)*Qa)*he
    -(3/2:ℝ)*(pd^2-ad^2)*0

/-- Euler-Lagrange im Feld ergibt phiddot + 3 H phidot = -beta^2 e^(-6 alpha) Q_phi. -/
theorem field_equation (b x ad pd pdd Qp : ℝ) (hb : b ≠ 0)
    (hel : (3*ad*Real.exp (3*x)*pd+Real.exp (3*x)*pdd)/b=-b*Real.exp (-3*x)*Qp) :
    pdd+3*ad*pd= -b^2*Real.exp (-3*x)^2*Qp := by
  have he : Real.exp (-3*x)*Real.exp (3*x)=1 := by
    rw [← Real.exp_add]; simp
  field_simp at hel
  linear_combination Real.exp (-3*x)*hel+(-(3*ad*pd)-pdd)*he+0*b

/-- Feld- und Quantendichte (wie in der Publikation). -/
def rhoF (b v : ℝ) := v^2/(2*b)
def rhoQ (b u q : ℝ) := b*u^2*q
def pressureQ (b u q qa : ℝ) := b*u^2*(q-qa/3)

/-- Am Bounce (H = 0) kompensieren sich Feld- und Quantendichte exakt. -/
theorem bounce_density_compensation (b u v q : ℝ) (hb : b ≠ 0)
    (hf : (0:ℝ)^2=v^2+2*b^2*u^2*q) :
    rhoQ b u q= -rhoF b v := by
  dsimp [rhoF, rhoQ]
  field_simp
  linear_combination (-b)*hf

/-- Nullenergiebedingung am Bounce: rho_tot + p_tot = -Hdot/(3 beta) < 0. -/
theorem bounce_null_energy_violation (b u v q qa hd : ℝ) (hb : 0 < b)
    (hf : v^2+2*b^2*u^2*q=0) (ha : hd=b^2*u^2*qa) (hpos : 0 < hd) :
    (rhoF b v+rhoQ b u q)+(rhoF b v+pressureQ b u q qa)= -hd/(3*b) ∧
      (rhoF b v+rhoQ b u q)+(rhoF b v+pressureQ b u q qa) < 0 := by
  have hb0 : b ≠ 0 := hb.ne'
  have heq : (rhoF b v+rhoQ b u q)+(rhoF b v+pressureQ b u q qa)= -hd/(3*b) := by
    dsimp [rhoF, rhoQ, pressureQ]
    rw [ha]
    field_simp
    linear_combination 3*hf
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 0 < hd/(3*b) := by positivity
  linarith

end
end ReduktionLegendre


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
