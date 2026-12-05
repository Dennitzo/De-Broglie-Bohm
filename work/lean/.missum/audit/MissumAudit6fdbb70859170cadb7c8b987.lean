import Lean
import Mathlib
/-
Beweis: Führungsregel, stationäre Dichte und Quotiententransport im Potentialmodell
Kapitel: 8
Baut auf: GeometrieFeld/FLRW/PotentialPolar; GeometrieFeld/FLRW/PotentialConstraint; Basis/Gleichgewicht/Aequivarianz
Aussage: Mit β ≠ 0 hat die Führung q̇^A = NM^{AB}S_B die Komponenten α̇ = -βNe^{-3α}S_α und φ̇ = βNe^{-3α}S_φ, auf dem Graphen S_A = p_A mit p_α = -(e^{3α}/(βN))α̇_L ist sie die Legendre-Geschwindigkeit; der Fluss der Dichte μR^2 ist μR^2v^A = N𝒥^A, also ist μR^2 bei gemeinsamem Lapse eine stationäre Dichte, wenn ∂_A𝒥^A = 0; erfüllt eine Ensembledichte ρ = f·μR^2 (μR^2 > 0 zeitunabhängig) die Kontinuitätsgleichung, so gilt ∂_tf + v^A∂_Af = 0, f ist entlang jeder Bahn konstant, und zur Anfangszeit ist ∂_tρ = 0 genau dann, wenn 𝒥^A∂_Aϱ = 0 (N ≠ 0).
-/



/-!
Führungsregel und Äquivarianz einer gewählten Dichte (Abschnitt 8.2)

Partielle Ableitungen nach `α`, `φ` und nach der Zeit werden entlang der
Koordinatenlinien als Ableitungen von Funktionen einer Variablen genommen.
-/

namespace PotentialFuehrung

noncomputable section

/-- Maßdichte `μ = e^{3α}/β`. -/
def mu (β α : ℝ) : ℝ := Real.exp (3 * α) / β

/-- `M^{αα} = -βe^{-3α}`. -/
def Maa (β α : ℝ) : ℝ := -(β * Real.exp (-3 * α))

/-- `M^{φφ} = βe^{-3α}`. -/
def Mpp (β α : ℝ) : ℝ := β * Real.exp (-3 * α)

lemma exp_neg3 (α : ℝ) : Real.exp (-3 * α) = (Real.exp (3 * α))⁻¹ := by
  rw [← Real.exp_neg]
  ring_nf

theorem mu_Maa (β α : ℝ) (hβ : β ≠ 0) : mu β α * Maa β α = -1 := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  unfold mu Maa
  rw [exp_neg3]
  field_simp

theorem mu_Mpp (β α : ℝ) (hβ : β ≠ 0) : mu β α * Mpp β α = 1 := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  unfold mu Mpp
  rw [exp_neg3]
  field_simp

/-- **Komponenten der Führung.** `NM^{αα}S_α = -βNe^{-3α}S_α`, `NM^{φφ}S_φ = βNe^{-3α}S_φ`. -/
theorem guidance_components (β N α Sa Sp : ℝ) :
    N * Maa β α * Sa = -β * N * Real.exp (-3 * α) * Sa ∧
    N * Mpp β α * Sp = β * N * Real.exp (-3 * α) * Sp := by
  unfold Maa Mpp
  constructor <;> ring

/-- **Führung auf dem Graphen.** Ist `S_A = p_A` und gehören `p_α`, `p_φ` über die
Legendre-Relationen `p_α = -(e^{3α}/(βN))α̇_L`, `p_φ = (e^{3α}/(βN))φ̇_L` zu den
Geschwindigkeiten `α̇_L`, `φ̇_L`, so stimmt die Führungsgeschwindigkeit mit diesen überein. -/
theorem guidance_on_graph (β N α Sa Sp pa pp dαL dφL : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0)
    (hga : Sa = pa) (hgp : Sp = pp)
    (hpa : pa = -(Real.exp (3 * α) / (β * N)) * dαL)
    (hpp : pp = (Real.exp (3 * α) / (β * N)) * dφL) :
    N * Maa β α * Sa = dαL ∧ N * Mpp β α * Sp = dφL := by
  have h3 : Real.exp (3 * α) ≠ 0 := Real.exp_ne_zero _
  unfold Maa Mpp
  rw [hga, hgp, hpa, hpp, exp_neg3]
  constructor <;> field_simp

/-- **Fluss der Gleichgewichtsdichte.** `μR^2 · NM^{AB}S_B = N𝒥^A` komponentenweise,
mit `𝒥^α = -R^2S_α` und `𝒥^φ = R^2S_φ`. -/
theorem density_flux (β N α R Sa Sp : ℝ) (hβ : β ≠ 0) :
    mu β α * R ^ 2 * (N * Maa β α * Sa) = N * (-(R ^ 2 * Sa)) ∧
    mu β α * R ^ 2 * (N * Mpp β α * Sp) = N * (R ^ 2 * Sp) := by
  constructor
  · have h := mu_Maa β α hβ
    linear_combination N * R ^ 2 * Sa * h
  · have h := mu_Mpp β α hβ
    linear_combination N * R ^ 2 * Sp * h

/-- **Stationäre Dichte.** Sind `Wα`, `Wφ` die Flusskomponenten `μR^2v^A` entlang der
Koordinatenlinien und `Jα`, `Jφ` die Stromkomponenten, gilt `W = N·J` (gemeinsamer Lapse)
und `∂_A𝒥^A = 0`, so ist `∂_A(μR^2v^A) = 0`. -/
theorem stationary_density (N α φ dJa dJp : ℝ) (Wα Wφ Jα Jφ : ℝ → ℝ)
    (hWα : ∀ y, Wα y = N * Jα y) (hWφ : ∀ y, Wφ y = N * Jφ y)
    (hJα : HasDerivAt Jα dJa α) (hJφ : HasDerivAt Jφ dJp φ) (hdiv : dJa + dJp = 0) :
    ∃ dWa dWp, HasDerivAt Wα dWa α ∧ HasDerivAt Wφ dWp φ ∧ dWa + dWp = 0 := by
  refine ⟨N * dJa, N * dJp, ?_, ?_, ?_⟩
  · have h : Wα = fun y => N * Jα y := funext hWα
    rw [h]
    exact hJα.const_mul N
  · have h : Wφ = fun y => N * Jφ y := funext hWφ
    rw [h]
    exact hJφ.const_mul N
  · linear_combination N * hdiv

/-- **Quotiententransport.** Es sei `w = μR^2 > 0` zeitunabhängig, `ρ = f·w`. Entlang der
Zeitlinie habe `f` die Ableitung `ft`, entlang der Koordinatenlinien die Ableitungen `fa`,
`fp`; die Flusskomponenten `Wα = w v^α`, `Wφ = w v^φ` seien divergenzfrei. Gilt die
Kontinuitätsgleichung `∂_tρ + ∂_α(fWα) + ∂_φ(fWφ) = 0`, so ist `ft + v^αfa + v^φfp = 0`. -/
theorem quotient_transport (w va vp f0 ft fa fp dWa dWp dρt dρa dρp t0 α φ : ℝ)
    (fT fA fP Wα Wφ : ℝ → ℝ) (hw : 0 < w)
    (hT : HasDerivAt fT ft t0) (hA : HasDerivAt fA fa α) (hP : HasDerivAt fP fp φ)
    (h0T : fT t0 = f0) (h0A : fA α = f0) (h0P : fP φ = f0)
    (hWa : HasDerivAt Wα dWa α) (hWp : HasDerivAt Wφ dWp φ)
    (hWa0 : Wα α = w * va) (hWp0 : Wφ φ = w * vp) (hdivW : dWa + dWp = 0)
    (hρt : HasDerivAt (fun s => fT s * w) dρt t0)
    (hρa : HasDerivAt (fun y => fA y * Wα y) dρa α)
    (hρp : HasDerivAt (fun y => fP y * Wφ y) dρp φ)
    (hcont : dρt + dρa + dρp = 0) :
    ft + va * fa + vp * fp = 0 := by
  have e1 : dρt = ft * w := hρt.unique (hT.mul_const w)
  have e2 : dρa = fa * Wα α + fA α * dWa := hρa.unique (hA.mul hWa)
  have e3 : dρp = fp * Wφ φ + fP φ * dWp := hρp.unique (hP.mul hWp)
  rw [e1, e2, e3, hWa0, hWp0, h0A, h0P] at hcont
  have h : w * (ft + va * fa + vp * fp) = 0 := by
    linear_combination hcont - f0 * hdivW
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 hw.ne'
  · exact h1

/-- **Konstanz längs der Bahn.** Hat `f(t, α, φ)` die Fréchet-Ableitung `L s` und gilt
entlang der Bahn `(α(s), φ(s))` mit Geschwindigkeit `(vα s, vφ s)` die Transportgleichung
`∂_tf + v^α∂_αf + v^φ∂_φf = 0`, so ist `s ↦ f(s, α(s), φ(s))` konstant. -/
theorem constant_along_path (f : ℝ × ℝ × ℝ → ℝ) (L : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (qa qp va vp : ℝ → ℝ)
    (hqa : ∀ s, HasDerivAt qa (va s) s) (hqp : ∀ s, HasDerivAt qp (vp s) s)
    (hf : ∀ s, HasFDerivAt f (L s) (s, qa s, qp s))
    (htr : ∀ s, L s (1, 0, 0) + va s * L s (0, 1, 0) + vp s * L s (0, 0, 1) = 0)
    (s1 s2 : ℝ) :
    f (s1, qa s1, qp s1) = f (s2, qa s2, qp s2) := by
  have hd : ∀ s, HasDerivAt (fun r => f (r, qa r, qp r)) 0 s := by
    intro s
    have h := (hf s).comp_hasDerivAt s ((hasDerivAt_id s).prodMk ((hqa s).prodMk (hqp s)))
    convert h using 1
    have hv : ((1, va s, vp s) : ℝ × ℝ × ℝ) = ((1 : ℝ), (0 : ℝ), (0 : ℝ))
        + va s • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + vp s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    change 0 = L s (1, va s, vp s)
    rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, htr s]
  have hdiff : Differentiable ℝ (fun r => f (r, qa r, qp r)) := fun s => (hd s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) s1 s2

/-- **Anfangsstationarität.** Gilt die Transportgleichung `ft + v^αfa + v^φfp = 0` für den
Quotienten `ϱ = f`, ist `w = μR^2 > 0` und `w v^A = N𝒥^A` mit `N ≠ 0`, so ist
`∂_tρ = w·ft` genau dann null, wenn `𝒥^α∂_αϱ + 𝒥^φ∂_φϱ = 0`. -/
theorem initial_stationary_iff (w N va vp Ja Jp ft fa fp : ℝ) (hw : 0 < w) (hN : N ≠ 0)
    (htr : ft + va * fa + vp * fp = 0) (hfa : w * va = N * Ja) (hfp : w * vp = N * Jp) :
    w * ft = 0 ↔ Ja * fa + Jp * fp = 0 := by
  have key : w * ft = -N * (Ja * fa + Jp * fp) := by
    linear_combination w * htr - fa * hfa - fp * hfp
  rw [key]
  constructor
  · intro h
    have h' : N * (Ja * fa + Jp * fp) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hN
  · intro h
    rw [h, mul_zero]

/-- Der Quotient ist im Allgemeinen nicht stationär: Für `w = 1`, `N = 1`, `𝒥 = (1, 0)`
und `ϱ` mit `∂_αϱ = 1` ist `∂_tρ = -1 ≠ 0`. -/
theorem quotient_moves :
    ∃ ft : ℝ, ft + 1 * 1 + 0 * 0 = 0 ∧ (1 : ℝ) * ft ≠ 0 := by
  refine ⟨-1, by norm_num, by norm_num⟩

end

end PotentialFuehrung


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
