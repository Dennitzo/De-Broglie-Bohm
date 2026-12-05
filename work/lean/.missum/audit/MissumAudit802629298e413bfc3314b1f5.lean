import Lean
import Mathlib
/-
Beweis: Bounce-Ausschluss und vergangener Nullpunkt bei positiver Erwartungswertquelle
Kapitel: 15
Baut auf: GeometrieFeld/Quelle/GravitySource
Aussage: Für eine endliche Schar masseloser Moden mit Erwartungswertdichte ρ_i = (v_i^2 + W_iσ_i^2)/2 + δ_i und Druck p_i = v_i^2/2 - W_iσ_i^2/6 + δ_i, δ_i = 1/(8a^6σ_i^2), gilt ρ + 3p = 4ρ_kin mit ρ_kin = Σ(v_i^2/2 + δ_i) > 0; mit Λ = 0, c_G > 0, H^2 = c_Gρ und Ḣ = -(3c_G/2)(ρ + p) folgt ä/a = Ḣ + H^2 = -(c_G/2)(ρ + 3p) = -2c_Gρ_kin < 0 und H ungleich 0 (kein Bounce), und ein auf [t0 - T, t0] positiver, dort konkaver Skalenfaktor mit ȧ(t0) > 0 erfüllt T < a(t0)/ȧ(t0), erreicht also nach rückwärts in endlicher Zeit null.
-/



namespace ErwartungswertQuelle

open Finset

noncomputable section

/-- Quantenkorrektur der Modenenergie, δ = 1/(8a^6σ^2) mit M = a^3. -/
def delta (a sigma : ℝ) : ℝ := 1 / (8 * a ^ 6 * sigma ^ 2)

/-- Erwartungswertdichte einer Mode. -/
def rhoMode (a W sigma v : ℝ) : ℝ := (v ^ 2 + W * sigma ^ 2) / 2 + delta a sigma

/-- Erwartungswertdruck einer Mode. -/
def pMode (a W sigma v : ℝ) : ℝ := v ^ 2 / 2 - W * sigma ^ 2 / 6 + delta a sigma

/-- Kinetische Modendichte einschließlich der Quantenkorrektur. -/
def kinMode (a sigma v : ℝ) : ℝ := v ^ 2 / 2 + delta a sigma

theorem delta_pos (a sigma : ℝ) (ha : a ≠ 0) (hs : sigma ≠ 0) : 0 < delta a sigma := by
  unfold delta
  positivity

/-- Für eine masselose Mode hebt sich der Gradiententeil in ρ + 3p heraus. -/
theorem mode_rho_plus_three_p (a W sigma v : ℝ) :
    rhoMode a W sigma v + 3 * pMode a W sigma v = 4 * kinMode a sigma v := by
  unfold rhoMode pMode kinMode
  ring

/-- Summenform für eine endliche Modenschar. -/
theorem sum_rho_plus_three_p {ι : Type*} (s : Finset ι) (a : ℝ) (W sigma v : ι → ℝ) :
    (∑ i ∈ s, rhoMode a (W i) (sigma i) (v i)) + 3 * ∑ i ∈ s, pMode a (W i) (sigma i) (v i)
      = 4 * ∑ i ∈ s, kinMode a (sigma i) (v i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => mode_rho_plus_three_p a (W i) (sigma i) (v i))

theorem kin_sum_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ℝ) (sigma v : ι → ℝ)
    (ha : a ≠ 0) (hsig : ∀ i ∈ s, sigma i ≠ 0) :
    0 < ∑ i ∈ s, kinMode a (sigma i) (v i) := by
  apply sum_pos _ hs
  intro i hi
  have := delta_pos a (sigma i) ha (hsig i hi)
  unfold kinMode
  positivity

/-- Positive Gradientenenergie (W ≥ 0) und positive kinetische Dichte ergeben ρ > 0. -/
theorem rho_sum_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ℝ) (W sigma v : ι → ℝ)
    (ha : a ≠ 0) (hsig : ∀ i ∈ s, sigma i ≠ 0) (hW : ∀ i ∈ s, 0 ≤ W i) :
    0 < ∑ i ∈ s, rhoMode a (W i) (sigma i) (v i) := by
  apply sum_pos _ hs
  intro i hi
  have h1 := delta_pos a (sigma i) ha (hsig i hi)
  have h2 := hW i hi
  unfold rhoMode
  positivity

/-- Aus ȧ = Ha folgt ä = (Ḣ + H^2) a. -/
theorem accel_hasDerivAt (a H : ℝ → ℝ) (t Hd : ℝ) (ha : HasDerivAt a (H t * a t) t)
    (hH : HasDerivAt H Hd t) :
    HasDerivAt (fun u => H u * a u) ((Hd + H t ^ 2) * a t) t := by
  convert hH.mul ha using 1
  ring

/-- Raychaudhuri-Form bei Λ = 0: ä/a = Ḣ + H^2 = -(c/2)(ρ + 3p). -/
theorem accel_raychaudhuri (c H Hd rho p : ℝ) (hF : H ^ 2 = c * rho)
    (hR : Hd = -(3 * c / 2) * (rho + p)) :
    Hd + H ^ 2 = -(c / 2) * (rho + 3 * p) := by
  rw [hF, hR]
  ring

/-- Für die masselose Modenschar: ä/a = -2c ρ_kin < 0. -/
theorem accel_negative {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a c H Hd : ℝ)
    (W sigma v : ι → ℝ) (ha : a ≠ 0) (hsig : ∀ i ∈ s, sigma i ≠ 0) (hc : 0 < c)
    (hF : H ^ 2 = c * ∑ i ∈ s, rhoMode a (W i) (sigma i) (v i))
    (hR : Hd = -(3 * c / 2) * ((∑ i ∈ s, rhoMode a (W i) (sigma i) (v i)) +
      ∑ i ∈ s, pMode a (W i) (sigma i) (v i))) :
    Hd + H ^ 2 = -2 * c * ∑ i ∈ s, kinMode a (sigma i) (v i) ∧ Hd + H ^ 2 < 0 := by
  have h1 := accel_raychaudhuri c H Hd _ _ hF hR
  rw [sum_rho_plus_three_p] at h1
  have hk := kin_sum_pos s hs a sigma v ha hsig
  constructor
  · rw [h1]; ring
  · rw [h1]; nlinarith

/-- Kein Bounce: aus H^2 = cρ mit c, ρ > 0 folgt H ungleich 0, also ȧ = Ha ungleich 0
für a ungleich 0. -/
theorem no_bounce (a c H rho : ℝ) (ha : a ≠ 0) (hc : 0 < c) (hrho : 0 < rho)
    (hF : H ^ 2 = c * rho) : H ≠ 0 ∧ H * a ≠ 0 := by
  have hH : H ≠ 0 := by
    intro h
    rw [h] at hF
    nlinarith [mul_pos hc hrho]
  exact ⟨hH, mul_ne_zero hH ha⟩

/-- Konkavität nach rückwärts: Ist a auf [t0 - T, t0] positiv mit ä ≤ 0 und ȧ(t0) > 0,
so ist T < a(t0)/ȧ(t0). -/
theorem past_zero_bound (a a' a'' : ℝ → ℝ) (t0 T : ℝ) (hT : 0 ≤ T)
    (ha : ∀ t, HasDerivAt a (a' t) t) (ha' : ∀ t, HasDerivAt a' (a'' t) t)
    (hneg : ∀ t ∈ Set.Icc (t0 - T) t0, a'' t ≤ 0) (hpos : 0 < a (t0 - T))
    (hexp : 0 < a' t0) : T < a t0 / a' t0 := by
  have hanti : AntitoneOn a' (Set.Icc (t0 - T) t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (fun x hx => (ha' x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (ha' x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(ha' x).deriv]
      exact hneg x (interior_subset hx)
  have hmem : t0 ∈ Set.Icc (t0 - T) t0 := ⟨by linarith, le_refl _⟩
  have hgd : ∀ x, HasDerivAt (fun s => a s - a' t0 * s) (a' x - a' t0) x := by
    intro x
    convert (ha x).sub ((hasDerivAt_id x).const_mul (a' t0)) using 1
    simp
  have hmono : MonotoneOn (fun s => a s - a' t0 * s) (Set.Icc (t0 - T) t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (fun x _ => (hgd x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hgd x).deriv]
      have hxI := interior_subset hx
      have := hanti hxI hmem hxI.2
      linarith
  have hlo : t0 - T ∈ Set.Icc (t0 - T) t0 := ⟨le_refl _, by linarith⟩
  have h := hmono hlo hmem (by linarith)
  simp only at h
  rw [lt_div_iff₀ hexp]
  nlinarith

end

end ErwartungswertQuelle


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
