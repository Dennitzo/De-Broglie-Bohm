import Lean
import Mathlib
/-
Beweis: Exakter masseloser Dirac-Teststrom durch den Painlevé-Gullstrand-Horizont
Kapitel: 23
Baut auf: Relativistisch/Kausalitaet/KausalitaetUniversalitaet; Relativistisch/Dirac/MassiveCausality
Aussage: Für m > 0, v(r) = sqrt(2m/r) und g(r) = r - 2 sqrt(2mr) + 4m log(1 + sqrt(r/(2m))) gilt für r > 0 die Ableitung g'(r) = 1/(1 + v(r)), v(r) > 1 genau für 0 < r < 2m, g(2m) = m(4 log 2 - 2) und g(0) = 0; V = T + g(r) ist längs dr/dT = -1 - v konstant; für differenzierbares Profil P erfüllen q = P(T + g(r))/(1 + v(r)) und j = -P(T + g(r)) die Kontinuitätsgleichung d_T q + d_r j = 0; der Wellenzug mit V_0 überquert den Horizont r = 2m bei T = V_0 - m(4 log 2 - 2) und erreicht r = 0 bei T = V_0; für stetiges P mit Träger unterhalb b hat die überlebende Masse N(T) = Integral von T bis b über P die Ableitung -P(T).
-/



namespace PGHorizontStrom

open Real

noncomputable section

def v (m r : ℝ) : ℝ := Real.sqrt (2 * m / r)

def g (m r : ℝ) : ℝ := r - 2 * Real.sqrt (2 * m * r) + 4 * m * Real.log (1 + Real.sqrt (r / (2 * m)))

/-- Hilfsform mit s = sqrt(r/(2m)). -/
def gs (m r : ℝ) : ℝ :=
  r - 4 * m * Real.sqrt (r / (2 * m)) + 4 * m * Real.log (1 + Real.sqrt (r / (2 * m)))

theorem sqrt_prod (m r : ℝ) (hm : 0 < m) :
    Real.sqrt (2 * m * r) = 2 * m * Real.sqrt (r / (2 * m)) := by
  have h2m : 0 < 2 * m := by positivity
  have e : 2 * m * r = (2 * m) ^ 2 * (r / (2 * m)) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq h2m.le]

theorem g_eq (m r : ℝ) (hm : 0 < m) : g m r = gs m r := by
  unfold g gs
  rw [sqrt_prod m r hm]
  ring

theorem v_eq (m r : ℝ) (hm : 0 < m) (hr : 0 < r) : v m r = (Real.sqrt (r / (2 * m)))⁻¹ := by
  unfold v
  rw [← Real.sqrt_inv, inv_div]

theorem gs_hasDerivAt (m r : ℝ) (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (gs m) (Real.sqrt (r / (2 * m)) / (1 + Real.sqrt (r / (2 * m)))) r := by
  have hx : 0 < r / (2 * m) := by positivity
  have hs0 : 0 < Real.sqrt (r / (2 * m)) := Real.sqrt_pos.mpr hx
  have hq : HasDerivAt (fun y : ℝ => y / (2 * m)) (1 / (2 * m)) r := (hasDerivAt_id r).div_const _
  have hs := hq.sqrt hx.ne'
  have h1 : 0 < 1 + Real.sqrt (r / (2 * m)) := by positivity
  have hl := (hs.const_add 1).log h1.ne'
  have hall := ((hasDerivAt_id r).sub (hs.const_mul (4 * m))).add (hl.const_mul (4 * m))
  unfold gs
  convert hall using 1
  have hsq : Real.sqrt (r / (2 * m)) ^ 2 = r / (2 * m) := Real.sq_sqrt hx.le
  generalize Real.sqrt (r / (2 * m)) = s at hs0 hsq h1 ⊢
  have hm' := hm.ne'
  field_simp
  simp only [id]
  nlinarith [hsq]

/-- g'(r) = 1/(1 + v(r)). -/
theorem g_hasDerivAt (m r : ℝ) (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (g m) (1 / (1 + v m r)) r := by
  have hx : 0 < r / (2 * m) := by positivity
  have hs0 : 0 < Real.sqrt (r / (2 * m)) := Real.sqrt_pos.mpr hx
  have h := gs_hasDerivAt m r hm hr
  have hev : g m =ᶠ[nhds r] gs m :=
    Filter.Eventually.of_forall (fun y => g_eq m y hm)
  have h' := h.congr_of_eventuallyEq hev
  convert h' using 1
  rw [v_eq m r hm hr]
  field_simp

theorem v_gt_one_iff (m r : ℝ) (hm : 0 < m) (hr : 0 < r) : 1 < v m r ↔ r < 2 * m := by
  unfold v
  rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hr]

theorem g_horizon (m : ℝ) (hm : 0 < m) : g m (2 * m) = m * (4 * Real.log 2 - 2) := by
  rw [g_eq m _ hm]
  unfold gs
  have h1 : 2 * m / (2 * m) = 1 := div_self (by positivity)
  rw [h1, Real.sqrt_one]
  norm_num
  ring

theorem g_zero (m : ℝ) : g m 0 = 0 := by
  simp [g]

/-- Horizontdurchgang und Randankunft des Wellenzugs mit V = V_0. -/
theorem crossing_times (m V0 : ℝ) (hm : 0 < m) :
    (V0 - m * (4 * Real.log 2 - 2)) + g m (2 * m) = V0 ∧ V0 + g m 0 = V0 := by
  rw [g_horizon m hm, g_zero]
  constructor <;> ring

/-- V = T + g(r) ist längs dr/dT = -1 - v konstant. -/
theorem characteristic (m : ℝ) (rr : ℝ → ℝ) (T : ℝ) (hm : 0 < m) (hr : 0 < rr T)
    (hd : HasDerivAt rr (-1 - v m (rr T)) T) :
    HasDerivAt (fun u => u + g m (rr u)) 0 T := by
  have hv : 0 ≤ v m (rr T) := Real.sqrt_nonneg _
  have h := (hasDerivAt_id T).add ((g_hasDerivAt m (rr T) hm hr).comp T hd)
  convert h using 1
  simp only [id]
  field_simp
  ring

/-- Kontinuität d_T q + d_r j = 0 für q = P(V)/(1+v), j = -P(V). -/
theorem continuity (m T r dP : ℝ) (P : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r)
    (hP : HasDerivAt P dP (T + g m r)) :
    HasDerivAt (fun u => P (u + g m r) / (1 + v m r)) (dP / (1 + v m r)) T ∧
      HasDerivAt (fun y => -P (T + g m y)) (-(dP * (1 / (1 + v m r)))) r ∧
      dP / (1 + v m r) + -(dP * (1 / (1 + v m r))) = 0 := by
  have hv : 0 ≤ v m r := Real.sqrt_nonneg _
  have hT : HasDerivAt (fun u => u + g m r) 1 T := (hasDerivAt_id T).add_const _
  have h1 := (hP.comp T hT).div_const (1 + v m r)
  have hR : HasDerivAt (fun y => T + g m y) (1 / (1 + v m r)) r :=
    (g_hasDerivAt m r hm hr).const_add T
  have h2 := (hP.comp r hR).neg
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 1
    ring
  · exact h2
  · field_simp
    ring

/-- Überlebende Masse N(T) = Integral von T bis b über P hat die Ableitung -P(T). -/
theorem survival (P : ℝ → ℝ) (hP : Continuous P) (b T : ℝ) :
    HasDerivAt (fun u => ∫ x in u..b, P x) (-P T) T := by
  have h := (hP.integral_hasStrictDerivAt b T).hasDerivAt.neg
  convert h using 1
  funext u
  rw [intervalIntegral.integral_symm]

end

end PGHorizontStrom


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
