import Lean
import Mathlib
/-
Beweis: Expliziter Zeuge des nichtlokalen Vakuumdefekts
Kapitel: 14
Baut auf: Konsistenz/Lokal/VakuumQuantenpotential; Konsistenz/Lokal/LocalRenormalization
Aussage: Für L = 2 pi, N = 1, M = 1 + eps cos(kx), phi = cos(kx), Pi = 1, ganzzahliges k > 0 und K als Fouriermultiplikator mit Frequenzen m, omega_k, omega_2k ergeben die Raumintegrale D_phi[w]/V = eps k^2/2, Omega/V = eps omega (m - omega)/2 < 0 und die Gesamtklammer eps m (omega - m)/2; das Verhältnis ist m/(omega + m), und für m = 1 gilt r_1 = sqrt 2 - 1 und r_2 = (sqrt 5 - 1)/4.
-/



/-! Explicit one-direction witness on the circle of length `2 pi`. The other
two torus directions only contribute a common volume factor. The operator `K`
acts on the three Fourier modes `1, cos(kx), cos(2kx)` by multiplication with
`m, w, w2`; the product modes are contained for cutoff `K >= 2k`. -/
namespace VakuumDefektZeuge
noncomputable section
open Real intervalIntegral

/-- Trigonometric polynomial with modes `0, k, 2k`. -/
def tp (k c0 c1 c2 x : ℝ) : ℝ := c0 + c1 * cos (k * x) + c2 * cos (2 * k * x)

/-- Fourier multiplier `K` on the modes `0, k, 2k`. -/
def Kmode (m w w2 k c0 c1 c2 x : ℝ) : ℝ := c0 * m + c1 * w * cos (k * x) + c2 * w2 * cos (2 * k * x)

theorem cos_sq_double (k x : ℝ) : cos (k * x) ^ 2 = 1 / 2 + cos (2 * k * x) / 2 := by
  rw [cos_sq]
  ring_nf

theorem sin_sq_double (k x : ℝ) : sin (k * x) ^ 2 = 1 / 2 - cos (2 * k * x) / 2 := by
  rw [sin_sq, cos_sq_double]
  ring

/-- `M K phi` lies in the span of the three modes. -/
theorem lapse_times_field (ε w k x : ℝ) :
    (1 + ε * cos (k * x)) * (w * cos (k * x)) = tp k (ε * w / 2) w (ε * w / 2) x := by
  unfold tp
  have h := cos_sq_double k x
  linear_combination ε * w * h

/-- `K (N K phi)` for `N = 1`. -/
theorem K_N_K_phi (m w w2 k x : ℝ) : Kmode m w w2 k 0 w 0 x = w ^ 2 * cos (k * x) := by
  unfold Kmode
  ring

theorem phi_deriv (k x : ℝ) : HasDerivAt (fun y => cos (k * y)) (-(k * sin (k * x))) x := by
  have h := ((hasDerivAt_id x).const_mul k).cos
  exact h.congr_deriv (by simp only [id]; ring)

theorem lapse_deriv (ε k x : ℝ) :
    HasDerivAt (fun y => 1 + ε * cos (k * y)) (-(ε * k * sin (k * x))) x := by
  have h := ((phi_deriv k x).const_mul ε).const_add 1
  exact h.congr_deriv (by ring)

/-- Mean of an affine function of `cos(2kx)` over a full period. -/
theorem integral_affine (k : ℕ) (hk : 0 < k) (A B : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, (A + B * cos (2 * k * x)) = 2 * π * A := by
  have hk0 : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun y => A * y + B * sin (2 * k * y) / (2 * k))
        (A + B * cos (2 * k * x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_mul A).add
      ((((hasDerivAt_id x).const_mul (2 * (k : ℝ))).sin.const_mul B).div_const (2 * k))
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hint : IntervalIntegrable (fun x => A + B * cos (2 * k * x)) MeasureTheory.volume
      0 (2 * π) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : sin (2 * k * (2 * π)) = 0 := by
    rw [show 2 * (k : ℝ) * (2 * π) = ((4 * k : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  rw [hs]
  simp
  ring

/-- Volume integral of the diffeomorphism density `Pi phi' (N M' - M N')`. -/
theorem diffeo_integral (k : ℕ) (hk : 0 < k) (ε : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, (1 * (-(k * sin (k * x))) * (1 * (-(ε * k * sin (k * x))) -
      (1 + ε * cos (k * x)) * 0)) = π * (ε * k ^ 2) := by
  have hfun : (fun x : ℝ => 1 * (-(k * sin (k * x))) * (1 * (-(ε * k * sin (k * x))) -
      (1 + ε * cos (k * x)) * 0)) =
      fun x => ε * k ^ 2 / 2 + (-(ε * k ^ 2 / 2)) * cos (2 * k * x) := by
    funext x
    have h := sin_sq_double k x
    linear_combination ε * (k : ℝ) ^ 2 * h
  rw [hfun, integral_affine k hk]
  ring

/-- Volume integral of `Omega = Pi (N K(M K phi) - M K(N K phi))`. -/
theorem omega_integral (k : ℕ) (hk : 0 < k) (ε m w w2 : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, (1 * (1 * Kmode m w w2 k (ε * w / 2) w (ε * w / 2) x -
      (1 + ε * cos (k * x)) * Kmode m w w2 k 0 w 0 x)) = π * (ε * w * (m - w)) := by
  have hfun : (fun x : ℝ => 1 * (1 * Kmode m w w2 k (ε * w / 2) w (ε * w / 2) x -
      (1 + ε * cos (k * x)) * Kmode m w w2 k 0 w 0 x)) =
      fun x => ε * w * (m - w) / 2 + (ε * w * (w2 - w) / 2) * cos (2 * k * x) := by
    funext x
    unfold Kmode
    have h := cos_sq_double k x
    linear_combination (-(ε * w ^ 2)) * h
  rw [hfun, integral_affine k hk]
  ring

/-- Per volume: `D_phi[w]/V = eps k^2/2`, `Omega/V = eps w (m - w)/2`, and the
total bracket is `eps m (w - m)/2` when `w^2 = m^2 + k^2`. -/
theorem densities_per_volume (k ε m w : ℝ) (hw : w ^ 2 = m ^ 2 + k ^ 2) :
    π * (ε * k ^ 2) / (2 * π) = ε * k ^ 2 / 2 ∧
    π * (ε * w * (m - w)) / (2 * π) = ε * w * (m - w) / 2 ∧
    (π * (ε * k ^ 2) + π * (ε * w * (m - w))) / (2 * π) = ε * m * (w - m) / 2 := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
    linear_combination (-2 * ε) * hw

theorem omega_negative (ε m w : ℝ) (hε : 0 < ε) (hw : m < w) (hm : 0 < m) :
    ε * w * (m - w) / 2 < 0 := by
  have hw0 : 0 < w := lt_trans hm hw
  have : ε * w * (m - w) < 0 := mul_neg_of_pos_of_neg (mul_pos hε hw0) (by linarith)
  linarith

theorem total_positive (ε m w : ℝ) (hε : 0 < ε) (hw : m < w) (hm : 0 < m) :
    0 < ε * m * (w - m) / 2 := by
  have : 0 < ε * m * (w - m) := mul_pos (mul_pos hε hm) (by linarith)
  linarith

theorem frequency_gap (m k w : ℝ) (hk : k ≠ 0) (hw0 : 0 < w) (hm : 0 < m)
    (hw : w ^ 2 = m ^ 2 + k ^ 2) : m < w := by
  nlinarith [sq_pos_of_ne_zero hk]

/-- Ratio of the actual to the required classical bracket. -/
theorem bracket_ratio (k ε m w : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) (hm : 0 < m) (hw0 : 0 < w)
    (hw : w ^ 2 = m ^ 2 + k ^ 2) :
    (ε * m * (w - m) / 2) / (ε * k ^ 2 / 2) = m / (w + m) := by
  have hwm : w + m ≠ 0 := by linarith
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  field_simp
  linear_combination (1 + m) * hw

theorem ratio_one : (1 : ℝ) / (sqrt 2 + 1) = sqrt 2 - 1 := by
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : sqrt 2 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (-2) * h2

theorem ratio_two : (1 : ℝ) / (sqrt 5 + 1) = (sqrt 5 - 1) / 4 := by
  have h5 : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hpos : sqrt 5 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (-2) * h5

/-- Frequencies for `m = 1`: `omega_1 = sqrt 2`, `omega_2 = sqrt 5`. -/
theorem frequencies_mass_one : sqrt 2 ^ 2 = 1 ^ 2 + 1 ^ 2 ∧ sqrt 5 ^ 2 = 1 ^ 2 + 2 ^ 2 := by
  constructor
  · rw [sq_sqrt (by norm_num)]
    norm_num
  · rw [sq_sqrt (by norm_num)]
    norm_num

theorem ratio_one_value : 0.4142 < sqrt 2 - 1 ∧ sqrt 2 - 1 < 0.4143 := by
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 ≤ sqrt 2 := sqrt_nonneg 2
  constructor <;> nlinarith

theorem ratio_two_value : 0.3090 < (sqrt 5 - 1) / 4 ∧ (sqrt 5 - 1) / 4 < 0.3091 := by
  have h5 : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hpos : 0 ≤ sqrt 5 := sqrt_nonneg 5
  constructor <;> nlinarith

/-- The two required corrections differ: no common additive repair. -/
theorem ratios_differ : sqrt 2 - 1 ≠ (sqrt 5 - 1) / 4 := by
  have h1 := ratio_one_value
  have h2 := ratio_two_value
  intro h
  linarith [h1.1, h2.2]

end
end VakuumDefektZeuge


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
