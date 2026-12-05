import Lean
import Mathlib
/-
Beweis: Quantenpotential des regulierten Vakuums und lokaler Defekt
Kapitel: 14
Baut auf: Konsistenz/Lokal/LocalGaussian; Konsistenz/Lokal/LocalBracket
Aussage: Für einen endlichen Modenraum mit symmetrischem Operator K und Vakuumamplitude exp(-phi K phi/2) gilt Q_K[N] = c_K[N] - (1/2) sum N (K phi)^2, für konstanten Lapse V_K + Q_K[1] - E_0 = 0, die Feldableitung von Q_K[N] ist -K(N K phi), und die kanonische Klammer von H_Q zerfällt in den klassischen Anteil und Omega[N,M], das bei Pi = 0 oder konstanten Lapse-Funktionen verschwindet.
-/



/-! Finite-mode version of the vacuum quantum potential. Configurations are
vectors `phi : Fin n -> R`, the operator `K` is a symmetric real matrix, the
lapse acts diagonally. The continuum limit and the identification of the
classical part with `D_phi` are not part of this file. -/
namespace VakuumQuantenpotential
noncomputable section
open scoped BigOperators

variable {n : ℕ}

/-- Matrix action `(K phi)_i`. -/
def Kv (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, K i j * φ j

/-- Quadratic form `phi K phi`. -/
def qf (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : ℝ := ∑ i, ∑ j, K i j * φ i * φ j

/-- Unit vector in direction `x`. -/
def unit (x : Fin n) (j : Fin n) : ℝ := if j = x then 1 else 0

/-- Vacuum amplitude `R = exp(-phi K phi / 2)`. -/
def amp (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : ℝ := Real.exp (-qf K φ / 2)

theorem Kv_add (K : Fin n → Fin n → ℝ) (φ η : Fin n → ℝ) (e : ℝ) (i : Fin n) :
    Kv K (fun j => φ j + e * η j) i = Kv K φ i + e * Kv K η i := by
  unfold Kv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem qf_add (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (φ η : Fin n → ℝ) (e : ℝ) :
    qf A (fun j => φ j + e * η j) =
      qf A φ + 2 * e * (∑ i, η i * Kv A φ i) + e ^ 2 * qf A η := by
  have h1 : ∑ i, ∑ j, A i j * φ i * η j = ∑ i, η i * Kv A φ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold Kv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hA i j]
    ring
  have h2 : ∑ i, ∑ j, A i j * η i * φ j = ∑ i, η i * Kv A φ i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold Kv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  unfold qf
  calc ∑ i, ∑ j, A i j * (φ i + e * η i) * (φ j + e * η j)
      = ∑ i, ∑ j, (A i j * φ i * φ j + e * (A i j * φ i * η j) +
          e * (A i j * η i * φ j) + e ^ 2 * (A i j * η i * η j)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
    _ = (∑ i, ∑ j, A i j * φ i * φ j) + e * (∑ i, ∑ j, A i j * φ i * η j) +
          e * (∑ i, ∑ j, A i j * η i * φ j) + e ^ 2 * (∑ i, ∑ j, A i j * η i * η j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [h1, h2]; ring

theorem unit_pair (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (x : Fin n) :
    ∑ i, unit x i * Kv K φ i = Kv K φ x := by
  simp [unit]

theorem qf_unit (K : Fin n → Fin n → ℝ) (x : Fin n) : qf K (unit x) = K x x := by
  simp [qf, unit]

/-- The quadratic form along a coordinate line. -/
theorem qf_line (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (φ : Fin n → ℝ) (x : Fin n) (s : ℝ) :
    qf K (fun j => φ j + s * unit x j) = qf K φ + 2 * s * Kv K φ x + s ^ 2 * K x x := by
  rw [qf_add K hK φ (unit x) s, unit_pair, qf_unit]

theorem exponent_deriv (q0 a k s : ℝ) :
    HasDerivAt (fun r => -(q0 + 2 * r * a + r ^ 2 * k) / 2) (-(a + s * k)) s := by
  have h := ((((hasDerivAt_id s).const_mul 2).mul_const a).const_add q0).add
    (((hasDerivAt_id s).pow 2).mul_const k)
  exact (h.neg.div_const 2).congr_deriv (by simp only [id]; ring)

theorem line_amp_deriv (q0 a k s : ℝ) :
    HasDerivAt (fun r => Real.exp (-(q0 + 2 * r * a + r ^ 2 * k) / 2))
      (-(a + s * k) * Real.exp (-(q0 + 2 * s * a + s ^ 2 * k) / 2)) s := by
  convert (exponent_deriv q0 a k s).exp using 1
  ring

theorem line_amp_second (q0 a k : ℝ) :
    HasDerivAt (fun s => deriv (fun r => Real.exp (-(q0 + 2 * r * a + r ^ 2 * k) / 2)) s)
      ((a ^ 2 - k) * Real.exp (-q0 / 2)) 0 := by
  have heq : (fun s => deriv (fun r => Real.exp (-(q0 + 2 * r * a + r ^ 2 * k) / 2)) s) =
      (fun s => -(a + s * k) * Real.exp (-(q0 + 2 * s * a + s ^ 2 * k) / 2)) := by
    funext s
    exact (line_amp_deriv q0 a k s).deriv
  rw [heq]
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const k).const_add a).neg).mul
    (line_amp_deriv q0 a k 0)
  have h0 : -(q0 + 2 * 0 * a + (0 : ℝ) ^ 2 * k) / 2 = -q0 / 2 := by ring
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id, h0]
  ring

/-- The amplitude along a coordinate line. -/
theorem amp_line (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (φ : Fin n → ℝ) (x : Fin n) :
    (fun r => amp K (fun j => φ j + r * unit x j)) =
      (fun r => Real.exp (-(qf K φ + 2 * r * Kv K φ x + r ^ 2 * K x x) / 2)) := by
  funext r
  rw [amp, qf_line K hK φ x r]

/-- Mode quantum potential `-(d_x^2 R)/(2R) = (K_xx - (K phi)_x^2)/2`. -/
theorem mode_quantum_potential (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (φ : Fin n → ℝ) (x : Fin n) :
    -deriv (fun s => deriv (fun r => amp K (fun j => φ j + r * unit x j)) s) 0 /
      (2 * amp K φ) = (K x x - (Kv K φ x) ^ 2) / 2 := by
  rw [amp_line K hK φ x, (line_amp_second (qf K φ) (Kv K φ x) (K x x)).deriv]
  have hr : Real.exp (-qf K φ / 2) ≠ 0 := Real.exp_ne_zero _
  rw [amp]
  field_simp
  ring

/-- Lapse-weighted quantum potential, built from the second derivatives. -/
def Qlapse (K : Fin n → Fin n → ℝ) (N φ : Fin n → ℝ) : ℝ :=
  ∑ x, N x * (-deriv (fun s => deriv (fun r => amp K (fun j => φ j + r * unit x j)) s) 0 /
    (2 * amp K φ))

/-- Classical configuration potential `V_K = (1/2) sum (K phi)^2`. -/
def Vpot (K : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : ℝ := (∑ x, (Kv K φ x) ^ 2) / 2

/-- Zero-point energy `E_0 = (1/2) tr K`. -/
def E0 (K : Fin n → Fin n → ℝ) : ℝ := (∑ x, K x x) / 2

/-- `Q_K[N] = c_K[N] - (1/2) sum N (K phi)^2` with `c_K[N] = (1/2) sum N K_xx`. -/
theorem quantum_lapse_formula (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (N φ : Fin n → ℝ) :
    Qlapse K N φ = (∑ x, N x * K x x) / 2 - (∑ x, N x * (Kv K φ x) ^ 2) / 2 := by
  unfold Qlapse
  simp_rw [mode_quantum_potential K hK φ]
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- For unit lapse the quantum potential compensates the configuration
potential completely: `V_K + Q_K[1] - E_0 = 0`. -/
theorem vacuum_identity (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (φ : Fin n → ℝ) :
    Vpot K φ + Qlapse K (fun _ => 1) φ - E0 K = 0 := by
  rw [quantum_lapse_formula K hK]
  simp only [one_mul]
  unfold Vpot E0
  ring

/-- `V_K = (1/2) phi K^2 phi` for symmetric `K`. -/
theorem potential_square_form (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (φ : Fin n → ℝ) :
    ∑ x, (Kv K φ x) ^ 2 = qf (fun i j => ∑ x, K i x * K x j) φ := by
  unfold Kv qf
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [hK x i]
  ring

/-- Directional field derivative: `delta Q_K[N] / delta phi = -K (N K phi)`. -/
theorem quantum_field_derivative (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (N φ η : Fin n → ℝ) :
    HasDerivAt (fun e => (∑ x, N x * K x x) / 2 -
        (∑ x, N x * (Kv K (fun j => φ j + e * η j) x) ^ 2) / 2)
      (-∑ y, η y * Kv K (fun x => N x * Kv K φ x) y) 0 := by
  simp_rw [Kv_add]
  have hs : HasDerivAt (fun e => ∑ x, N x * (Kv K φ x + e * Kv K η x) ^ 2)
      (∑ x, N x * (2 * Kv K φ x * Kv K η x)) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ =>
      ((((hasDerivAt_id (0 : ℝ)).mul_const (Kv K η x)).const_add (Kv K φ x)).pow 2).const_mul
        (N x))
    refine h.congr_deriv (Finset.sum_congr rfl (fun x _ => ?_))
    simp only [id]
    ring
  have hswap : ∑ x, N x * (2 * Kv K φ x * Kv K η x) =
      2 * ∑ y, η y * Kv K (fun x => N x * Kv K φ x) y := by
    calc ∑ x, N x * (2 * Kv K φ x * Kv K η x)
        = ∑ x, ∑ y, 2 * (N x * Kv K φ x * K x y * η y) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [show Kv K η x = ∑ y, K x y * η y from rfl, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
      _ = ∑ y, ∑ x, 2 * (N x * Kv K φ x * K x y * η y) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [show Kv K (fun x => N x * Kv K φ x) y = ∑ x, K y x * (N x * Kv K φ x) from rfl,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hK y x]
          ring
  exact ((hs.div_const 2).const_sub ((∑ x, N x * K x x) / 2)).congr_deriv
    (by rw [hswap]; ring)

/-- Hamiltonian `H_Q[N] = (1/2) sum N Pi^2 + (1/2) phi A phi + Q_K[N]`. -/
def HQ (A K : Fin n → Fin n → ℝ) (N φ P : Fin n → ℝ) : ℝ :=
  (∑ x, N x * P x ^ 2) / 2 + qf A φ / 2 +
    ((∑ x, N x * K x x) / 2 - (∑ x, N x * (Kv K φ x) ^ 2) / 2)

/-- Field gradient of `H_Q[N]`: `A phi - K (N K phi)`; hence the local force
`dPi/dt = (K N K - A) phi`. -/
theorem HQ_field_derivative (A K : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (hK : ∀ i j, K i j = K j i) (N φ P η : Fin n → ℝ) :
    HasDerivAt (fun e => HQ A K N (fun j => φ j + e * η j) P)
      (∑ y, η y * (Kv A φ y - Kv K (fun x => N x * Kv K φ x) y)) 0 := by
  have hq : HasDerivAt (fun e => qf A (fun j => φ j + e * η j) / 2)
      (∑ y, η y * Kv A φ y) 0 := by
    have hfun : (fun e => qf A (fun j => φ j + e * η j) / 2) =
        fun e => (qf A φ + ((2 * ∑ i, η i * Kv A φ i) * e + qf A η * e ^ 2)) / 2 := by
      funext e
      rw [qf_add A hA]
      ring
    rw [hfun]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * ∑ i, η i * Kv A φ i)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (qf A η))).const_add (qf A φ)).div_const 2
    exact h.congr_deriv (by simp only [id]; ring)
  have h := ((hq.const_add ((∑ x, N x * P x ^ 2) / 2)).add
    (quantum_field_derivative K hK N φ η))
  refine h.congr_deriv ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- Canonical bracket of two lapse-smeared Hamiltonians from their gradients. -/
def bracket (A K : Fin n → Fin n → ℝ) (AM : Fin n → Fin n → ℝ) (N M φ P : Fin n → ℝ) : ℝ :=
  ∑ y, ((Kv A φ y - Kv K (fun x => N x * Kv K φ x) y) * (M y * P y) -
    (N y * P y) * (Kv AM φ y - Kv K (fun x => M x * Kv K φ x) y))

/-- Nonlocal defect `Omega[N,M] = sum Pi (N K(M K phi) - M K(N K phi))`. -/
def Omega (K : Fin n → Fin n → ℝ) (N M φ P : Fin n → ℝ) : ℝ :=
  ∑ y, P y * (N y * Kv K (fun x => M x * Kv K φ x) y - M y * Kv K (fun x => N x * Kv K φ x) y)

/-- The bracket splits into the classical part and `Omega[N,M]`. -/
theorem bracket_split (A AM K : Fin n → Fin n → ℝ) (N M φ P : Fin n → ℝ) :
    bracket A K AM N M φ P =
      (∑ y, P y * (M y * Kv A φ y - N y * Kv AM φ y)) + Omega K N M φ P := by
  unfold bracket Omega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- On the guidance graph of the stationary vacuum (`Pi = 0`) the defect vanishes. -/
theorem omega_on_graph (K : Fin n → Fin n → ℝ) (N M φ : Fin n → ℝ) :
    Omega K N M φ (fun _ => 0) = 0 := by
  simp [Omega]

/-- Constant lapse functions give no defect. -/
theorem omega_constant_lapse (K : Fin n → Fin n → ℝ) (a b : ℝ) (φ P : Fin n → ℝ) :
    Omega K (fun _ => a) (fun _ => b) φ P = 0 := by
  unfold Omega Kv
  refine Finset.sum_eq_zero (fun y _ => ?_)
  have h1 : ∑ j, K y j * (b * ∑ i, K j i * φ i) = b * ∑ j, K y j * ∑ i, K j i * φ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have h2 : ∑ j, K y j * (a * ∑ i, K j i * φ i) = a * ∑ j, K y j * ∑ i, K j i * φ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h1, h2]
  ring

end
end VakuumQuantenpotential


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
