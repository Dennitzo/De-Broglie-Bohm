import Lean
import Mathlib
/-
Beweis: Bilanz der geführten Mode: Divergenz-Identität, Quantenbilanz, Spezialfamilie, korrigierter Quantendruck und Knotenquotient
Kapitel: 20
Baut auf: GeometrieFeld/Quelle/DeSitterQuellenbilanz; Funktional/Modenturm/GaussFamilieSkalierung
Aussage: Für differenzierbare q, a mit a ungleich 0, H = a'/a, Omega^2 = k^2/a^2, rho_B = (q'^2 + Omega^2 q^2)/2 und p_B = q'^2/2 - Omega^2 q^2/6 ist rho_B' = q'(q'' + Omega^2 q) - H Omega^2 q^2 und rho_B' + 3H(rho_B + p_B) = q'(q'' + 3H q' + Omega^2 q), mit der geführten Gleichung also -q' Q_q/M; für rho_Q = Q/M mit M = a^3, von M unabhängigem Q(q, sigma) und der Festsetzung p_Q = 0 ist rho_Q' + 3H rho_Q = (Q_q q' + Q_sigma sigma')/M und die Summe beider Bilanzen Q_sigma sigma'/M; für Q = -(hbar^2/2)(q^2/sigma^4 - 1/sigma^2) - hbar^2/(2 sigma_v^2) und q = lambda sigma ist Q = -hbar^2(lambda^2 - 1)/(2 sigma^2) - hbar^2/(2 sigma_v^2) und Q_q q' + Q_sigma sigma' = hbar^2(lambda^2 - 1) sigma'/sigma^3; für die de-Sitter-Mode mit R = exp(-q^2/(4 sigma^2)) ist Q = -(hbar^2/(2M))R''/R = hbar^2/(4M sigma^2)(1 - q^2/(2 sigma^2)) und -Q_q/M = hbar^2 q/(4M^2 sigma^4); hängt Q wie Qt/M explizit von M ab, so schließt die Festsetzung p_Q = rho_Q die Bilanz zu (Q_q q' + Q_sigma sigma')/M, während p_Q = 0 den zusätzlichen Rest -3H rho_Q lässt; auf q = lambda sigma ist dann die Gesamtbilanz hbar^2(lambda^2 - 1) sigma'/(2M^2 sigma^3) und rho_Q = hbar^2(2 - lambda^2)/(8M^2 sigma^2), für lambda = 1 also rho_Q = delta = hbar^2/(8M^2 sigma^2) und die Summe null; mit Gewichten der Summe 1 und mittlerem lambda^2 gleich 1 mittelt sich der Rest zu null; für psi = q exp(-q^2/(2 sigma^2)) gilt psi'' = (q^2/sigma^4 - 3/sigma^2) psi für jedes q, auch am Knoten; die Kontrollwerte bei t = 0 (H = 1/10, k = hbar = a = 1, sigma^2 = 101/200, q = sigma) sind Rest 1/(4 sigma^3) zwischen 0,6966312 und 0,6966313, q' = -1/(20 sigma) zwischen -0,0703598 und -0,0703597 und D_B = -500/10201.
-/



open Real

noncomputable section

namespace GefuehrteModenbilanz

/-! Divergenz-Identität des Bahnanteils -/

def rhoB (k a q v : ℝ) : ℝ := (v ^ 2 + k ^ 2 / a ^ 2 * q ^ 2) / 2
def pB (k a q v : ℝ) : ℝ := v ^ 2 / 2 - k ^ 2 / a ^ 2 * q ^ 2 / 6

theorem rhoB_deriv (k : ℝ) (q v a : ℝ → ℝ) (t acc ad : ℝ)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v acc t) (ha : HasDerivAt a ad t)
    (ha0 : a t ≠ 0) :
    HasDerivAt (fun s => rhoB k (a s) (q s) (v s))
      (v t * (acc + k ^ 2 / a t ^ 2 * q t) - ad / a t * (k ^ 2 / a t ^ 2) * q t ^ 2) t := by
  unfold rhoB
  have h1 := hv.pow 2
  have h2 := (ha.pow 2).inv (pow_ne_zero 2 ha0)
  have h3 := hq.pow 2
  have h4 := ((h2.const_mul (k ^ 2)).mul h3)
  have h5 := (h1.add h4).div_const 2
  convert h5 using 1
  simp only [Pi.pow_apply, Pi.inv_apply]
  field_simp
  push_cast
  ring

theorem divergence_identity (k a q v acc ad : ℝ) (ha0 : a ≠ 0) :
    (v * (acc + k ^ 2 / a ^ 2 * q) - ad / a * (k ^ 2 / a ^ 2) * q ^ 2) +
      3 * (ad / a) * (rhoB k a q v + pB k a q v) =
      v * (acc + 3 * (ad / a) * v + k ^ 2 / a ^ 2 * q) := by
  unfold rhoB pB
  field_simp
  ring

/-- Mit der geführten Bewegungsgleichung bleibt genau der Quantenkraft-Rest. -/
theorem guided_balance (k a q v acc ad Qq M : ℝ) (ha0 : a ≠ 0)
    (hN : acc + 3 * (ad / a) * v + k ^ 2 / a ^ 2 * q = -(Qq / M)) :
    (v * (acc + k ^ 2 / a ^ 2 * q) - ad / a * (k ^ 2 / a ^ 2) * q ^ 2) +
      3 * (ad / a) * (rhoB k a q v + pB k a q v) = -(v * Qq / M) := by
  rw [divergence_identity k a q v acc ad ha0, hN]; ring

/-! Quantenbilanz mit p_Q = 0 für von M unabhängiges Q -/

theorem quantum_balance (Q a : ℝ → ℝ) (t Qq Qs v sd ad : ℝ)
    (hQ : HasDerivAt Q (Qq * v + Qs * sd) t) (ha : HasDerivAt a ad t) (ha0 : a t ≠ 0) :
    ∃ d, HasDerivAt (fun s => Q s / a s ^ 3) d t ∧
      d + 3 * (ad / a t) * (Q t / a t ^ 3 + 0) = (Qq * v + Qs * sd) / a t ^ 3 := by
  refine ⟨_, hQ.div (ha.pow 3) (pow_ne_zero 3 ha0), ?_⟩
  field_simp
  push_cast
  ring

theorem total_balance (B Qd Qq Qs v sd M : ℝ) (hB : B = -(v * Qq / M))
    (hQd : Qd = (Qq * v + Qs * sd) / M) :
    B + Qd = Qs * sd / M := by
  rw [hB, hQd]; ring

/-! Spezialfamilie q = lambda sigma mit der Formel aus 19.1 -/

def Qfam (ħ σv q σ : ℝ) : ℝ := -(ħ ^ 2 / 2) * (q ^ 2 / σ ^ 4 - 1 / σ ^ 2) - ħ ^ 2 / (2 * σv ^ 2)

theorem Qfam_on_line (ħ σv l σ : ℝ) (hσ : σ ≠ 0) :
    Qfam ħ σv (l * σ) σ = -(ħ ^ 2 * (l ^ 2 - 1) / (2 * σ ^ 2)) - ħ ^ 2 / (2 * σv ^ 2) := by
  unfold Qfam; field_simp

theorem Qfam_dq (ħ σv q σ : ℝ) :
    HasDerivAt (fun x => Qfam ħ σv x σ) (-(ħ ^ 2) * q / σ ^ 4) q := by
  unfold Qfam
  have h := ((((hasDerivAt_pow 2 q).div_const (σ ^ 4)).sub_const (1 / σ ^ 2)).const_mul
    (-(ħ ^ 2 / 2))).sub_const (ħ ^ 2 / (2 * σv ^ 2))
  convert h using 1; push_cast; ring

theorem Qfam_dsigma (ħ σv q σ : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun s => Qfam ħ σv q s) (2 * ħ ^ 2 * q ^ 2 / σ ^ 5 - ħ ^ 2 / σ ^ 3) σ := by
  unfold Qfam
  have h4 := ((hasDerivAt_pow 4 σ).inv (pow_ne_zero 4 hσ)).const_mul (q ^ 2)
  have h2 := ((hasDerivAt_pow 2 σ).inv (pow_ne_zero 2 hσ))
  have h := (((h4.sub h2).const_mul (-(ħ ^ 2 / 2))).sub_const (ħ ^ 2 / (2 * σv ^ 2)))
  convert h using 1
  · funext s; simp [div_eq_mul_inv]
  · field_simp; push_cast; ring

theorem family_rest (ħ l σ sd : ℝ) (hσ : σ ≠ 0) :
    (-(ħ ^ 2) * (l * σ) / σ ^ 4) * (l * sd) +
      (2 * ħ ^ 2 * (l * σ) ^ 2 / σ ^ 5 - ħ ^ 2 / σ ^ 3) * sd = ħ ^ 2 * (l ^ 2 - 1) * sd / σ ^ 3 := by
  field_simp; ring

/-! Berichtigung: de-Sitter-Mode mit Varianz sigma^2 -/

def Rds (σ q : ℝ) : ℝ := exp (-q ^ 2 / (4 * σ ^ 2))

theorem Rds_first (σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (Rds σ) (-(q / (2 * σ ^ 2)) * Rds σ q) q := by
  unfold Rds
  have h := ((hasDerivAt_pow 2 q).neg.div_const (4 * σ ^ 2)).exp
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp; push_cast; ring

theorem Rds_second (σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun x => -(x / (2 * σ ^ 2)) * Rds σ x)
      ((q ^ 2 / (4 * σ ^ 4) - 1 / (2 * σ ^ 2)) * Rds σ q) q := by
  have h := ((hasDerivAt_id q).div_const (2 * σ ^ 2)).neg.mul (Rds_first σ q hσ)
  convert h using 1
  simp only [Pi.neg_apply, id]
  field_simp; ring

theorem ds_potential (ħ M σ q : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    -(ħ ^ 2 / (2 * M)) * ((q ^ 2 / (4 * σ ^ 4) - 1 / (2 * σ ^ 2)) * Rds σ q) / Rds σ q =
      ħ ^ 2 / (4 * M * σ ^ 2) * (1 - q ^ 2 / (2 * σ ^ 2)) := by
  have hR : Rds σ q ≠ 0 := (exp_pos _).ne'
  field_simp; ring

def Qds (ħ M σ q : ℝ) : ℝ := ħ ^ 2 / (4 * M * σ ^ 2) * (1 - q ^ 2 / (2 * σ ^ 2))

theorem ds_force (ħ M σ q : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    ∃ Qq, HasDerivAt (fun x => Qds ħ M σ x) Qq q ∧ -(Qq / M) = ħ ^ 2 * q / (4 * M ^ 2 * σ ^ 4) := by
  refine ⟨_, ((((hasDerivAt_pow 2 q).div_const (2 * σ ^ 2)).const_sub 1).const_mul
    (ħ ^ 2 / (4 * M * σ ^ 2))), ?_⟩
  field_simp; push_cast; ring

/-- Explizite M-Abhängigkeit: mit p_Q = rho_Q schließt die Bilanz. -/
theorem corrected_balance (Qt a : ℝ → ℝ) (t Qq Qs v sd ad : ℝ)
    (hQ : HasDerivAt Qt (Qq * v + Qs * sd) t) (ha : HasDerivAt a ad t) (ha0 : a t ≠ 0) :
    ∃ d, HasDerivAt (fun s => Qt s / a s ^ 3 / a s ^ 3) d t ∧
      d + 3 * (ad / a t) * (Qt t / a t ^ 3 / a t ^ 3 + Qt t / a t ^ 3 / a t ^ 3) =
        (Qq / a t ^ 3 * v + Qs / a t ^ 3 * sd) / a t ^ 3 := by
  refine ⟨_, (hQ.div (ha.pow 3) (pow_ne_zero 3 ha0)).div (ha.pow 3) (pow_ne_zero 3 ha0), ?_⟩
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  push_cast
  ring

/-- Mit p_Q = 0 bliebe bei expliziter M-Abhängigkeit der Zusatzrest -3 H rho_Q. -/
theorem zero_pressure_defect (Qt a : ℝ → ℝ) (t Qq Qs v sd ad : ℝ)
    (hQ : HasDerivAt Qt (Qq * v + Qs * sd) t) (ha : HasDerivAt a ad t) (ha0 : a t ≠ 0) :
    ∃ d, HasDerivAt (fun s => Qt s / a s ^ 3 / a s ^ 3) d t ∧
      d + 3 * (ad / a t) * (Qt t / a t ^ 3 / a t ^ 3 + 0) =
        (Qq / a t ^ 3 * v + Qs / a t ^ 3 * sd) / a t ^ 3 -
          3 * (ad / a t) * (Qt t / a t ^ 3 / a t ^ 3) := by
  refine ⟨_, (hQ.div (ha.pow 3) (pow_ne_zero 3 ha0)).div (ha.pow 3) (pow_ne_zero 3 ha0), ?_⟩
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  push_cast
  ring

theorem zero_pressure_defect_ne (H ρQ : ℝ) (hH : H ≠ 0) (hρ : ρQ ≠ 0) : -3 * H * ρQ ≠ 0 := by
  have : (-3 : ℝ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero this hH) hρ

/-- Partielle Ableitungen des M-freien Teils hbar^2/(4 sigma^2) - hbar^2 q^2/(8 sigma^4) auf q = lambda sigma. -/
theorem ds_family_rest (ħ l σ sd M : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    (-(ħ ^ 2) * (l * σ) / (4 * σ ^ 4) / M * (l * sd) +
      (-(ħ ^ 2) / (2 * σ ^ 3) + ħ ^ 2 * (l * σ) ^ 2 / (2 * σ ^ 5)) / M * sd) / M +
      -((l * sd) * (-(ħ ^ 2) * (l * σ) / (4 * σ ^ 4) / M) / M) =
      ħ ^ 2 * (l ^ 2 - 1) * sd / (2 * M ^ 2 * σ ^ 3) := by
  field_simp; ring

theorem ds_partials (ħ q σ : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun x => ħ ^ 2 / (4 * σ ^ 2) - ħ ^ 2 * x ^ 2 / (8 * σ ^ 4))
      (-(ħ ^ 2) * q / (4 * σ ^ 4)) q ∧
    HasDerivAt (fun s => ħ ^ 2 / (4 * s ^ 2) - ħ ^ 2 * q ^ 2 / (8 * s ^ 4))
      (-(ħ ^ 2) / (2 * σ ^ 3) + ħ ^ 2 * q ^ 2 / (2 * σ ^ 5)) σ := by
  constructor
  · have h := (((hasDerivAt_pow 2 q).const_mul (ħ ^ 2)).div_const (8 * σ ^ 4)).const_sub
      (ħ ^ 2 / (4 * σ ^ 2))
    convert h using 1; push_cast; field_simp; ring
  · have h2 := (((hasDerivAt_pow 2 σ).const_mul 4).inv (by positivity)).const_mul (ħ ^ 2)
    have h4 := (((hasDerivAt_pow 4 σ).const_mul 8).inv (by positivity)).const_mul (ħ ^ 2 * q ^ 2)
    have h := h2.sub h4
    convert h using 1
    field_simp; push_cast; ring

theorem ds_rhoQ_line (ħ l σ M : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    Qds ħ M σ (l * σ) / M = ħ ^ 2 * (2 - l ^ 2) / (8 * M ^ 2 * σ ^ 2) := by
  unfold Qds; field_simp; ring

theorem ds_rhoQ_delta (ħ σ M : ℝ) (hσ : σ ≠ 0) (hM : M ≠ 0) :
    Qds ħ M σ (1 * σ) / M = ħ ^ 2 / (8 * M ^ 2 * σ ^ 2) := by
  rw [ds_rhoQ_line ħ 1 σ M hσ hM]; ring

theorem ds_sum_zero_at_one (ħ σ sd M : ℝ) :
    ħ ^ 2 * ((1 : ℝ) ^ 2 - 1) * sd / (2 * M ^ 2 * σ ^ 3) = 0 := by ring

/-- Ensemblemittel: mit Gewichtssumme 1 und mittlerem lambda^2 = 1 mittelt sich der Rest zu null. -/
theorem ensemble_rest {ι : Type*} (s : Finset ι) (w l : ι → ℝ) (C : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hl : ∑ i ∈ s, w i * l i ^ 2 = 1) :
    ∑ i ∈ s, w i * (C * (l i ^ 2 - 1)) = 0 := by
  have : ∑ i ∈ s, w i * (C * (l i ^ 2 - 1)) = C * (∑ i ∈ s, w i * l i ^ 2 - ∑ i ∈ s, w i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, hw, hl]; ring

/-! Knotenverhalten -/

def psi1 (σ q : ℝ) : ℝ := q * exp (-q ^ 2 / (2 * σ ^ 2))

theorem psi1_first (σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (psi1 σ) ((1 - q ^ 2 / σ ^ 2) * exp (-q ^ 2 / (2 * σ ^ 2))) q := by
  unfold psi1
  have he := ((hasDerivAt_pow 2 q).neg.div_const (2 * σ ^ 2)).exp
  have h := (hasDerivAt_id q).mul he
  convert h using 1
  · funext x; simp [neg_div]
  · field_simp; push_cast; ring

theorem psi1_second (σ q : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun x => (1 - x ^ 2 / σ ^ 2) * exp (-x ^ 2 / (2 * σ ^ 2)))
      ((q ^ 2 / σ ^ 4 - 3 / σ ^ 2) * psi1 σ q) q := by
  unfold psi1
  have he := ((hasDerivAt_pow 2 q).neg.div_const (2 * σ ^ 2)).exp
  have h := (((hasDerivAt_pow 2 q).div_const (σ ^ 2)).const_sub 1).mul he
  convert h using 1
  · funext x; simp [neg_div]
  · field_simp; push_cast; ring

/-- Am Knoten q = 0 bleibt der Quotient endlich: psi'' = (q^2/sigma^4 - 3/sigma^2) psi gilt überall. -/
theorem node_quotient (σ q : ℝ) (hq : psi1 σ q ≠ 0) (hσ : σ ≠ 0) :
    ((q ^ 2 / σ ^ 4 - 3 / σ ^ 2) * psi1 σ q) / psi1 σ q = q ^ 2 / σ ^ 4 - 3 / σ ^ 2 := by
  have _h := hσ
  field_simp

/-! Zahlenkontrolle bei t = 0 -/

theorem control_rest :
    6966312 / 10 ^ 7 < 1 / (4 * sqrt (101 / 200) ^ 3) ∧
      1 / (4 * sqrt (101 / 200) ^ 3) < 6966313 / 10 ^ 7 := by
  have hs : 0 < sqrt (101 / 200 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : sqrt (101 / 200 : ℝ) ^ 2 = 101 / 200 := Real.sq_sqrt (by norm_num)
  have hlo : (7106335 : ℝ) / 10 ^ 7 < sqrt (101 / 200) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : sqrt (101 / 200 : ℝ) < 7106337 / 10 ^ 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : sqrt (101 / 200 : ℝ) ^ 3 = 101 / 200 * sqrt (101 / 200) := by
    rw [pow_succ, h2]
  rw [h3]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem control_qdot :
    -(703598 : ℝ) / 10 ^ 7 < -(1 / (20 * sqrt (101 / 200))) ∧
      -(1 / (20 * sqrt (101 / 200))) < -(703597 : ℝ) / 10 ^ 7 := by
  have hlo : (7106335 : ℝ) / 10 ^ 7 < sqrt (101 / 200) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : sqrt (101 / 200 : ℝ) < 7106337 / 10 ^ 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < sqrt (101 / 200 : ℝ) := by linarith
  constructor
  · rw [neg_lt_neg_iff, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [neg_lt_neg_iff, lt_div_iff₀ (by positivity)]; nlinarith

theorem control_DB :
    -(1 / (20 * sqrt (101 / 200))) * (1 / (4 * sqrt (101 / 200) ^ 3)) = -500 / 10201 := by
  have hs : 0 < sqrt (101 / 200 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : sqrt (101 / 200 : ℝ) ^ 2 = 101 / 200 := Real.sq_sqrt (by norm_num)
  have h4 : sqrt (101 / 200 : ℝ) ^ 4 = (101 / 200) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]
  field_simp
  nlinarith [h4]

end GefuehrteModenbilanz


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
