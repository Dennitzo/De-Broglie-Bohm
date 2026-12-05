import Lean
import Mathlib
/-
Beweis: Kovariante physikalische Uhr
Kapitel: 14
Baut auf: keine
Aussage: Für eine symmetrische inverse Metrik g und einen zeitartigen Uhrgradienten mit X = -g(dT, dT) > 0 ist u = -dT/sqrt X normiert mit g(u, u) = -1 und unter T -> f(T) mit f' > 0 unverändert; aus der Ward-Identität div T_nu = E_phi d_nu phi + E_T d_nu T folgt Quellerhaltung, wenn E_phi = E_T = 0, und umgekehrt erzwingen Bianchi-Identität (div T = 0) und E_phi = 0 bei X > 0 auch E_T = 0.
-/



/-! Pointwise algebra of the clock field at one spacetime point. Components are
indexed by `Fin n` (for spacetime `n = 4`); the inverse metric is any symmetric
matrix. The Ward identity itself (variation under compactly supported
diffeomorphisms) is taken as hypothesis and not derived here. -/
namespace PhysikalischeUhr
noncomputable section
open scoped BigOperators

variable {n : ℕ}

/-- `g(v, w) = sum g^(mu nu) v_mu w_nu`. -/
def pairing (g : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) : ℝ := ∑ μ, ∑ ν, g μ ν * v μ * w ν

/-- `X = -g(dT, dT)`. -/
def clockX (g : Fin n → Fin n → ℝ) (dT : Fin n → ℝ) : ℝ := -pairing g dT dT

/-- Normalized clock covector `u = -dT / sqrt X`. -/
def clockU (g : Fin n → Fin n → ℝ) (dT : Fin n → ℝ) (μ : Fin n) : ℝ :=
  -dT μ / Real.sqrt (clockX g dT)

theorem pairing_smul (g : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (r : ℝ) :
    pairing g (fun μ => r * v μ) (fun μ => r * v μ) = r ^ 2 * pairing g v v := by
  unfold pairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  ring

/-- `u_mu u^mu = -1`. -/
theorem clock_normalized (g : Fin n → Fin n → ℝ) (dT : Fin n → ℝ) (hX : 0 < clockX g dT) :
    pairing g (clockU g dT) (clockU g dT) = -1 := by
  have hs : Real.sqrt (clockX g dT) ^ 2 = clockX g dT := Real.sq_sqrt hX.le
  have hs0 : Real.sqrt (clockX g dT) ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have hu : clockU g dT = fun μ => (-(1 / Real.sqrt (clockX g dT))) * dT μ := by
    funext μ
    unfold clockU
    field_simp
  rw [hu, pairing_smul]
  have hp : pairing g dT dT = -clockX g dT := by unfold clockX; ring
  rw [hp, neg_sq, div_pow, hs]
  field_simp

/-- Relabelling `T -> f(T)` with `f' > 0`: `X` scales by `f'^2`, `u` is unchanged. -/
theorem clock_relabel (g : Fin n → Fin n → ℝ) (dT : Fin n → ℝ) (f' : ℝ) (hf : 0 < f')
    (hX : 0 < clockX g dT) :
    clockX g (fun μ => f' * dT μ) = f' ^ 2 * clockX g dT ∧
    clockU g (fun μ => f' * dT μ) = clockU g dT := by
  have hX' : clockX g (fun μ => f' * dT μ) = f' ^ 2 * clockX g dT := by
    unfold clockX
    rw [pairing_smul]
    ring
  refine ⟨hX', ?_⟩
  funext μ
  unfold clockU
  rw [hX', Real.sqrt_mul (sq_nonneg f'), Real.sqrt_sq hf.le]
  have hs0 : Real.sqrt (clockX g dT) ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  field_simp

/-- If both field equations hold, the Ward identity gives a conserved total source. -/
theorem source_conserved (divT dphi dT : Fin n → ℝ) (Eφ ET : ℝ)
    (hward : ∀ ν, divT ν = Eφ * dphi ν + ET * dT ν) (hφ : Eφ = 0) (hT : ET = 0) :
    ∀ ν, divT ν = 0 := by
  intro ν
  rw [hward ν, hφ, hT]
  ring

/-- Bianchi identity and `E_phi = 0` force the clock equation `E_T = 0` when the
clock gradient is timelike: contraction with `dT^nu` gives `-X E_T = 0`. -/
theorem clock_equation_forced (g : Fin n → Fin n → ℝ) (divT dphi dT : Fin n → ℝ) (Eφ ET : ℝ)
    (hward : ∀ ν, divT ν = Eφ * dphi ν + ET * dT ν) (hbianchi : ∀ ν, divT ν = 0)
    (hφ : Eφ = 0) (hX : 0 < clockX g dT) : ET = 0 := by
  have hcomp : ∀ ν, ET * dT ν = 0 := by
    intro ν
    have h := hward ν
    rw [hbianchi ν, hφ] at h
    linarith
  have hcontract : ET * pairing g dT dT = 0 := by
    unfold pairing
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun μ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun ν _ => ?_)
    have h := hcomp ν
    calc ET * (g μ ν * dT μ * dT ν) = g μ ν * dT μ * (ET * dT ν) := by ring
      _ = 0 := by rw [h]; ring
  have hp : pairing g dT dT = -clockX g dT := by unfold clockX; ring
  rw [hp] at hcontract
  have hX0 : -clockX g dT ≠ 0 := by linarith
  exact (mul_eq_zero.mp hcontract).resolve_right hX0

end
end PhysikalischeUhr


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
