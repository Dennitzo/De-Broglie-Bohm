import Lean
import Mathlib
/-
Beweis: Mittelwertelement der Impulsconstraint-Kette für jede Modenzahl K
Kapitel: 19
Baut auf: Funktional/Modenturm/Trimmung/GalerkinProjektionen; Funktional/Modenturm/Kette/KettenRang
Aussage: Für die Modalfamilie P = P_0 + sum_k 2(Pi_k sin k theta + H_k cos k theta), p = p_0 + sum_k 2(pi_k sin k theta + rho_k cos k theta) und phi' = sum_k k(u_k cos k theta - v_k sin k theta) mit k = 1, ..., K gilt für das Vergleichsresidual r = P'/3 - p phi' exakt <P'> = 0 und C_0 = <r> = sum_k k(pi_k v_k - rho_k u_k); insbesondere ist C_0 im Paritätssektor ohne Materie-Cosinus-Moden (v = rho = 0) identisch null und sonst im Allgemeinen nicht.
-/



/-!
Orthogonalitaet der trigonometrischen Basis auf einer Periode und daraus die
geschlossene Form des Mittelwertelements der Kette (Abschnitte 19.9 und 19.10 A) fuer
beliebige Ordnung K. Die Wellenzahl des Index `j` in `Fin K` ist `j + 1`.
-/

noncomputable section

open Real

namespace KettenMittelwert

theorem int_cos_ganz (n : ℤ) (hn : n ≠ 0) : ∫ x in (0:ℝ)..2 * π, cos (n * x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hd : ∀ x, HasDerivAt (fun y => sin (n * y) / n) (cos (n * x)) x := by
    intro x
    have h := (((hasDerivAt_id x).const_mul (n : ℝ)).sin).div_const (n : ℝ)
    convert h using 1
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => cos (n * x)).intervalIntegrable _ _)]
  have h2 : sin ((n : ℝ) * (2 * π)) = 0 := by
    have := Real.sin_int_mul_pi (2 * n)
    push_cast at this
    rw [show (n : ℝ) * (2 * π) = 2 * n * π by ring]
    exact this
  simp [h2]

theorem int_sin_ganz (n : ℤ) : ∫ x in (0:ℝ)..2 * π, sin (n * x) = 0 := by
  rcases eq_or_ne n 0 with h | hn
  · simp [h]
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hd : ∀ x, HasDerivAt (fun y => -cos (n * y) / n) (sin (n * x)) x := by
    intro x
    have h := ((((hasDerivAt_id x).const_mul (n : ℝ)).cos).neg).div_const (n : ℝ)
    convert h using 1
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => sin (n * x)).intervalIntegrable _ _)]
  have h2 : cos ((n : ℝ) * (2 * π)) = 1 := Real.cos_int_mul_two_pi n
  simp [h2]

/-- Wellenzahl `j + 1` als ganze Zahl. -/
theorem wz (j : ℕ) : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℤ) := by
  push_cast
  ring

theorem int_cos_k (j : ℕ) : ∫ x in (0:ℝ)..2 * π, cos (((j : ℝ) + 1) * x) = 0 := by
  rw [wz]
  exact int_cos_ganz _ (by omega)

theorem int_sin_k (j : ℕ) : ∫ x in (0:ℝ)..2 * π, sin (((j : ℝ) + 1) * x) = 0 := by
  rw [wz]
  exact int_sin_ganz _

theorem int_cos_diff (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, cos ((((a : ℤ) - b : ℤ) : ℝ) * x) = if a = b then 2 * π else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact int_cos_ganz _ (by omega)

theorem int_sin_diff (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin ((((a : ℤ) - b : ℤ) : ℝ) * x) = 0 :=
  int_sin_ganz _

theorem int_cos_summe (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, cos (((((a : ℤ) + b + 2) : ℤ) : ℝ) * x) = 0 :=
  int_cos_ganz _ (by omega)

theorem int_sin_summe (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin (((((a : ℤ) + b + 2) : ℤ) : ℝ) * x) = 0 :=
  int_sin_ganz _

theorem ii (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
  hf.intervalIntegrable _ _

theorem int_sin_sin (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin (((a : ℝ) + 1) * x) * sin (((b : ℝ) + 1) * x)
      = if a = b then π else 0 := by
  have hf : (fun x => sin (((a : ℝ) + 1) * x) * sin (((b : ℝ) + 1) * x))
      = fun x => (1 / 2) * cos ((((a : ℤ) - b : ℤ) : ℝ) * x)
        - (1 / 2) * cos (((((a : ℤ) + b + 2) : ℤ) : ℝ) * x) := by
    funext x
    have h1 : (((a : ℤ) - b : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x - ((b : ℝ) + 1) * x := by
      push_cast
      ring
    have h2 : ((((a : ℤ) + b + 2) : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x + ((b : ℝ) + 1) * x := by
      push_cast
      ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  rw [hf, intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos_diff,
    int_cos_summe]
  split_ifs <;> ring

theorem int_cos_cos (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, cos (((a : ℝ) + 1) * x) * cos (((b : ℝ) + 1) * x)
      = if a = b then π else 0 := by
  have hf : (fun x => cos (((a : ℝ) + 1) * x) * cos (((b : ℝ) + 1) * x))
      = fun x => (1 / 2) * cos ((((a : ℤ) - b : ℤ) : ℝ) * x)
        + (1 / 2) * cos (((((a : ℤ) + b + 2) : ℤ) : ℝ) * x) := by
    funext x
    have h1 : (((a : ℤ) - b : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x - ((b : ℝ) + 1) * x := by
      push_cast
      ring
    have h2 : ((((a : ℤ) + b + 2) : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x + ((b : ℝ) + 1) * x := by
      push_cast
      ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  rw [hf, intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos_diff,
    int_cos_summe]
  split_ifs <;> ring

theorem int_sin_cos (a b : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin (((a : ℝ) + 1) * x) * cos (((b : ℝ) + 1) * x) = 0 := by
  have hf : (fun x => sin (((a : ℝ) + 1) * x) * cos (((b : ℝ) + 1) * x))
      = fun x => (1 / 2) * sin ((((a : ℤ) - b : ℤ) : ℝ) * x)
        + (1 / 2) * sin (((((a : ℤ) + b + 2) : ℤ) : ℝ) * x) := by
    funext x
    have h1 : (((a : ℤ) - b : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x - ((b : ℝ) + 1) * x := by
      push_cast
      ring
    have h2 : ((((a : ℤ) + b + 2) : ℤ) : ℝ) * x = ((a : ℝ) + 1) * x + ((b : ℝ) + 1) * x := by
      push_cast
      ring
    rw [h1, h2, sin_sub, sin_add]
    ring
  rw [hf, intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_sin_diff,
    int_sin_summe]
  ring

/-! Modalfamilie -/

variable {K : ℕ}

def sk (j : ℕ) (x : ℝ) : ℝ := sin (((j : ℝ) + 1) * x)
def ck (j : ℕ) (x : ℝ) : ℝ := cos (((j : ℝ) + 1) * x)

/-- Ableitung des Geometrieimpulses `P' = sum_k 2k(Pi_k cos - H_k sin)`. -/
def dP (Pi H : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin K, 2 * ((j : ℝ) + 1) * (Pi j * ck j x - H j * sk j x)

/-- Materieimpuls `p = p_0 + sum_k 2(pi_k sin + rho_k cos)`. -/
def pm (p0 : ℝ) (pis rho : Fin K → ℝ) (x : ℝ) : ℝ :=
  p0 + ∑ j : Fin K, 2 * (pis j * sk j x + rho j * ck j x)

/-- Feldableitung `phi' = sum_k k(u_k cos - v_k sin)`. -/
def dphi (u v : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin K, ((i : ℝ) + 1) * (u i * ck i x - v i * sk i x)

theorem int_dP (Pi H : Fin K → ℝ) : ∫ x in (0:ℝ)..2 * π, dP Pi H x = 0 := by
  unfold dP
  rw [intervalIntegral.integral_finsetSum (fun j _ => ii _ (by unfold ck sk; fun_prop))]
  apply Finset.sum_eq_zero
  intro j _
  unfold ck sk
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (ii _ (by fun_prop)) (ii _ (by fun_prop)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_k, int_sin_k]
  ring

theorem int_dphi (u v : Fin K → ℝ) : ∫ x in (0:ℝ)..2 * π, dphi u v x = 0 := by
  unfold dphi
  rw [intervalIntegral.integral_finsetSum (fun j _ => ii _ (by unfold ck sk; fun_prop))]
  apply Finset.sum_eq_zero
  intro j _
  unfold ck sk
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (ii _ (by fun_prop)) (ii _ (by fun_prop)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_k, int_sin_k]
  ring

/-- Ein Summand von `p phi'`: nur gleiche Wellenzahl und verschiedene Paritaet traegt bei. -/
theorem int_paar (a b : ℕ) (pa ra ub vb : ℝ) :
    ∫ x in (0:ℝ)..2 * π, 2 * (pa * sk a x + ra * ck a x) * (((b : ℝ) + 1) * (ub * ck b x - vb * sk b x))
      = if a = b then 2 * ((b : ℝ) + 1) * π * (ra * ub - pa * vb) else 0 := by
  have hf : (fun x => 2 * (pa * sk a x + ra * ck a x) * (((b : ℝ) + 1) * (ub * ck b x - vb * sk b x)))
      = fun x => (2 * ((b : ℝ) + 1) * pa * ub) * (sk a x * ck b x)
        - (2 * ((b : ℝ) + 1) * pa * vb) * (sk a x * sk b x)
        + (2 * ((b : ℝ) + 1) * ra * ub) * (ck a x * ck b x)
        - (2 * ((b : ℝ) + 1) * ra * vb) * (sk b x * ck a x) := by
    funext x
    ring
  rw [hf]
  unfold sk ck
  rw [intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_sin_cos, int_sin_sin, int_cos_cos, int_sin_cos]
  split_ifs <;> ring

theorem int_p_dphi (p0 : ℝ) (pis rho u v : Fin K → ℝ) :
    ∫ x in (0:ℝ)..2 * π, pm p0 pis rho x * dphi u v x
      = 2 * π * ∑ j : Fin K, ((j : ℝ) + 1) * (rho j * u j - pis j * v j) := by
  have hf : (fun x => pm p0 pis rho x * dphi u v x)
      = fun x => p0 * dphi u v x + ∑ j : Fin K, ∑ i : Fin K,
          2 * (pis j * sk j x + rho j * ck j x) * (((i : ℝ) + 1) * (u i * ck i x - v i * sk i x)) := by
    funext x
    unfold pm dphi
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hf, intervalIntegral.integral_add (ii _ (by unfold dphi ck sk; fun_prop))
      (ii _ (by unfold ck sk; fun_prop)),
    intervalIntegral.integral_const_mul, int_dphi,
    intervalIntegral.integral_finsetSum (fun j _ => ii _ (by unfold ck sk; fun_prop))]
  have hin : ∀ j : Fin K, ∫ x in (0:ℝ)..2 * π, ∑ i : Fin K,
      2 * (pis j * sk j x + rho j * ck j x) * (((i : ℝ) + 1) * (u i * ck i x - v i * sk i x))
      = ∑ i : Fin K, ∫ x in (0:ℝ)..2 * π,
      2 * (pis j * sk j x + rho j * ck j x) * (((i : ℝ) + 1) * (u i * ck i x - v i * sk i x)) :=
    fun j => intervalIntegral.integral_finsetSum (fun i _ => ii _ (by unfold ck sk; fun_prop))
  simp_rw [hin, int_paar, Fin.val_inj]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Geschlossene Form des Mittelwertelements fuer jede Ordnung K. -/
theorem mittelwertelement (p0 : ℝ) (Pi H pis rho u v : Fin K → ℝ) :
    (∫ x in (0:ℝ)..2 * π, (dP Pi H x / 3 - pm p0 pis rho x * dphi u v x)) / (2 * π)
      = ∑ j : Fin K, ((j : ℝ) + 1) * (pis j * v j - rho j * u j) := by
  rw [intervalIntegral.integral_sub (ii _ (by unfold dP ck sk; fun_prop))
      (ii _ (by unfold pm dphi ck sk; fun_prop)),
    intervalIntegral.integral_div, int_dP, int_p_dphi]
  have hπ : π ≠ 0 := pi_ne_zero
  have hS : ∑ j : Fin K, ((j : ℝ) + 1) * (pis j * v j - rho j * u j)
      = -∑ j : Fin K, ((j : ℝ) + 1) * (rho j * u j - pis j * v j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hS]
  field_simp
  ring

/-- Paritaetssektor ohne Materie-Cosinus-Moden: das Mittelwertelement verschwindet
identisch. -/
theorem mittelwertelement_paritaet (p0 : ℝ) (Pi H pis u : Fin K → ℝ) :
    (∫ x in (0:ℝ)..2 * π, (dP Pi H x / 3 - pm p0 pis (fun _ => 0) x * dphi u (fun _ => 0) x))
      / (2 * π) = 0 := by
  rw [mittelwertelement]
  simp

/-- Mit Materie-Cosinus-Moden verschwindet es im Allgemeinen nicht: fuer K = 1 ist es
`pi_1 v_1 - rho_1 u_1`, etwa `1` bei `pi_1 = v_1 = 1`, `rho_1 = 0`. -/
theorem mittelwertelement_K1 (p0 : ℝ) (Pi H : Fin 1 → ℝ) :
    (∫ x in (0:ℝ)..2 * π, (dP Pi H x / 3 - pm (K := 1) p0 (fun _ => 1) (fun _ => 0) x
      * dphi (K := 1) (fun _ => 0) (fun _ => 1) x)) / (2 * π) = 1 := by
  rw [mittelwertelement]
  simp

end KettenMittelwert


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
