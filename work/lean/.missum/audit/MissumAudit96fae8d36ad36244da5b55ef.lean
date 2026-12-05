import Lean
import Mathlib
/-
Beweis: Erhaltung des Führungsgraphen im endlichen Constraintmodell
Kapitel: 6
Baut auf: GeometrieFeld/Quantenstruktur/KonfigurationsPolarzerlegung
Aussage: Für C(q,p) = (1/2) Gamma^{AB}(q) p_A p_B + U(q) mit symmetrischem Gamma ist die Impulsableitung dC/dp_A = Gamma^{AB} p_B, die Führung dq^A/dt = N Gamma^{AB} d_B S ist also die erste Hamilton-Gleichung von H = N(C + Q); die totale Ableitung von q -> C(q, dS(q)) in Richtung A ist (d_A C)_p + Gamma^{BC} d_C S S_{AB}; gilt C(q, dS) + Q = 0 als Identität, so folgt (d_A C)_p + Gamma^{BC} d_C S S_{AB} = -d_A Q, und entlang der Führung gilt d/dt(d_A S) = -N((d_A C)_p + d_A Q), die zweite Hamilton-Gleichung von N(C + Q); an einem isolierten Punkt reicht die Hamilton-Jacobi-Bedingung dafür nicht.
-/



namespace FuehrungsgraphErhaltung

noncomputable section

variable {n : ℕ}

/-- Die klassische Constraint-Funktion `C(q,p) = (1/2) Γ^{AB} p_A p_B + U` an einem Punkt. -/
def cfun (Γ : Fin n → Fin n → ℝ) (U : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ A, ∑ B, Γ A B * p A * p B + U

/-- Partielle Ableitung nach `q^A` bei festem Impuls, ausgewertet auf `p`:
`(d_A C)_p = (1/2) d_A Γ^{BC} p_B p_C + d_A U`. -/
def partialQ (dΓ : Fin n → Fin n → ℝ) (dU : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ B, ∑ C, dΓ B C * p B * p C + dU

/-- **Impulsableitung:** `d/ds C(q, p + s e_A)` bei `s = 0` ist `Σ_B Γ^{AB} p_B`. -/
theorem momentum_derivative (Γ : Fin n → Fin n → ℝ) (hΓ : ∀ A B, Γ A B = Γ B A) (U : ℝ)
    (p : Fin n → ℝ) (A : Fin n) :
    HasDerivAt (fun s : ℝ => cfun Γ U (fun B => p B + s * (Pi.single A (1 : ℝ) : Fin n → ℝ) B))
      (∑ B, Γ A B * p B) 0 := by
  set δ : Fin n → ℝ := Pi.single A (1 : ℝ) with hδ
  have hterm : ∀ B ∈ (Finset.univ : Finset (Fin n)), ∀ C ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ => Γ B C * (p B + s * δ B) * (p C + s * δ C))
        (Γ B C * (δ B * p C + p B * δ C)) 0 := by
    intro B _ C _
    have h1 : HasDerivAt (fun s : ℝ => p B + s * δ B) (δ B) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ B)).const_add (p B)
    have h2 : HasDerivAt (fun s : ℝ => p C + s * δ C) (δ C) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ C)).const_add (p C)
    have h := (h1.const_mul (Γ B C)).mul h2
    convert h using 1
    · funext s
      simp only
      ring
    · simp only [zero_mul, add_zero]
      ring
  have hsum : HasDerivAt (fun s : ℝ => ∑ B, ∑ C, Γ B C * (p B + s * δ B) * (p C + s * δ C))
      (∑ B, ∑ C, Γ B C * (δ B * p C + p B * δ C)) 0 :=
    HasDerivAt.fun_sum (fun B hB => HasDerivAt.fun_sum (hterm B hB))
  have hfull := (hsum.const_mul (1 / 2 : ℝ)).add_const U
  unfold cfun
  convert hfull using 1
  have e1 : ∑ B, ∑ C, Γ B C * (δ B * p C) = ∑ C, Γ A C * p C := by
    rw [Finset.sum_eq_single A]
    · refine Finset.sum_congr rfl (fun C _ => ?_)
      simp [hδ]
    · intro B _ hB
      refine Finset.sum_eq_zero (fun C _ => ?_)
      simp [hδ, Pi.single_apply, hB]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have e2 : ∑ B, ∑ C, Γ B C * (p B * δ C) = ∑ B, Γ A B * p B := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single A]
    · refine Finset.sum_congr rfl (fun B _ => ?_)
      simp [hδ, hΓ B A]
    · intro C _ hC
      refine Finset.sum_eq_zero (fun B _ => ?_)
      simp [hδ, Pi.single_apply, hC]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have e3 : ∑ B, ∑ C, Γ B C * (δ B * p C + p B * δ C)
      = ∑ B, ∑ C, Γ B C * (δ B * p C) + ∑ B, ∑ C, Γ B C * (p B * δ C) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [e3, e1, e2]
  ring

/-- **Führung als Hamilton-Geschwindigkeit:** `d/ds [N(C + Q)](q, p + s e_A)` bei `s = 0`
ist `N Σ_B Γ^{AB} p_B`; auf dem Graphen `p = dS` ist das die Führung `N Γ^{AB} d_B S`. -/
theorem guidance_is_hamilton_velocity (Γ : Fin n → Fin n → ℝ) (hΓ : ∀ A B, Γ A B = Γ B A)
    (U Q N : ℝ) (p : Fin n → ℝ) (A : Fin n) :
    HasDerivAt
      (fun s : ℝ => N * (cfun Γ U (fun B => p B + s * (Pi.single A (1 : ℝ) : Fin n → ℝ) B) + Q))
      (N * ∑ B, Γ A B * p B) 0 :=
  ((momentum_derivative Γ hΓ U p A).add_const Q).const_mul N

/-- **Totale Ableitung entlang der Koordinatenlinie `A` (Kettenregel).** Mit `Γf B C`,
`Uf`, `Sd B = d_B S` als Funktionen von `q^A` und `Hs B = S_{AB}` ist
`d/dq^A C(q, dS(q)) = (d_A C)_p + Σ Γ^{BC} d_C S S_{AB}`. -/
theorem total_derivative (Γf : Fin n → Fin n → ℝ → ℝ) (Uf : ℝ → ℝ) (Sd : Fin n → ℝ → ℝ)
    (t : ℝ) (dΓ : Fin n → Fin n → ℝ) (dU : ℝ) (Hs : Fin n → ℝ)
    (hsym : ∀ B C, Γf B C t = Γf C B t)
    (hΓ : ∀ B C, HasDerivAt (Γf B C) (dΓ B C) t) (hU : HasDerivAt Uf dU t)
    (hS : ∀ B, HasDerivAt (Sd B) (Hs B) t) :
    HasDerivAt (fun y => cfun (fun B C => Γf B C y) (Uf y) (fun B => Sd B y))
      (partialQ dΓ dU (fun B => Sd B t) + ∑ B, ∑ C, Γf B C t * Sd C t * Hs B) t := by
  have hterm : ∀ B ∈ (Finset.univ : Finset (Fin n)), ∀ C ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun y => Γf B C y * Sd B y * Sd C y)
        (dΓ B C * Sd B t * Sd C t + Γf B C t * Hs B * Sd C t + Γf B C t * Sd B t * Hs C) t := by
    intro B _ C _
    have h := ((hΓ B C).mul (hS B)).mul (hS C)
    convert h using 1
    ring
  have hsum := HasDerivAt.fun_sum (fun B hB => HasDerivAt.fun_sum (hterm B hB))
  have hfull := (hsum.const_mul (1 / 2 : ℝ)).add hU
  unfold cfun partialQ
  convert hfull using 1
  have hswap : ∑ B, ∑ C, Γf B C t * Sd B t * Hs C = ∑ B, ∑ C, Γf B C t * Sd C t * Hs B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
    rw [hsym C B]
  have hsplit : ∑ B, ∑ C, (dΓ B C * Sd B t * Sd C t + Γf B C t * Hs B * Sd C t
        + Γf B C t * Sd B t * Hs C)
      = ∑ B, ∑ C, dΓ B C * Sd B t * Sd C t + ∑ B, ∑ C, Γf B C t * Sd C t * Hs B
        + ∑ B, ∑ C, Γf B C t * Sd B t * Hs C := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [hsplit, hswap]
  ring

/-- **Ableitung der Hamilton-Jacobi-Identität.** Gilt `C(q, dS) + Q = 0` identisch entlang
der Linie, so ist `(d_A C)_p + Σ Γ^{BC} d_C S S_{AB} = -d_A Q`. -/
theorem hj_identity_derivative (Γf : Fin n → Fin n → ℝ → ℝ) (Uf Qf : ℝ → ℝ)
    (Sd : Fin n → ℝ → ℝ) (t : ℝ) (dΓ : Fin n → Fin n → ℝ) (dU dQ : ℝ) (Hs : Fin n → ℝ)
    (hsym : ∀ B C, Γf B C t = Γf C B t)
    (hΓ : ∀ B C, HasDerivAt (Γf B C) (dΓ B C) t) (hU : HasDerivAt Uf dU t)
    (hS : ∀ B, HasDerivAt (Sd B) (Hs B) t) (hQ : HasDerivAt Qf dQ t)
    (hHJ : ∀ y, cfun (fun B C => Γf B C y) (Uf y) (fun B => Sd B y) + Qf y = 0) :
    partialQ dΓ dU (fun B => Sd B t) + ∑ B, ∑ C, Γf B C t * Sd C t * Hs B = -dQ := by
  have h := (total_derivative Γf Uf Sd t dΓ dU Hs hsym hΓ hU hS).add hQ
  have hz : (fun y => cfun (fun B C => Γf B C y) (Uf y) (fun B => Sd B y) + Qf y)
      = fun _ => (0 : ℝ) := funext hHJ
  rw [hz] at h
  have h0 := h.unique (hasDerivAt_const t (0 : ℝ))
  linarith

/-- **Zweite Hamilton-Gleichung entlang der Führung.** Ist `sA = d_A S` am Punkt `q(τ)`
differenzierbar mit Hesse-Zeile `Hs`, folgt die Bahn der Führung
`dq^B/dt = N Σ_C Γ^{BC} d_C S` und gilt die abgeleitete HJ-Identität, so ist
`d/dt (d_A S)(q(t)) = -N((d_A C)_p + d_A Q)`. -/
theorem momentum_along_guidance (sA : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (q : ℝ → Fin n → ℝ) (τ : ℝ) (qdot : Fin n → ℝ) (Hs : Fin n → ℝ)
    (Γ : Fin n → Fin n → ℝ) (dS : Fin n → ℝ) (N pA dQ : ℝ)
    (hsA : HasFDerivAt sA L (q τ)) (hL : ∀ v, L v = ∑ B, Hs B * v B)
    (hq : HasDerivAt q qdot τ) (hguid : ∀ B, qdot B = N * ∑ C, Γ B C * dS C)
    (hHJ : pA + ∑ B, ∑ C, Γ B C * dS C * Hs B = -dQ) :
    HasDerivAt (fun t => sA (q t)) (-N * (pA + dQ)) τ := by
  have h := hsA.comp_hasDerivAt τ hq
  convert h using 1
  rw [hL]
  simp only [hguid]
  have e : ∑ B, Hs B * (N * ∑ C, Γ B C * dS C) = N * ∑ B, ∑ C, Γ B C * dS C * Hs B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [e]
  linear_combination (-N) * hHJ

/-- **Ein isolierter Punkt reicht nicht.** Für `n = 1`, `Γ = 1`, `U(q) = q`, `S = 0`,
`Q = 0` gilt `C(0, S'(0)) + Q(0) = 0`, aber die totale Ableitung ist `1`, nicht `-Q' = 0`. -/
theorem isolated_point_insufficient :
    cfun (fun _ _ : Fin 1 => (1 : ℝ)) 0 (fun _ => 0) + 0 = 0 ∧
      HasDerivAt (fun y : ℝ => cfun (fun _ _ : Fin 1 => (1 : ℝ)) y (fun _ => 0) + 0) 1 0 ∧
      (1 : ℝ) ≠ -0 := by
  refine ⟨by simp [cfun], ?_, by norm_num⟩
  have h : (fun y : ℝ => cfun (fun _ _ : Fin 1 => (1 : ℝ)) y (fun _ => 0) + 0) = fun y => y := by
    funext y
    simp [cfun]
  rw [h]
  exact hasDerivAt_id 0

end

end FuehrungsgraphErhaltung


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
