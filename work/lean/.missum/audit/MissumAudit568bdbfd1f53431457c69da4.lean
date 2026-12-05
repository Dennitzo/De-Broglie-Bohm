import Lean
import Mathlib
/-
Beweis: Polarzerlegung des Constraintoperators mit Maßdichte
Kapitel: 6
Baut auf: Basis/Polar/PolarAbleitungen; GeometrieFeld/Quantenstruktur/KonfigurationsMassdichte
Aussage: Für Psi = R exp(i S/hbar) und M^{AB} = rho Gamma^{AB} symmetrisch ist entlang jeder Koordinatenrichtung A die Ableitung von M^{AB} d_B Psi gleich exp(i S/hbar) mal (d_A(M^{AB} d_B R) + (i/hbar) d_A(M^{AB} R d_B S) + (i/hbar) M^{AB} d_B R d_A S - M^{AB} R d_A S d_B S/hbar^2), nach Summation über A mit dem Mischterm (i/hbar) M^{AB} d_A R d_B S; mit hbar, rho, R ungleich 0 ist C Psi = 0 genau dann, wenn der Realteil die Hamilton-Jacobi-Gleichung (1/2)Gamma^{AB} d_A S d_B S + U + Q = 0 mit Q = -(hbar^2/(2 rho R)) d_A(rho Gamma^{AB} d_B R) und der Imaginärteil d_A(rho R^2 Gamma^{AB} d_B S) = 0 ergibt; die Phase ist bei R ungleich 0 bis auf Vielfache von 2 pi hbar eindeutig und bei R = 0 beliebig.
-/



namespace KonfigurationsPolarzerlegung

open Complex

noncomputable section

variable {n : ℕ}

/-- Der Phasenfaktor `exp(i S/hbar)` entlang einer Koordinatenlinie. -/
def phase (hbar : ℝ) (S : ℝ → ℝ) (y : ℝ) : ℂ := cexp (I * (S y : ℂ) / (hbar : ℂ))

theorem phase_hasDerivAt (hbar : ℝ) (S : ℝ → ℝ) (t dS : ℝ) (hS : HasDerivAt S dS t) :
    HasDerivAt (phase hbar S) (I / (hbar : ℂ) * (dS : ℂ) * phase hbar S t) t := by
  have h1 : HasDerivAt (fun y => (S y : ℂ)) (dS : ℂ) t := hS.ofReal_comp
  have h2 : HasDerivAt (fun y => I * (S y : ℂ) / (hbar : ℂ)) (I * (dS : ℂ) / (hbar : ℂ)) t :=
    (h1.const_mul I).div_const (hbar : ℂ)
  unfold phase
  convert h2.cexp using 1
  ring

/-- Erste Ableitung in Richtung `B`: `d_B Psi = (d_B R + (i/hbar) R d_B S) exp(i S/hbar)`. -/
theorem psi_hasDerivAt (hbar : ℝ) (R S : ℝ → ℝ) (t dR dS : ℝ)
    (hR : HasDerivAt R dR t) (hS : HasDerivAt S dS t) :
    HasDerivAt (fun y => (R y : ℂ) * phase hbar S y)
      (((dR : ℂ) + I / (hbar : ℂ) * (R t : ℂ) * (dS : ℂ)) * phase hbar S t) t := by
  have h := hR.ofReal_comp.mul (phase_hasDerivAt hbar S t dS hS)
  convert h using 1
  ring

/-- **Ableitung des Flusses in Richtung `A`.** Entlang der Koordinatenlinie `A` seien
`M B = M^{AB}`, `dR B = d_B R`, `dS B = d_B S`; `X B` und `Y B` sind die Ableitungen von
`M^{AB} d_B R` und `M^{AB} R d_B S` nach `q^A`. -/
theorem flux_hasDerivAt (hbar : ℝ) (A : Fin n) (R S : ℝ → ℝ) (M dR dS : Fin n → ℝ → ℝ)
    (t : ℝ) (X Y : Fin n → ℝ)
    (hS : HasDerivAt S (dS A t) t)
    (hX : ∀ B, HasDerivAt (fun y => M B y * dR B y) (X B) t)
    (hY : ∀ B, HasDerivAt (fun y => M B y * R y * dS B y) (Y B) t) :
    HasDerivAt
      (fun y => ∑ B, (M B y : ℂ) *
        (((dR B y : ℂ) + I / (hbar : ℂ) * (R y : ℂ) * (dS B y : ℂ)) * phase hbar S y))
      (phase hbar S t * ∑ B, ((X B : ℂ) + I / (hbar : ℂ) * (Y B : ℂ)
          + I / (hbar : ℂ) * ((M B t * dR B t * dS A t : ℝ) : ℂ)
          - ((M B t * R t * dS A t * dS B t : ℝ) : ℂ) / (hbar : ℂ) ^ 2)) t := by
  have hP := phase_hasDerivAt hbar S t (dS A t) hS
  have hterm : ∀ B ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun y => (((M B y * dR B y : ℝ) : ℂ)
          + I / (hbar : ℂ) * ((M B y * R y * dS B y : ℝ) : ℂ)) * phase hbar S y)
        (((X B : ℂ) + I / (hbar : ℂ) * (Y B : ℂ)) * phase hbar S t
          + ((((M B t * dR B t : ℝ) : ℂ)
              + I / (hbar : ℂ) * ((M B t * R t * dS B t : ℝ) : ℂ)))
            * (I / (hbar : ℂ) * ((dS A t : ℝ) : ℂ) * phase hbar S t)) t := by
    intro B _
    have hF := (hX B).ofReal_comp.add ((hY B).ofReal_comp.const_mul (I / (hbar : ℂ)))
    exact hF.mul hP
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  · funext y
    refine Finset.sum_congr rfl (fun B _ => ?_)
    push_cast
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    push_cast
    linear_combination (-((M B t : ℂ) * (R t : ℂ) * (dS B t : ℂ) * (dS A t : ℂ)
      * phase hbar S t / (hbar : ℂ) ^ 2)) * I_sq

/-- Symmetrie der Kontraktion: `Σ M^{AB} u_B v_A = Σ M^{AB} u_A v_B`. -/
theorem sym_swap (M : Fin n → Fin n → ℝ) (hM : ∀ A B, M A B = M B A) (u v : Fin n → ℝ) :
    ∑ A, ∑ B, M A B * u B * v A = ∑ A, ∑ B, M A B * u A * v B := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [hM B A]

/-- **Summierte Entwicklung.** Summiert man die Richtungsformeln über `A`, so wird der
Mischterm mit symmetrischem `M` zu `(i/hbar) M^{AB} d_A R d_B S`; das ist die Formel
der Publikation für `d_A(ϱ Γ^{AB} d_B Psi)`. -/
theorem divergence_expansion (hbar : ℝ) (e : ℂ) (R : ℝ) (M X Y : Fin n → Fin n → ℝ)
    (hM : ∀ A B, M A B = M B A) (dR dS : Fin n → ℝ) :
    ∑ A, e * ∑ B, ((X A B : ℂ) + I / (hbar : ℂ) * (Y A B : ℂ)
        + I / (hbar : ℂ) * ((M A B * dR B * dS A : ℝ) : ℂ)
        - ((M A B * R * dS A * dS B : ℝ) : ℂ) / (hbar : ℂ) ^ 2)
      = e * ((((∑ A, ∑ B, X A B : ℝ)) : ℂ) + I / (hbar : ℂ) * (((∑ A, ∑ B, Y A B : ℝ)) : ℂ)
        + I / (hbar : ℂ) * (((∑ A, ∑ B, M A B * dR A * dS B : ℝ)) : ℂ)
        - (((R * ∑ A, ∑ B, M A B * dS A * dS B : ℝ)) : ℂ) / (hbar : ℂ) ^ 2) := by
  have hK := sym_swap M hM dR dS
  have hP : ∑ A, ∑ B, M A B * R * dS A * dS B = R * ∑ A, ∑ B, M A B * dS A * dS B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun B _ => by ring)
  rw [← hK, ← hP, ← Finset.mul_sum]
  congr 1
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]

/-- **Trennung in Real- und Imaginärteil.** Mit `X = d_A(ϱΓ^{AB} d_B R)`,
`YK = d_A(ϱΓ^{AB} R d_B S) + ϱΓ^{AB} d_A R d_B S` und `T = Γ^{AB} d_A S d_B S`
(so dass `ϱ Γ^{AB} R d_A S d_B S = ϱ R T`) ist
`e^{-iS/hbar} C Psi = -(hbar^2/(2ϱ))(X + (i/hbar) YK - ϱ R T/hbar^2) + U R`; das
verschwindet genau dann, wenn `T/2 + U + Q = 0` mit `Q = -hbar^2 X/(2ϱR)` und `YK = 0`. -/
theorem polar_separation (hbar rho R U X YK T : ℝ) (hh : hbar ≠ 0) (hr : rho ≠ 0)
    (hR : R ≠ 0) :
    (-(((hbar ^ 2 : ℝ) : ℂ) / (2 * (rho : ℂ))) *
        ((X : ℂ) + I / (hbar : ℂ) * (YK : ℂ) - ((rho * R * T : ℝ) : ℂ) / (hbar : ℂ) ^ 2)
        + ((U * R : ℝ) : ℂ) = 0)
      ↔ (T / 2 + U + (-(hbar ^ 2) / (2 * rho * R) * X) = 0 ∧ YK = 0) := by
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hrc : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hexpr : -(((hbar ^ 2 : ℝ) : ℂ) / (2 * (rho : ℂ))) *
        ((X : ℂ) + I / (hbar : ℂ) * (YK : ℂ) - ((rho * R * T : ℝ) : ℂ) / (hbar : ℂ) ^ 2)
        + ((U * R : ℝ) : ℂ)
      = ((R * (T / 2 + U + (-(hbar ^ 2) / (2 * rho * R) * X)) : ℝ) : ℂ)
        + I * ((-(hbar / (2 * rho)) * YK : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [hexpr, Complex.ext_iff]
  simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, sub_zero,
    add_im, mul_im, one_mul, zero_add, zero_re, zero_im, mul_zero, add_zero]
  have hc : -(hbar / (2 * rho)) ≠ 0 := by
    have : hbar / (2 * rho) ≠ 0 := div_ne_zero hh (mul_ne_zero two_ne_zero hr)
    exact neg_ne_zero.mpr this
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_left hR, (mul_eq_zero.mp h2).resolve_left hc⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- Kinetischer Term: aus `M^{AB} = ϱ Γ^{AB}` folgt `Σ M^{AB} S_A S_B = ϱ Σ Γ^{AB} S_A S_B`. -/
theorem kinetic_density (rho : ℝ) (M Γ : Fin n → Fin n → ℝ) (hMG : ∀ A B, M A B = rho * Γ A B)
    (dS : Fin n → ℝ) :
    ∑ A, ∑ B, M A B * dS A * dS B = rho * ∑ A, ∑ B, Γ A B * dS A * dS B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun B _ => by rw [hMG]; ring)

/-- **Kontinuitätsdichte.** Entlang Richtung `A` ist
`d_A(M^{AB} R^2 d_B S) = R d_A(M^{AB} R d_B S) + d_A R · M^{AB} R d_B S`. -/
theorem density_flux_hasDerivAt (R : ℝ → ℝ) (MB dSB : ℝ → ℝ) (t dRA Y : ℝ)
    (hR : HasDerivAt R dRA t) (hY : HasDerivAt (fun y => MB y * R y * dSB y) Y t) :
    HasDerivAt (fun y => MB y * R y ^ 2 * dSB y)
      (R t * Y + dRA * (MB t * R t * dSB t)) t := by
  have h := hR.fun_mul hY
  convert h using 1
  · funext y
    ring
  · ring

/-- Summiert: `Σ_A Σ_B (R Y_{AB} + d_A R M^{AB} R d_B S) = R (Σ Y + Σ M^{AB} d_A R d_B S)`,
also ist die Divergenz von `ϱ R^2 Γ^{AB} d_B S` gleich `R · YK`. -/
theorem density_divergence (R : ℝ) (M Y : Fin n → Fin n → ℝ) (dR dS : Fin n → ℝ) :
    ∑ A, ∑ B, (R * Y A B + dR A * (M A B * R * dS B))
      = R * ((∑ A, ∑ B, Y A B) + ∑ A, ∑ B, M A B * dR A * dS B) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun B _ => by ring)

/-- **Phase bei `R ≠ 0`:** stimmen zwei Polardarstellungen überein, so unterscheiden sich
die Phasen um ein ganzzahliges Vielfaches von `2π hbar`. -/
theorem phase_unique (hbar R S S' : ℝ) (hh : hbar ≠ 0) (hR : R ≠ 0)
    (h : (R : ℂ) * cexp (I * (S : ℂ) / (hbar : ℂ)) = (R : ℂ) * cexp (I * (S' : ℂ) / (hbar : ℂ))) :
    ∃ k : ℤ, S' = S + 2 * Real.pi * hbar * k := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have he := mul_left_cancel₀ hRc h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨-k, ?_⟩
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h2 : (S : ℂ) = (S' : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * (hbar : ℂ)) := by
    have h3 := congrArg (fun z => z * (hbar : ℂ) / I) hk
    simp only at h3
    field_simp at h3
    linear_combination h3
  have h4 : S = S' + k * (2 * Real.pi * hbar) := by exact_mod_cast h2
  push_cast
  linarith

/-- **Phase an Nullstellen:** bei `R = 0` liefert jede Phase dieselbe Wellenfunktion. -/
theorem phase_arbitrary_at_node (hbar S S' : ℝ) :
    ((0 : ℝ) : ℂ) * cexp (I * (S : ℂ) / (hbar : ℂ))
      = ((0 : ℝ) : ℂ) * cexp (I * (S' : ℂ) / (hbar : ℂ)) := by
  simp

end

end KonfigurationsPolarzerlegung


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
