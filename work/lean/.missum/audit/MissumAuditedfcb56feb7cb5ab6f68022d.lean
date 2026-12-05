import Lean
import Mathlib
/-
Beweis: Lineare Constraints aus Killing-Feldern im verallgemeinerten Bohmschen Gleichungssystem (Satz 7)
Kapitel: 22
Baut auf: Funktional/Synthese/KovarianteBewegung; Funktional/Synthese/KovariantePolarzerlegung; Funktional/Synthese/KovarianteAequivarianz
Aussage: In endlicher Dimension n mit symmetrischer inverser Metrik G^{AB}, Inverser g_{AB} (G g = 1) und einem Killing-Feld K (K_{A;B} + K_{B;A} = 0 mit K_{A;B} = g_{AC} K^C_{;B}) ist K divergenzfrei, K^A_{;A} = 0, bei d_A mu = mu Gamma^B_{BA} also auch mu^{-1} d_A(mu K^A) = 0; aus K(R) + (i/hbar) R K(S) = 0 mit R ungleich 0 folgen K(R) = K(S) = 0; dann ist nabla_A(R^2 K^A) = 0, ein Shiftanteil lambda K ändert die Kontinuitätsgleichung nicht, und G-Orthogonalität g_{AB} K^A u^B = K^A P_A = 0 gilt für a = 0; entlang jeder Bahn gilt d/ds(K^A P_A) = K^A D u_A/ds, mit Satz 4 also d/ds(K^A P_A) = K^A(-d_A W - d_s a_A + F_{AB} u^B + d_A h), und K^A P_A ist bei K(W) = 0, statischem a, iota_K F = 0 und d_A h = 0 erhalten; die Kommutatoren der Operatoren -i hbar K_a^A d_A sind -i hbar mal die Operatoren der Lie-Klammern, K vertauscht mit invariantem U, die Drehfelder auf R^3 erfüllen [K_x, K_y] = -K_z und lassen Zentralpotentiale invariant, und d_alpha ist für M = (e^{3 alpha}/beta) eta nur homothetisch, d_alpha M = 3 M.
-/



/-!
Punktweise Fassung von Satz 7 in Kapitel 22. Die kovariante Ableitung des Killing-Felds wird
als Jet `nK B A = K^A_{;B} = d_B K^A + Gamma^A_{BC} K^C` übergeben. Nicht formalisiert sind die
Vertauschung eines Killing-Felds mit dem Laplace-Beltrami-Operator (Teil 1 von Satz 7, sie
braucht dritte Ableitungen der Metrik) und die Flussaussage über die Projektion auf den
Quotienten (Teil 3, zweiter Satz).
-/

namespace KillingConstraints

open Complex

noncomputable section

variable {n : ℕ}

/-- Zyklische Vertauschung dreifacher Summen. -/
theorem cyc3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

/-- Umkehrung der Reihenfolge dreifacher Summen. -/
theorem rev3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- **Killing-Felder sind divergenzfrei:** `K^A_{;A} = G^{AB} K_{B;A} = 0`. -/
theorem killing_divergence_free (G g : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (hinv : ∀ A C, ∑ B, G A B * g B C = if A = C then 1 else 0)
    (nK : Fin n → Fin n → ℝ)
    (hK : ∀ A B, ∑ C, g A C * nK B C + ∑ C, g B C * nK A C = 0) :
    ∑ A, nK A A = 0 := by
  set Kl : Fin n → Fin n → ℝ := fun B A => ∑ C, g B C * nK A C with hKl
  have h1 : ∑ A, nK A A = ∑ A, ∑ B, G A B * Kl B A := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    have : ∑ B, G A B * Kl B A = ∑ C, (∑ B, G A B * g B C) * nK A C := by
      simp only [hKl, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun B _ => ?_))
      ring
    rw [this]
    simp_rw [hinv]
    simp
  have h2 : ∑ A, ∑ B, G A B * Kl B A = -∑ A, ∑ B, G A B * Kl B A := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    have hk : Kl A B = -Kl B A := by
      have := hK A B
      simp only [hKl]
      linarith
    rw [hG B A, hk]
    ring
  rw [h1]
  linarith

/-- Dichteform: Bei `d_A mu = mu Gamma^B_{BA}` ist `mu^{-1} d_A(mu K^A) = K^A_{;A}`. -/
theorem density_divergence (μ : ℝ) (hμ : μ ≠ 0) (dμ K : Fin n → ℝ)
    (dK : Fin n → Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (hdμ : ∀ A, dμ A = μ * ∑ B, Γ B B A) :
    (∑ A, (dμ A * K A + μ * dK A A)) / μ = ∑ A, (dK A A + ∑ C, Γ A A C * K C) := by
  have h : ∑ A, dμ A * K A = μ * ∑ A, ∑ C, Γ A A C * K C := by
    simp_rw [hdμ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun C _ => ?_))
    ring
  rw [div_eq_iff hμ, Finset.sum_add_distrib, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Teil 2:** Aus `K(Psi) = (K(R) + (i/hbar) R K(S)) e = 0` mit `e ≠ 0`, `R ≠ 0` folgen
`K(R) = 0` und `K(S) = 0`. -/
theorem killing_polar (hb R KR KS : ℝ) (hh : hb ≠ 0) (hR : R ≠ 0) (e : ℂ) (he : e ≠ 0)
    (h : ((KR : ℂ) + I / (hb : ℂ) * (R : ℂ) * (KS : ℂ)) * e = 0) :
    KR = 0 ∧ KS = 0 := by
  have h1 : (KR : ℂ) + I / (hb : ℂ) * (R : ℂ) * (KS : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right he
  have h2 : (KR : ℂ) + I * ((R * KS / hb : ℝ) : ℂ) = 0 := by
    rw [← h1]
    push_cast
    ring
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  refine ⟨hre, ?_⟩
  rcases him with h3 | h3
  · rcases h3 with h4 | h4
    · exact absurd h4 hR
    · exact h4
  · exact absurd h3 hh

/-- Kontinuität entlang `K`: `mu^{-1} d_A(mu R^2 K^A) = 2 R K(R) + R^2 mu^{-1} d_A(mu K^A)`,
also `0` bei `K(R) = 0` und divergenzfreiem `K`. -/
theorem killing_continuity (μ R : ℝ) (K dR dμK : Fin n → ℝ)
    (hKR : ∑ A, K A * dR A = 0) (hdiv : ∑ A, dμK A = 0) :
    (∑ A, (μ * (2 * R * dR A) * K A + R ^ 2 * dμK A)) / μ = 0 := by
  have e : ∑ A, (μ * (2 * R * dR A) * K A + R ^ 2 * dμK A)
      = 2 * μ * R * ∑ A, K A * dR A + R ^ 2 * ∑ A, dμK A := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring
  rw [e, hKR, hdiv]
  simp

/-- **Teil 3, Kontinuität:** Ein Shiftanteil `lambda K` ändert die Divergenz nicht:
`nabla(R^2(N u + lambda K)) = N nabla(R^2 u) + lambda nabla(R^2 K) = N nabla(R^2 u)`. -/
theorem shift_continuity (N lam divRu divRK : ℝ) (hK : divRK = 0) :
    N * divRu + lam * divRK = N * divRu := by
  rw [hK, mul_zero, add_zero]

/-- **Teil 2, Orthogonalität:** Mit `u^B = G^{BC} P_C` und `g G = 1` ist
`g_{AB} K^A u^B = K^A P_A`. -/
theorem orthogonality (G g : Fin n → Fin n → ℝ)
    (hinv : ∀ A C, ∑ B, g A B * G B C = if A = C then 1 else 0) (K P : Fin n → ℝ) :
    ∑ A, ∑ B, g A B * K A * (∑ C, G B C * P C) = ∑ A, K A * P A := by
  refine Finset.sum_congr rfl (fun A _ => ?_)
  have : ∑ B, g A B * K A * (∑ C, G B C * P C) = K A * ∑ C, (∑ B, g A B * G B C) * P C := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun B _ => ?_))
    ring
  rw [this]
  simp_rw [hinv]
  simp

/-- **Teil 4, Kern:** Entlang der Bahn ist
`d/ds(K^A P_A) = (u^B d_B K^A) P_A + K^A dP_A/ds = K^A (dP_A/ds - Gamma^C_{BA} u^B P_C)`,
falls `P_A = g_{AC} u^C`, `K^A_{;B} = d_B K^A + Gamma^A_{BC} K^C` und `K` Killing ist. -/
theorem killing_momentum_derivative (g : Fin n → Fin n → ℝ) (hg : ∀ A B, g A B = g B A)
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (K u P dPds : Fin n → ℝ) (dK nK : Fin n → Fin n → ℝ)
    (hnK : ∀ B A, nK B A = dK B A + ∑ C, Γ A B C * K C)
    (hP : ∀ A, P A = ∑ C, g A C * u C)
    (hK : ∀ A B, ∑ C, g A C * nK B C + ∑ C, g B C * nK A C = 0) :
    ∑ A, ((∑ B, u B * dK B A) * P A + K A * dPds A)
      = ∑ A, K A * (dPds A - ∑ B, ∑ C, Γ C B A * u B * P C) := by
  set Kl : Fin n → Fin n → ℝ := fun C B => ∑ A, g C A * nK B A with hKl
  have hanti : ∀ C B, Kl C B = -Kl B C := by
    intro C B
    have := hK C B
    simp only [hKl]
    linarith
  -- Killing-Anteil verschwindet
  have hzero : ∑ A, (∑ B, u B * nK B A) * P A = 0 := by
    have e1 : ∑ A, (∑ B, u B * nK B A) * P A = ∑ B, ∑ C, u B * u C * Kl C B := by
      have l : ∑ A, (∑ B, u B * nK B A) * P A
          = ∑ A, ∑ B, ∑ C, u B * u C * (g C A * nK B A) := by
        simp_rw [hP, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ =>
          Finset.sum_congr rfl (fun C _ => ?_)))
        rw [hg A C]
        ring
      rw [l, cyc3]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
      rw [hKl, Finset.mul_sum]
    have e2 : ∑ B, ∑ C, u B * u C * Kl C B = -∑ B, ∑ C, u B * u C * Kl C B := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      rw [hanti B C]
      ring
    rw [e1]
    linarith
  have hsplit : ∑ A, (∑ B, u B * dK B A) * P A
      = ∑ A, (∑ B, u B * nK B A) * P A - ∑ A, (∑ B, ∑ C, u B * Γ A B C * K C) * P A := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← sub_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hnK B A, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  have hΓ : ∑ A, (∑ B, ∑ C, u B * Γ A B C * K C) * P A
      = ∑ A, K A * ∑ B, ∑ C, Γ C B A * u B * P C := by
    have l1 : ∑ A, (∑ B, ∑ C, u B * Γ A B C * K C) * P A
        = ∑ A, ∑ B, ∑ C, u B * Γ A B C * K C * P A := by
      simp_rw [Finset.sum_mul]
    have r1 : ∑ A, K A * ∑ B, ∑ C, Γ C B A * u B * P C
        = ∑ A, ∑ B, ∑ C, K A * (Γ C B A * u B * P C) := by
      simp_rw [Finset.mul_sum]
    rw [l1, r1, rev3]
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun B _ =>
      Finset.sum_congr rfl (fun A _ => by ring)))
  have hfin : ∑ A, K A * (dPds A - ∑ B, ∑ C, Γ C B A * u B * P C)
      = ∑ A, K A * dPds A - ∑ A, K A * ∑ B, ∑ C, Γ C B A * u B * P C := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring
  rw [Finset.sum_add_distrib, hsplit, hzero, hΓ, hfin]
  ring

/-- **Teil 4:** Mit Satz 4, `D u_A/ds = -d_A W - d_s a_A + F_{AB} u^B + d_A h`, ist
`d/ds(K^A P_A) = K^A(-d_A W - d_s a_A + F_{AB} u^B + d_A h)`; bei `K(W) = 0`, statischem
`a`, `K^A F_{AB} = 0` und `d_A h = 0` ist `K^A P_A` erhalten. -/
theorem killing_conservation (K Du dW ast dh u : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (hS4 : ∀ A, Du A = -dW A - ast A + ∑ B, F A B * u B + dh A)
    (hW : ∑ A, K A * dW A = 0) (ha : ∀ A, ast A = 0)
    (hF : ∀ B, ∑ A, K A * F A B = 0) (hh : ∀ A, dh A = 0) :
    ∑ A, K A * Du A = 0 := by
  have e : ∑ A, K A * Du A = -∑ A, K A * dW A + ∑ B, (∑ A, K A * F A B) * u B := by
    simp_rw [hS4, ha, hh]
    have : ∑ B, (∑ A, K A * F A B) * u B = ∑ A, K A * ∑ B, F A B * u B := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => by ring))
    rw [this, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A _ => by ring)
  rw [e, hW]
  simp [hF]

/-- **Teil 1, Abschluss:** Für Vektorfelder `X`, `Y` mit Jets `dX B A = d_B X^A` und eine
Funktion mit symmetrischen zweiten Ableitungen ist
`X(Y f) - Y(X f) = [X, Y]^A d_A f` mit `[X, Y]^A = X^B d_B Y^A - Y^B d_B X^A`;
die Operatoren `-i hbar X` erfüllen daher `[X^, Y^] = -i hbar [X, Y]^`. -/
theorem commutator_first_order (X Y df : Fin n → ℝ) (dX dY ddf : Fin n → Fin n → ℝ)
    (hf : ∀ A B, ddf A B = ddf B A) :
    ∑ A, X A * ∑ B, (dY A B * df B + Y B * ddf A B)
        - ∑ A, Y A * ∑ B, (dX A B * df B + X B * ddf A B)
      = ∑ B, (∑ A, (X A * dY A B - Y A * dX A B)) * df B := by
  have s : ∑ A, X A * ∑ B, Y B * ddf A B = ∑ A, Y A * ∑ B, X B * ddf A B := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => by rw [hf B A]; ring))
  have e1 : ∑ A, X A * ∑ B, (dY A B * df B + Y B * ddf A B)
      = ∑ A, X A * ∑ B, dY A B * df B + ∑ A, X A * ∑ B, Y B * ddf A B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A _ => by rw [Finset.sum_add_distrib, mul_add])
  have e2 : ∑ A, Y A * ∑ B, (dX A B * df B + X B * ddf A B)
      = ∑ A, Y A * ∑ B, dX A B * df B + ∑ A, Y A * ∑ B, X B * ddf A B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A _ => by rw [Finset.sum_add_distrib, mul_add])
  have e3 : ∑ B, (∑ A, (X A * dY A B - Y A * dX A B)) * df B
      = ∑ A, X A * ∑ B, dY A B * df B - ∑ A, Y A * ∑ B, dX A B * df B := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => by ring))
  rw [e1, e2, e3, s]
  ring

/-- Drehfelder auf `R^3`: lineare Felder `K_x = (0,-z,y)`, `K_y = (z,0,-x)`, `K_z = (-y,x,0)`. -/
def Lx : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def Ly : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def Lz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- Lie-Klammer linearer Felder `X = M x`, `Y = N x`: `[X, Y] = (N M - M N) x`;
für die Drehfelder gilt `[K_x, K_y] = -K_z` (T7.8). -/
theorem so3_bracket : Ly * Lx - Lx * Ly = -Lz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lx, Ly, Lz]

/-- Antisymmetrische lineare Felder lassen `|x|^2` invariant: `K(|x|^2) = 2 x . (L x) = 0`;
Zentralpotentiale `V(|x|^2)` sind daher invariant (T7.9). -/
theorem central_invariant (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : Matrix.transpose L = -L) (x : Fin 3 → ℝ) :
    ∑ i, x i * (L.mulVec x) i = 0 := by
  have h : ∀ i j, L i j + L j i = 0 := by
    intro i j
    have := congrFun (congrFun hL j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination x 0 * x 1 * h 0 1 + x 0 * x 2 * h 0 2 + x 1 * x 2 * h 1 2
    + x 0 ^ 2 / 2 * h 0 0 + x 1 ^ 2 / 2 * h 1 1 + x 2 ^ 2 / 2 * h 2 2

theorem rotations_antisymmetric : Matrix.transpose Lx = -Lx ∧ Matrix.transpose Ly = -Ly
    ∧ Matrix.transpose Lz = -Lz := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Lx, Ly, Lz])

/-- Minisuperspace: `d_alpha` ist nur homothetisch, `d_alpha (e^{3 alpha}/beta) = 3 e^{3 alpha}/beta`
(T7.12); `L_{d_alpha} M = 3 M ≠ 0`. -/
theorem alpha_homothety (β α : ℝ) :
    HasDerivAt (fun y => Real.exp (3 * y) / β) (3 * (Real.exp (3 * α) / β)) α := by
  have h := ((hasDerivAt_id α).const_mul 3).exp.div_const β
  convert h using 1
  simp only [id, mul_one]
  ring

end

end KillingConstraints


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
