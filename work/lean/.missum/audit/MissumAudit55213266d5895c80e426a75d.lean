import Lean
import Mathlib
/-
Beweis: Flussform Ω = ι_𝒥ε, ihre Kontraktionen, Pullback auf den Uhrenquerschnitt und Flussmaß
Kapitel: 9
Baut auf: NFelder/Bounce/UhrstromKette; NFelder/GenericCurrent
Aussage: Mit Ω(X_1,…,X_n) = det[𝒥, X_1,…,X_n] auf ℝ^{n+1} gilt ι_𝒥Ω = 0 für jedes n; für n = 1 ist Ω = 𝒥^αdφ - 𝒥^φdα = -dF für die Flussmarke F; für n = 2 sind die Komponenten Ω(e_1,e_2) = 𝒥^α, Ω(e_0,e_2) = -𝒥^{φ^1}, Ω(e_0,e_1) = 𝒥^{φ^2}, der Pullback auf {φ^1 = τ} ist -𝒥^{φ^1}dα∧dφ^2 (am Strom (0, 0,7, c) der Wert -0,7), ι_VΩ = 0 für jedes zu 𝒥 parallele V = s𝒥, und die invariante Formel dΩ(e_0,e_1,e_2) = Σ_i(-1)^i∂_iΩ(…) ergibt genau die Divergenz ∂_α𝒥^α + ∂_{φ^1}𝒥^{φ^1} + ∂_{φ^2}𝒥^{φ^2}; für n = 1 ist das Flussmaß ν(τ) = ∫_{α_-(τ)}^{α_+(τ)}𝒥^φ(α,τ)dα bei stetigem 𝒥^φ ≥ m > 0 endlich mit ν ≥ m(α_+ - α_-) > 0, und besitzt 𝒥^φ eine Flussmarke F mit ∂_αF = 𝒥^φ, die längs der seitlichen Randbahnen konstant ist, so ist ν(τ_1) = ν(τ_2).
-/



open Real

namespace FlussformN

noncomputable section

/-- Flussform Ω(X_1,…,X_n) = det[𝒥, X_1,…,X_n] (Spalten). -/
def Omega {n : ℕ} (J : Fin (n + 1) → ℝ) (X : Fin n → Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.of fun r c => (Fin.cons J X : Fin (n + 1) → Fin (n + 1) → ℝ) c r).det

/-- ι_𝒥Ω = 0: die zweifache Kontraktion mit demselben Feld verschwindet, für jedes n. -/
theorem iota_self {k : ℕ} (J : Fin (k + 2) → ℝ) (Y : Fin k → Fin (k + 2) → ℝ) :
    Omega J (Fin.cons J Y) = 0 := by
  unfold Omega
  apply Matrix.det_zero_of_column_eq (i := 0) (j := 1) (by simp)
  intro r
  simp

/-- n = 1: Ω = 𝒥^α dφ - 𝒥^φ dα, also Ω(∂_α) = -𝒥^φ = -∂_αF und Ω(∂_φ) = 𝒥^α = -∂_φF
für die Flussmarke mit ∂_αF = 𝒥^φ, ∂_φF = -𝒥^α, d. h. Ω = -dF. -/
theorem one_form (J : Fin 2 → ℝ) :
    Omega J ![![1, 0]] = -J 1 ∧ Omega J ![![0, 1]] = J 0 := by
  have c0 : ∀ X : Fin 1 → Fin 2 → ℝ, (Fin.cons J X : Fin 2 → Fin 2 → ℝ) 0 = J := fun _ => rfl
  have c1 : ∀ X : Fin 1 → Fin 2 → ℝ, (Fin.cons J X : Fin 2 → Fin 2 → ℝ) 1 = X 0 := fun _ => rfl
  constructor <;>
  · unfold Omega
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, c0, c1]
    simp

/-- Ausgeschriebene Determinante für n = 2. -/
theorem omega_two (J X0 X1 : Fin 3 → ℝ) :
    Omega J ![X0, X1] = J 0 * X0 1 * X1 2 - J 0 * X1 1 * X0 2 - X0 0 * J 1 * X1 2
      + X0 0 * X1 1 * J 2 + X1 0 * J 1 * X0 2 - X1 0 * X0 1 * J 2 := by
  unfold Omega
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have c0 : (Fin.cons J ![X0, X1] : Fin 3 → Fin 3 → ℝ) 0 = J := rfl
  have c1 : (Fin.cons J ![X0, X1] : Fin 3 → Fin 3 → ℝ) 1 = X0 := rfl
  have c2 : (Fin.cons J ![X0, X1] : Fin 3 → Fin 3 → ℝ) 2 = X1 := rfl
  rw [c0, c1, c2]

/-- Komponenten für n = 2 (Koordinaten α, φ¹, φ²). -/
theorem components_two (J : Fin 3 → ℝ) :
    Omega J ![![0, 1, 0], ![0, 0, 1]] = J 0 ∧
      Omega J ![![1, 0, 0], ![0, 0, 1]] = -J 1 ∧
      Omega J ![![1, 0, 0], ![0, 1, 0]] = J 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [omega_two]
    simp

/-- Pullback auf {φ¹ = τ}: Ω(∂_α, ∂_{φ²}) = -𝒥^{φ¹}; am Strom (0, 0,7, c) gleich -0,7. -/
theorem pullback_sign (c : ℝ) :
    Omega ![0, 0.7, c] ![![1, 0, 0], ![0, 0, 1]] = -0.7 := by
  rw [(components_two ![0, 0.7, c]).2.1]
  simp

/-- ι_VΩ = 0 für V = s𝒥 (geführtes Feld parallel zum Maßstrom), n = 2. -/
theorem iota_parallel (J W : Fin 3 → ℝ) (s : ℝ) :
    Omega J ![s • J, W] = 0 := by
  rw [omega_two]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **dΩ = (∂_A𝒥^A)ε**, n = 2, über die invariante Formel auf Koordinatenvektoren:
dΩ(e_0,e_1,e_2) = ∂_0Ω(e_1,e_2) - ∂_1Ω(e_0,e_2) + ∂_2Ω(e_0,e_1). -/
theorem exterior_derivative_two (J0 J1 J2 : ℝ → ℝ → ℝ → ℝ) (a b c d0 d1 d2 : ℝ)
    (h0 : HasDerivAt (fun s => J0 s b c) d0 a) (h1 : HasDerivAt (fun s => J1 a s c) d1 b)
    (h2 : HasDerivAt (fun s => J2 a b s) d2 c) :
    HasDerivAt (fun s => Omega ![J0 s b c, J1 s b c, J2 s b c] ![![0, 1, 0], ![0, 0, 1]]) d0 a ∧
      HasDerivAt (fun s => Omega ![J0 a s c, J1 a s c, J2 a s c] ![![1, 0, 0], ![0, 0, 1]])
        (-d1) b ∧
      HasDerivAt (fun s => Omega ![J0 a b s, J1 a b s, J2 a b s] ![![1, 0, 0], ![0, 1, 0]]) d2 c ∧
      d0 - (-d1) + d2 = d0 + d1 + d2 := by
  refine ⟨?_, ?_, ?_, by ring⟩
  · have hf : (fun s => Omega ![J0 s b c, J1 s b c, J2 s b c] ![![0, 1, 0], ![0, 0, 1]])
        = fun s => J0 s b c := by
      funext s; rw [(components_two _).1]; simp
    rw [hf]; exact h0
  · have hf : (fun s => Omega ![J0 a s c, J1 a s c, J2 a s c] ![![1, 0, 0], ![0, 0, 1]])
        = fun s => -J1 a s c := by
      funext s; rw [(components_two _).2.1]; simp
    rw [hf]; exact h1.neg
  · have hf : (fun s => Omega ![J0 a b s, J1 a b s, J2 a b s] ![![1, 0, 0], ![0, 1, 0]])
        = fun s => J2 a b s := by
      funext s; rw [(components_two _).2.2]; simp
    rw [hf]; exact h2

/-- Flussmaß n = 1: bei stetigem 𝒥^φ ≥ m > 0 auf [α_-, α_+] mit α_- < α_+ gilt
ν ≥ m(α_+ - α_-) > 0 (und ν ist als Integral einer stetigen Funktion endlich). -/
theorem flux_measure_pos (Jp : ℝ → ℝ) (am ap m : ℝ) (hlt : am < ap) (hm : 0 < m)
    (hc : ContinuousOn Jp (Set.Icc am ap)) (hlow : ∀ x ∈ Set.Icc am ap, m ≤ Jp x) :
    0 < m * (ap - am) ∧ m * (ap - am) ≤ ∫ x in am..ap, Jp x := by
  refine ⟨mul_pos hm (by linarith), ?_⟩
  have hint : IntervalIntegrable Jp MeasureTheory.volume am ap :=
    (hc.mono (by rw [Set.uIcc_of_le hlt.le])).intervalIntegrable
  have h := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hint hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- Flussmaßerhaltung n = 1: Mit ∂_αF = 𝒥^φ ist ν(τ) = F(α_+(τ),τ) - F(α_-(τ),τ); ist F längs
der seitlichen Randbahnen konstant, so ist ν(τ_1) = ν(τ_2). -/
theorem flux_measure_conserved (F : ℝ → ℝ → ℝ) (Jp : ℝ → ℝ → ℝ) (am ap : ℝ → ℝ) (τ1 τ2 : ℝ)
    (hF : ∀ τ, ∀ x, HasDerivAt (fun a => F a τ) (Jp x τ) x)
    (hint : ∀ τ, IntervalIntegrable (fun x => Jp x τ) MeasureTheory.volume (am τ) (ap τ))
    (hplus : F (ap τ1) τ1 = F (ap τ2) τ2) (hminus : F (am τ1) τ1 = F (am τ2) τ2) :
    ∫ x in am τ1..ap τ1, Jp x τ1 = ∫ x in am τ2..ap τ2, Jp x τ2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF τ1 x) (hint τ1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF τ2 x) (hint τ2), hplus, hminus]

end

end FlussformN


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
