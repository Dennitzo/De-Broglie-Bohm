import Lean
import Mathlib
/-
Beweis: Halbmenge, Modenzählung und punktweise Vakuumvarianz
Kapitel: 4
Baut auf: keine
Aussage: Für n in Z^3 ungleich 0 hat genau einer der Vektoren n und -n eine erste nichtverschwindende positive Komponente; der Würfel max|n_j| kleiner gleich K hat (2K+1)^3 Punkte und zerfällt in Nullvektor, Halbmenge H_K und deren Negatives, sodass D_K = 1 + 2|H_K| = (2K+1)^3 reelle Moden entstehen; die unverschmierte Vakuumvarianz am Raumpunkt ist (1/2V) mal die Summe der 1/omega_n über den Würfel und für m größer 0 mindestens (2K+1)^3/(2V sqrt(3K^2+m^2)).
-/



namespace Halbmenge

noncomputable section

/-- Gitterpunkte n in Z^3. -/
abbrev Gitter := Fin 3 → ℤ

/-- Erste nichtverschwindende Komponente positiv. -/
def positiv (n : Gitter) : Prop :=
  0 < n 0 ∨ (n 0 = 0 ∧ (0 < n 1 ∨ (n 1 = 0 ∧ 0 < n 2)))

instance : DecidablePred positiv := fun n => by unfold positiv; infer_instance

/-- Würfelabschneidung max |n_j| kleiner gleich K. -/
def wuerfel (K : ℕ) : Finset Gitter :=
  Fintype.piFinset (fun _ => Finset.Icc (-(K:ℤ)) K)

/-- Halbmenge H_K. -/
def halb (K : ℕ) : Finset Gitter := (wuerfel K).filter positiv

theorem null_iff (n : Gitter) : n = 0 ↔ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h0, h1, h2⟩
    funext j
    fin_cases j <;> simp [h0, h1, h2]

/-- Genau einer von n und -n liegt in der Halbmenge. -/
theorem genau_einer (n : Gitter) (hn : n ≠ 0) : positiv n ↔ ¬ positiv (-n) := by
  rw [Ne, null_iff] at hn
  simp only [positiv, Pi.neg_apply]
  omega

theorem nicht_positiv_null : ¬ positiv 0 := by
  simp [positiv]

theorem neg_mem_wuerfel (K : ℕ) (n : Gitter) (h : n ∈ wuerfel K) : -n ∈ wuerfel K := by
  simp only [wuerfel, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at h ⊢
  intro j
  have := h j
  omega

theorem null_mem_wuerfel (K : ℕ) : (0 : Gitter) ∈ wuerfel K := by
  simp [wuerfel]

/-- Der Würfel hat (2K+1)^3 Punkte. -/
theorem wuerfel_card (K : ℕ) : (wuerfel K).card = (2*K+1)^3 := by
  simp only [wuerfel, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- Der nicht positive Teil des Würfels ist Nullvektor plus negative Halbmenge. -/
theorem rest_zerlegung (K : ℕ) :
    (wuerfel K).filter (fun n => ¬ positiv n) = insert 0 ((halb K).image (fun n => -n)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, halb]
  constructor
  · rintro ⟨hw, hp⟩
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      refine ⟨-n, ⟨neg_mem_wuerfel K n hw, ?_⟩, neg_neg n⟩
      by_contra hc
      exact hp ((genau_einer n h0).mpr hc)
  · rintro (h0 | ⟨k, ⟨hk, hpk⟩, rfl⟩)
    · subst h0
      exact ⟨null_mem_wuerfel K, nicht_positiv_null⟩
    · refine ⟨neg_mem_wuerfel K k hk, ?_⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact nicht_positiv_null hpk
      exact (genau_einer k hk0).mp hpk

theorem null_nicht_im_bild (K : ℕ) : (0 : Gitter) ∉ (halb K).image (fun n => -n) := by
  simp only [Finset.mem_image, halb, Finset.mem_filter, not_exists, not_and]
  intro k _ hk hneg
  have : k = 0 := neg_eq_zero.mp hneg
  subst this
  exact nicht_positiv_null hk

/-- Modenzählung: D_K = 1 + 2 |H_K| = (2K+1)^3. -/
theorem modenzahl (K : ℕ) : 1 + 2*(halb K).card = (2*K+1)^3 := by
  rw [← wuerfel_card, ← Finset.card_filter_add_card_filter_not (s := wuerfel K) positiv,
    rest_zerlegung, Finset.card_insert_of_notMem (null_nicht_im_bild K),
    Finset.card_image_of_injective _ neg_injective]
  simp only [halb]
  ring

/-- Summen über den Würfel zerfallen in Nullmode und Paare {n, -n} der Halbmenge. -/
theorem summe_zerlegung {M : Type*} [AddCommMonoid M] (K : ℕ) (f : Gitter → M) :
    ∑ n ∈ wuerfel K, f n = f 0 + ∑ n ∈ halb K, (f n + f (-n)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (wuerfel K) positiv, rest_zerlegung,
    Finset.sum_insert (null_nicht_im_bild K),
    Finset.sum_image (fun a _ b _ h => neg_injective h), Finset.sum_add_distrib]
  simp only [halb]
  abel

/-- Frequenz omega_n = sqrt(|n|^2 + m^2). -/
def omega (m : ℝ) (n : Gitter) : ℝ := Real.sqrt (∑ j, ((n j : ℝ))^2 + m^2)

theorem omega_neg (m : ℝ) (n : Gitter) : omega m (-n) = omega m n := by
  simp [omega]

/-- Punktweise Vakuumvarianz der reellen Basis e_0 = V^{-1/2},
e_{n,c} = sqrt(2/V) cos(n x), e_{n,s} = sqrt(2/V) sin(n x): die Summe
der e_a(x)^2/(2 omega_a) ist (1/2V) mal die Summe der 1/omega_n über den Würfel. -/
theorem vakuum_varianz (K : ℕ) (m V : ℝ) (x : Fin 3 → ℝ) :
    (1/V)/(2*omega m 0) +
      ∑ n ∈ halb K, ((2/V)*(Real.cos (∑ j, (n j : ℝ)*x j))^2 +
        (2/V)*(Real.sin (∑ j, (n j : ℝ)*x j))^2)/(2*omega m n) =
      1/(2*V) * ∑ n ∈ wuerfel K, 1/omega m n := by
  rw [summe_zerlegung, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro n _
    rw [omega_neg]
    have hcs := Real.cos_sq_add_sin_sq (∑ j, (n j : ℝ)*x j)
    have h : (2/V)*(Real.cos (∑ j, (n j : ℝ)*x j))^2 +
        (2/V)*(Real.sin (∑ j, (n j : ℝ)*x j))^2 = 2/V := by
      rw [← mul_add, hcs, mul_one]
    rw [h]
    ring

/-- Untere Schranke der unverschmierten Vakuumvarianz. -/
theorem vakuum_varianz_schranke (K : ℕ) (m V : ℝ) (hm : 0 < m) (hV : 0 < V) :
    ((2*K+1:ℝ))^3/(2*V*Real.sqrt (3*(K:ℝ)^2+m^2)) ≤
      1/(2*V) * ∑ n ∈ wuerfel K, 1/omega m n := by
  have hs : 0 < Real.sqrt (3*(K:ℝ)^2+m^2) := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ n ∈ wuerfel K, 1/Real.sqrt (3*(K:ℝ)^2+m^2) ≤ 1/omega m n := by
    intro n hn
    simp only [wuerfel, Fintype.mem_piFinset, Finset.mem_Icc] at hn
    have hj : ∀ j, ((n j : ℝ))^2 ≤ (K:ℝ)^2 := by
      intro j
      have h1 : -(K:ℤ) ≤ n j := (hn j).1
      have h2 : n j ≤ (K:ℤ) := (hn j).2
      have h1' : -(K:ℝ) ≤ (n j : ℝ) := by exact_mod_cast h1
      have h2' : (n j : ℝ) ≤ (K:ℝ) := by exact_mod_cast h2
      nlinarith
    have hsum : ∑ j, ((n j : ℝ))^2 ≤ 3*(K:ℝ)^2 := by
      simp only [Fin.sum_univ_three]
      linarith [hj 0, hj 1, hj 2]
    have hpos : 0 < omega m n := Real.sqrt_pos.mpr (by positivity)
    apply one_div_le_one_div_of_le hpos
    exact Real.sqrt_le_sqrt (by linarith)
  have hsumle := Finset.card_nsmul_le_sum (wuerfel K) (fun n => 1/omega m n)
    (1/Real.sqrt (3*(K:ℝ)^2+m^2)) hterm
  rw [wuerfel_card, nsmul_eq_mul] at hsumle
  have hc : (((2*K+1)^3 : ℕ) : ℝ) = (2*K+1:ℝ)^3 := by push_cast; ring
  rw [hc] at hsumle
  have h2V : 0 < 2*V := by positivity
  calc ((2*K+1:ℝ))^3/(2*V*Real.sqrt (3*(K:ℝ)^2+m^2))
      = 1/(2*V) * ((2*K+1:ℝ)^3 * (1/Real.sqrt (3*(K:ℝ)^2+m^2))) := by
        field_simp
    _ ≤ _ := by gcongr

end

end Halbmenge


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
