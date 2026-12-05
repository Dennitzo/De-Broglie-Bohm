import Lean
import Mathlib
/-
Beweis: Foliation aus einem zeitartigen Gesamtviererimpuls
Kapitel: 3
Baut auf: keine
Aussage: Ist der Gesamtviererimpuls P zeitartig (Signatur (-,+,+,+), also P0^2 größer als die Summe der räumlichen Quadrate), so ist jeder nichtverschwindende Tangentialvektor der Hyperflächen P·x = const raumartig, zwei verschiedene Punkte desselben Blattes sind raumartig getrennt und jeder Punkt liegt in genau einem Blatt; für einen lichtartigen Impuls enthält jedes Blatt lichtartig getrennte Punkte, und für P = 0 ist ein Blatt der ganze Raum oder leer.
-/



namespace ImpulsFoliation

open Finset

/-- Minkowski-Produkt in Signatur (-,+,+,+): Zeitkomponente t, räumliche Komponenten x. -/
def mink (t : ℝ) (x : Fin 3 → ℝ) (s : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  -(t * s) + ∑ i, x i * y i

/-- Das Blatt zum Wert c: alle Ereignisse (s, y) mit P·(s, y) = c. -/
def leaf (P0 : ℝ) (P : Fin 3 → ℝ) (c : ℝ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {e | mink P0 P e.1 e.2 = c}

theorem sum_sq_nonneg (x : Fin 3 → ℝ) : 0 ≤ ∑ i, x i ^ 2 :=
  sum_nonneg (fun i _ => sq_nonneg (x i))

theorem sum_sq_eq_zero (x : Fin 3 → ℝ) (h : ∑ i, x i ^ 2 = 0) : x = 0 := by
  funext i
  have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (mem_univ i)
  simpa using h2

/-- Kern: Tangentialvektoren eines Blattes zu zeitartigem P sind raumartig. -/
theorem tangent_spacelike (P0 v0 : ℝ) (P v : Fin 3 → ℝ)
    (hP : ∑ i, P i ^ 2 < P0 ^ 2) (htan : mink P0 P v0 v = 0)
    (hv : v0 ≠ 0 ∨ v ≠ 0) :
    0 < mink v0 v v0 v := by
  unfold mink at htan ⊢
  have hCS := sum_mul_sq_le_sq_mul_sq univ P v
  have hP0 : P0 ≠ 0 := by
    intro h0
    rw [h0] at hP
    linarith [sum_sq_nonneg P]
  have hs : ∑ i, P i * v i = P0 * v0 := by linarith
  have hvv : ∑ i, v i * v i = ∑ i, v i ^ 2 := by
    refine sum_congr rfl (fun i _ => ?_)
    ring
  rw [hvv]
  rw [hs] at hCS
  rcases lt_or_eq_of_le (sum_sq_nonneg v) with hpos | hzero
  · have hP0sq : 0 < P0 ^ 2 := by positivity
    nlinarith [sq_nonneg v0, sum_sq_nonneg P]
  · have hv0 : v = 0 := sum_sq_eq_zero v hzero.symm
    exfalso
    have hsum0 : ∑ i, P i * v i = 0 := by simp [hv0]
    have hv00 : v0 = 0 := by
      have : P0 * v0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hP0
      · exact h
    rcases hv with h | h
    · exact h hv00
    · exact h hv0

/-- Zwei verschiedene Ereignisse desselben Blattes sind raumartig getrennt. -/
theorem same_leaf_spacelike_separated (P0 c : ℝ) (P : Fin 3 → ℝ)
    (hP : ∑ i, P i ^ 2 < P0 ^ 2) (e f : ℝ × (Fin 3 → ℝ))
    (he : e ∈ leaf P0 P c) (hf : f ∈ leaf P0 P c) (hef : e ≠ f) :
    0 < mink (e.1 - f.1) (e.2 - f.2) (e.1 - f.1) (e.2 - f.2) := by
  simp only [leaf, Set.mem_setOf_eq] at he hf
  apply tangent_spacelike P0 (e.1 - f.1) P (e.2 - f.2) hP
  · unfold mink at he hf ⊢
    have hsplit : ∑ i, P i * (e.2 - f.2) i = ∑ i, P i * e.2 i - ∑ i, P i * f.2 i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [hsplit]
    linarith
  · by_contra h
    push_neg at h
    apply hef
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- Jedes Ereignis liegt in genau einem Blatt. -/
theorem leaves_partition (P0 : ℝ) (P : Fin 3 → ℝ) (e : ℝ × (Fin 3 → ℝ)) :
    ∃! c, e ∈ leaf P0 P c := by
  refine ⟨mink P0 P e.1 e.2, rfl, fun c hc => ?_⟩
  simp only [leaf, Set.mem_setOf_eq] at hc
  exact hc.symm

/-- Lichtartiger Impuls: P selbst ist tangential und lichtartig, also enthält jedes
Blatt zwei verschiedene, lichtartig getrennte Ereignisse. -/
theorem lightlike_leaf_contains_null_pair (P0 c : ℝ) (P : Fin 3 → ℝ)
    (hnull : ∑ i, P i ^ 2 = P0 ^ 2) (hne : P0 ≠ 0) (e : ℝ × (Fin 3 → ℝ))
    (he : e ∈ leaf P0 P c) :
    (e.1 + P0, e.2 + P) ∈ leaf P0 P c ∧ (e.1 + P0, e.2 + P) ≠ e ∧
      mink P0 P P0 P = 0 := by
  have hPP : mink P0 P P0 P = 0 := by
    unfold mink
    have : ∑ i, P i * P i = ∑ i, P i ^ 2 := sum_congr rfl (fun i _ => by ring)
    rw [this, hnull]
    ring
  refine ⟨?_, ?_, hPP⟩
  · simp only [leaf, Set.mem_setOf_eq] at he ⊢
    unfold mink at he hPP ⊢
    have hsplit : ∑ i, P i * (e.2 + P) i = ∑ i, P i * e.2 i + ∑ i, P i * P i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [Pi.add_apply]
      ring
    rw [hsplit]
    linarith
  · intro h
    have h1 := congrArg Prod.fst h
    simp only at h1
    exact hne (by linarith)

/-- Für P = 0 ist ein Blatt der ganze Raum (c = 0) oder leer (c ungleich 0). -/
theorem zero_momentum_no_foliation (c : ℝ) :
    (c = 0 → leaf 0 0 c = Set.univ) ∧ (c ≠ 0 → leaf 0 0 c = ∅) := by
  constructor
  · intro hc
    ext e
    simp [leaf, mink, hc]
  · intro hc
    ext e
    simp only [leaf, mink, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    simp only [zero_mul, neg_zero, Pi.zero_apply, sum_const_zero, add_zero]
    exact fun h => hc h.symm

end ImpulsFoliation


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
