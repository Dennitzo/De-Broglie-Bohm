import Lean
import Mathlib
/-
Beweis: Kanonische Kommutatoren, Projektionskern und Feldführung im Modenraum
Kapitel: 4
Baut auf: Quantenfeld/Moden/TorusOrthonormal; Quantenfeld/Moden/FeldLegendre
Aussage: Mit p_b = -i d/dq_b gilt [q_a, p_b] = i delta_ab auf differenzierbaren Wellenfunktionen; aus kanonischen Modenkommutatoren folgt [phi_K(x), pi_K(y)] = i Summe e_a(x) e_a(y) = i delta_K(x,y), und dieser Kern reproduziert jede Modenfunktion; für orthonormale Moden ist die Ortsführung d_t Phi_K = Summe (dS/dq_a) e_a äquivalent zur Modenführung dq_a/dt = dS/dq_a.
-/



namespace ModenOperatoren

open MeasureTheory Complex

noncomputable section

/-- Kanonischer Kommutator auf der Linie in Richtung b: g(s) = F(q + s e_b).
Für a = b ergibt sich i g(0), für a ungleich b null. -/
theorem kanonischer_kommutator {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (a b : ι)
    (g : ℝ → ℂ) (hg : DifferentiableAt ℝ g 0) :
    ((q a : ℝ) : ℂ) * (-I * deriv g 0) -
        (-I * deriv (fun s : ℝ => (((q + (Pi.single b s : ι → ℝ)) a : ℝ) : ℂ) * g s) 0) =
      if a = b then I * g 0 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hl : HasDerivAt (fun s : ℝ => (((q + (Pi.single a s : ι → ℝ)) a : ℝ) : ℂ)) 1 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).const_add (q a)).ofReal_comp
      simpa using h
    have hd : HasDerivAt (fun s : ℝ => (((q + (Pi.single a s : ι → ℝ)) a : ℝ) : ℂ) * g s)
        (1 * g 0 + (((q + (Pi.single a 0 : ι → ℝ)) a : ℝ) : ℂ) * deriv g 0) 0 :=
      hl.mul hg.hasDerivAt
    rw [hd.deriv]
    simp
    ring
  · have hc : (fun s : ℝ => (((q + (Pi.single b s : ι → ℝ)) a : ℝ) : ℂ) * g s) =
        fun s => ((q a : ℝ) : ℂ) * g s := by
      funext s
      simp [hab]
    rw [hc, deriv_const_mul _ hg, if_neg hab]
    ring

/-- Feldkommutator aus kanonischen Modenkommutatoren in einer beliebigen
komplexen Operatoralgebra A. -/
theorem feld_kommutator {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
    (Q P : ι → A) (ex ey : ι → ℝ)
    (hkan : ∀ a b, Q a * P b - P b * Q a = if a = b then I • (1 : A) else 0) :
    (∑ a, (ex a : ℂ) • Q a) * (∑ b, (ey b : ℂ) • P b) -
        (∑ b, (ey b : ℂ) • P b) * (∑ a, (ex a : ℂ) • Q a) =
      ((∑ a, ex a * ey a : ℝ) : ℂ) • (I • (1 : A)) := by
  have key : ∀ a b, (ex a : ℂ) • Q a * (ey b : ℂ) • P b - (ey b : ℂ) • P b * (ex a : ℂ) • Q a =
      ((ex a : ℂ) * (ey b : ℂ)) • (Q a * P b - P b * Q a) := by
    intro a b
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (ey b : ℂ)]
  have e2 : (∑ b, (ey b : ℂ) • P b) * (∑ a, (ex a : ℂ) • Q a) =
      ∑ a, ∑ b, (ey b : ℂ) • P b * (ex a : ℂ) • Q a := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [Finset.sum_mul_sum, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, key, hkan]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_smul]
  push_cast
  rfl

/-- Der Projektionskern delta_K(x,y) = Summe e_a(x) e_a(y) reproduziert jede Modenfunktion. -/
theorem projektionskern {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (e : ι → X → ℝ)
    (hint : ∀ a b, Integrable (fun y => e a y * e b y) μ)
    (hortho : ∀ a b, ∫ y, e a y * e b y ∂μ = if a = b then 1 else 0)
    (x : X) (b : ι) :
    ∫ y, (∑ a, e a x * e a y) * e b y ∂μ = e b x := by
  have hrw : (fun y => (∑ a, e a x * e a y) * e b y) =
      fun y => ∑ a, e a x * (e a y * e b y) := by
    funext y; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hrw, integral_finsetSum]
  · simp_rw [integral_const_mul, hortho]
    simp
  · intro a _
    exact (hint a b).const_mul _

/-- Projektion einer Modensumme auf die Mode b. -/
theorem projektion {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (e : ι → X → ℝ) (c : ι → ℝ)
    (hint : ∀ a b, Integrable (fun y => e a y * e b y) μ)
    (hortho : ∀ a b, ∫ y, e a y * e b y ∂μ = if a = b then 1 else 0) (b : ι) :
    ∫ y, (∑ a, c a * e a y) * e b y ∂μ = c b := by
  have hrw : (fun y => (∑ a, c a * e a y) * e b y) =
      fun y => ∑ a, c a * (e a y * e b y) := by
    funext y; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hrw, integral_finsetSum]
  · simp_rw [integral_const_mul, hortho]
    simp
  · intro a _
    exact (hint a b).const_mul _

/-- Endliche funktionale Ableitung im projizierten Modenraum. -/
def funktionalAbleitung {X ι : Type*} [Fintype ι] (dS : ι → ℝ) (e : ι → X → ℝ) (x : X) : ℝ :=
  ∑ a, dS a * e a x

/-- Zeitableitung des tatsächlichen Felds Phi_K(x,t) = Summe q_a(t) e_a(x). -/
theorem feld_zeitableitung {X ι : Type*} [Fintype ι] (q : ι → ℝ → ℝ) (v : ι → ℝ)
    (e : ι → X → ℝ) (x : X) (t : ℝ) (hq : ∀ a, HasDerivAt (q a) (v a) t) :
    HasDerivAt (fun u => ∑ a, q a u * e a x) (∑ a, v a * e a x) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hq a).mul_const (e a x))
  simpa using h

/-- Für orthonormale Moden ist die Führung in Ortsdarstellung äquivalent zur
Modenführung dq_a/dt = dS/dq_a. -/
theorem fuehrung_aequivalent {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (e : ι → X → ℝ) (v dS : ι → ℝ)
    (hint : ∀ a b, Integrable (fun y => e a y * e b y) μ)
    (hortho : ∀ a b, ∫ y, e a y * e b y ∂μ = if a = b then 1 else 0) :
    (∀ x, ∑ a, v a * e a x = funktionalAbleitung dS e x) ↔ ∀ a, v a = dS a := by
  constructor
  · intro h b
    rw [← projektion μ e v hint hortho b, ← projektion μ e dS hint hortho b]
    congr 1
    funext y
    rw [h y]
    rfl
  · intro h x
    unfold funktionalAbleitung
    simp_rw [h]

end

end ModenOperatoren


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
