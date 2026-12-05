import Lean
import Mathlib
/-
Beweis: Die Master-Klammer {M,M} = 0 ist kein Schließungsnachweis
Kapitel: 21
Baut auf: keine
Aussage: Für jede Funktion M auf dem Phasenraum mit Koordinaten (x, p) verschwindet die Poisson-Klammer {M,M} allein wegen der Antisymmetrie; für die Einzelconstraints C1 = p und C2 = x mit dem Master M = C1^2 + C2^2, dessen Nullstellenmenge genau die gemeinsame Constraintfläche ist, gilt dagegen {C1,C2} = -1, und diese Klammer ist keine Kombination f C1 + g C2 der Constraints, die Einzelconstraints schließen also nicht, obwohl {M,M} = 0 gilt.
-/



noncomputable section

namespace MasterKlammerGrenze

/-- Partielle Ableitung nach `x` bei festem `p`. -/
def dx (f : ℝ → ℝ → ℝ) (x p : ℝ) : ℝ := deriv (fun y => f y p) x

/-- Partielle Ableitung nach `p` bei festem `x`. -/
def dp (f : ℝ → ℝ → ℝ) (x p : ℝ) : ℝ := deriv (fun q => f x q) p

/-- Kanonische Poisson-Klammer `{f,g} = f_x g_p - f_p g_x`. -/
def pb (f g : ℝ → ℝ → ℝ) (x p : ℝ) : ℝ := dx f x p * dp g x p - dp f x p * dx g x p

/-- Antisymmetrie der Klammer. -/
theorem pb_antisymm (f g : ℝ → ℝ → ℝ) (x p : ℝ) : pb f g x p = -pb g f x p := by
  unfold pb
  ring

/-- **Master-Klammer:** `{M,M} = 0` für jede Funktion `M`, ohne jede Voraussetzung. -/
theorem master_self (M : ℝ → ℝ → ℝ) (x p : ℝ) : pb M M x p = 0 := by
  unfold pb
  ring

/-- Erster Einzelconstraint `C1 = p`. -/
def C1 (_x p : ℝ) : ℝ := p

/-- Zweiter Einzelconstraint `C2 = x`. -/
def C2 (x _p : ℝ) : ℝ := x

/-- Master-Constraint `M = C1^2 + C2^2`. -/
def master (x p : ℝ) : ℝ := C1 x p ^ 2 + C2 x p ^ 2

/-- Die Nullstellen des Masters sind genau die gemeinsame Constraintfläche. -/
theorem master_zero_iff (x p : ℝ) : master x p = 0 ↔ C1 x p = 0 ∧ C2 x p = 0 := by
  unfold master C1 C2
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg p]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- Die Einzelklammer `{C1,C2} = -1`. -/
theorem pb_C1_C2 (x p : ℝ) : pb C1 C2 x p = -1 := by
  unfold pb dx dp C1 C2
  simp

/-- Die Einzelconstraints schließen nicht: `{C1,C2}` ist keine Kombination `f C1 + g C2`. -/
theorem not_closed :
    ¬ ∃ f g : ℝ → ℝ → ℝ, ∀ x p, pb C1 C2 x p = f x p * C1 x p + g x p * C2 x p := by
  rintro ⟨f, g, h⟩
  have h0 := h 0 0
  rw [pb_C1_C2] at h0
  simp [C1, C2] at h0

/-- **Grenze:** `{M,M} = 0` gilt, obwohl die Einzelconstraints nicht schließen. -/
theorem master_no_closure_proof :
    (∀ x p, pb master master x p = 0) ∧
      ¬ ∃ f g : ℝ → ℝ → ℝ, ∀ x p, pb C1 C2 x p = f x p * C1 x p + g x p * C2 x p :=
  ⟨fun x p => master_self master x p, not_closed⟩

end MasterKlammerGrenze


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
