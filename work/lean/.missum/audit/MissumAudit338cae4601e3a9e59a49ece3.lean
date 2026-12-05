import Lean
import Mathlib
/-
Beweis: Kausaler Charakter von Randnormalen und Randstücken
Kapitel: 5
Baut auf: keine
Aussage: In der Signatur (-,+,+,+) steht eine zeitartige Einheitsnormale (ε = n_μn^μ = -1) auf einer raumartigen Randhyperfläche, das heißt jeder zu ihr orthogonale Vektor hat nichtnegative Norm und Norm null nur als Nullvektor, während zu einer raumartigen Einheitsnormale (ε = +1) ein zeitartiger orthogonaler Vektor existiert, die Randhyperfläche also zeitartig ist.
-/



/-!
Randnormalen (Abschnitte 5.1 und 5.5)

Komponenten in einem Minkowski-Rahmen: `n = (n0, n1, n2, n3)`,
`η(u, v) = -u0 v0 + u1 v1 + u2 v2 + u3 v3`. Die Vorzeichenwahl des
GHY-Terms je Randstück ist Konvention und nicht Gegenstand dieser Datei;
bewiesen wird die Zuordnung von `ε` zum Charakter der Randhyperfläche.
-/

namespace RandNormalen

/-- Die Minkowski-Form in Signatur `(-,+,+,+)`. -/
def eta (u0 u1 u2 u3 v0 v1 v2 v3 : ℝ) : ℝ := -u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3

/-- **Zeitartige Einheitsnormale, raumartiger Rand:** Ist `η(n,n) = -1` und `η(n,v) = 0`,
so ist `η(v,v) ≥ 0`. -/
theorem timelike_normal_tangent_nonneg (n0 n1 n2 n3 v0 v1 v2 v3 : ℝ)
    (hn : eta n0 n1 n2 n3 n0 n1 n2 n3 = -1) (hv : eta n0 n1 n2 n3 v0 v1 v2 v3 = 0) :
    v1 ^ 2 + v2 ^ 2 + v3 ^ 2 ≤ n0 ^ 2 * eta v0 v1 v2 v3 v0 v1 v2 v3 ∧
      0 ≤ eta v0 v1 v2 v3 v0 v1 v2 v3 := by
  unfold eta at *
  have hn0 : n0 ^ 2 = 1 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 := by linarith
  have hv0 : n0 * v0 = n1 * v1 + n2 * v2 + n3 * v3 := by linarith
  have hcs : (n1 * v1 + n2 * v2 + n3 * v3) ^ 2
      ≤ (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    nlinarith [sq_nonneg (n1 * v2 - n2 * v1), sq_nonneg (n1 * v3 - n3 * v1),
      sq_nonneg (n2 * v3 - n3 * v2)]
  have key : v1 ^ 2 + v2 ^ 2 + v3 ^ 2
      ≤ n0 ^ 2 * (-v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) := by
    have e : n0 ^ 2 * (-v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
        = -(n0 * v0) ^ 2 + n0 ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by ring
    rw [e, hv0, hn0]
    nlinarith [hcs]
  refine ⟨key, ?_⟩
  have hpos : 0 < n0 ^ 2 := by nlinarith [sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
  have hs : 0 ≤ v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by positivity
  by_contra hneg
  rw [not_le] at hneg
  have : n0 ^ 2 * (-v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) < 0 := mul_neg_of_pos_of_neg hpos hneg
  linarith

/-- Ein zur zeitartigen Einheitsnormale orthogonaler Vektor der Norm null ist null:
die Randhyperfläche ist raumartig, nicht lichtartig. -/
theorem timelike_normal_tangent_null (n0 n1 n2 n3 v0 v1 v2 v3 : ℝ)
    (hn : eta n0 n1 n2 n3 n0 n1 n2 n3 = -1) (hv : eta n0 n1 n2 n3 v0 v1 v2 v3 = 0)
    (h0 : eta v0 v1 v2 v3 v0 v1 v2 v3 = 0) :
    v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by
  have hk := (timelike_normal_tangent_nonneg n0 n1 n2 n3 v0 v1 v2 v3 hn hv).1
  rw [h0, mul_zero] at hk
  have h1 : v1 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
  have h2 : v2 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
  have h3 : v3 = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
  unfold eta at hn hv
  subst h1 h2 h3
  have hn0 : n0 ≠ 0 := by
    intro h
    subst h
    nlinarith [sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
  have : n0 * v0 = 0 := by linarith
  exact ⟨(mul_eq_zero.mp this).resolve_left hn0, rfl, rfl, rfl⟩

/-- **Raumartige Einheitsnormale, zeitartiger Rand:** Ist `η(n,n) = +1`, so ist
`v = (|n|^2, n0 n1, n0 n2, n0 n3)` orthogonal zu `n` und zeitartig. -/
theorem spacelike_normal_timelike_tangent (n0 n1 n2 n3 : ℝ)
    (hn : eta n0 n1 n2 n3 n0 n1 n2 n3 = 1) :
    let s := n1 ^ 2 + n2 ^ 2 + n3 ^ 2
    eta n0 n1 n2 n3 s (n0 * n1) (n0 * n2) (n0 * n3) = 0 ∧
      eta s (n0 * n1) (n0 * n2) (n0 * n3) s (n0 * n1) (n0 * n2) (n0 * n3) < 0 := by
  intro s
  unfold eta at *
  have hs : s = 1 + n0 ^ 2 := by simp only [s]; linarith
  constructor
  · simp only [s]
    ring
  · have e : -s * s + n0 * n1 * (n0 * n1) + n0 * n2 * (n0 * n2) + n0 * n3 * (n0 * n3)
        = -s := by
      have : n0 * n1 * (n0 * n1) + n0 * n2 * (n0 * n2) + n0 * n3 * (n0 * n3) = n0 ^ 2 * s := by
        simp only [s]
        ring
      linear_combination this + (-s) * hs
    rw [e, hs]
    nlinarith [sq_nonneg n0]

end RandNormalen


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
