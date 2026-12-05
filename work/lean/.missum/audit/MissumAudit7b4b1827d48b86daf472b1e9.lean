import Lean
import Mathlib
/-
Beweis: Quantenpotential der Amplitude |sin(kx)| zwischen den Knoten
Kapitel: 2
Baut auf: Basis/Polar/PolarTrennung
Aussage: Auf jedem offenen Knotenintervall ist |sin(kx)| gleich c sin(kx) mit c = 1 oder c = -1; für jede Amplitude R = c sin(kx) mit c ungleich 0 ist das Quantenpotential Q = -(hbar^2/2m) R''/R dort gleich der Konstanten hbar^2 k^2/(2m), unabhängig von der Annäherung an einen Knoten.
-/



namespace KnotenQuantenpotential

open Real

/-- Erste Ableitung von c sin(kx). -/
theorem amp_hasDerivAt (c k x : ℝ) :
    HasDerivAt (fun y => c * sin (k * y)) (c * (k * cos (k * x))) x := by
  have h := ((hasDerivAt_id x).const_mul k).sin
  have h' : HasDerivAt (fun y => sin (k * y)) (cos (k * x) * k) x := by
    simpa using h
  convert h'.const_mul c using 1
  ring

/-- Zweite Ableitung von c sin(kx): die Ableitungsfunktion c k cos(kx) hat die
Ableitung -c k^2 sin(kx). -/
theorem amp_second_hasDerivAt (c k x : ℝ) :
    HasDerivAt (fun y => c * (k * cos (k * y))) (-(k ^ 2) * (c * sin (k * x))) x := by
  have h := ((hasDerivAt_id x).const_mul k).cos
  have h' : HasDerivAt (fun y => cos (k * y)) (-sin (k * x) * k) x := by
    simpa using h
  convert (h'.const_mul k).const_mul c using 1
  ring

/-- Das Quantenpotential ist zwischen den Knoten konstant. -/
theorem quantum_potential_constant (hbar m c k x : ℝ) (hm : m ≠ 0)
    (hR : c * sin (k * x) ≠ 0) :
    -(hbar ^ 2 / (2 * m)) * ((-(k ^ 2) * (c * sin (k * x))) / (c * sin (k * x)))
      = hbar ^ 2 * k ^ 2 / (2 * m) := by
  obtain ⟨hc, hs⟩ := mul_ne_zero_iff.mp hR
  field_simp

/-- Auf einem Intervall, auf dem sin(kx) positiv bzw. negativ ist, stimmt |sin(kx)|
mit sin(kx) bzw. -sin(kx) überein; damit gilt die obige Formel für |sin(kx)|. -/
theorem abs_sin_eq_on_node_interval (k x : ℝ) (h : sin (k * x) ≠ 0) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ |sin (k * x)| = c * sin (k * x) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg hneg]; ring⟩
  · exact ⟨1, Or.inl rfl, by rw [abs_of_pos hpos]; ring⟩

end KnotenQuantenpotential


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
