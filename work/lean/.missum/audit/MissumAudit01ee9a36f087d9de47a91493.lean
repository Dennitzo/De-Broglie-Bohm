import Lean
import Mathlib
/-
Beweis: Jacobi-Identität und Linearität der eindimensionalen Smearing-Klammer
Kapitel: 16
Baut auf: GeometrieFeld/ADM/ZwangsstrukturADM
Aussage: Für Testfunktionen N, M auf einer Linie, deren erste Ableitungen N', M' wieder differenzierbar sind, hat X(N, M) = N M' - M N' die Ableitung N M'' - M N''; die Klammer ist antisymmetrisch, im ersten Argument additiv (X(N + δn, M) - X(N, M) = X(δn, M)) und homogen, und sie erfüllt punktweise die Jacobi-Identität X(X(N,M),K) + X(X(M,K),N) + X(X(K,N),M) = 0; eine Aussage über die dreidimensionale Hyperflächen-Deformationsalgebra mit metrikabhängigen Strukturfunktionen oder über deren Quantenversion ist damit nicht verbunden.
-/



namespace SmearingKlammer

/-- Smearing-Klammer auf 1-Jets: X(N, M) = N M' - M N'. -/
def X (n n' m m' : ℝ) : ℝ := n * m' - m * n'

/-- Ableitung der Klammer: (N M' - M N')' = N M'' - M N''. -/
theorem bracket_deriv (N M N' M' N'' M'' : ℝ → ℝ) (x : ℝ)
    (hN : HasDerivAt N (N' x) x) (hM : HasDerivAt M (M' x) x)
    (hN' : HasDerivAt N' (N'' x) x) (hM' : HasDerivAt M' (M'' x) x) :
    HasDerivAt (fun y => X (N y) (N' y) (M y) (M' y)) (N x * M'' x - M x * N'' x) x := by
  have h := (hN.mul hM').sub (hM.mul hN')
  unfold X
  convert h using 1
  ring

theorem antisymm (n n' m m' : ℝ) : X n n' m m' = -X m m' n n' := by
  unfold X
  ring

/-- Kontrolle J3: die Variation im ersten Argument ist wieder die Smearing-Form. -/
theorem linear_left (n n' d d' m m' : ℝ) :
    X (n + d) (n' + d') m m' - X n n' m m' = X d d' m m' := by
  unfold X
  ring

theorem homogeneous_left (c n n' m m' : ℝ) : X (c * n) (c * n') m m' = c * X n n' m m' := by
  unfold X
  ring

/-- Kontrolle J1: Jacobi-Identität, wobei die Ableitung der inneren Klammer nach
`bracket_deriv` eingesetzt ist. -/
theorem jacobi (n n' n'' m m' m'' k k' k'' : ℝ) :
    X (X n n' m m') (n * m'' - m * n'') k k'
      + X (X m m' k k') (m * k'' - k * m'') n n'
      + X (X k k' n n') (k * n'' - n * k'') m m' = 0 := by
  unfold X
  ring

end SmearingKlammer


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
