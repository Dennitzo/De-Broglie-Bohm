import Lean
import Mathlib
/-
Beweis: Kleines Quantenpotential, Quantenkraft und Grenzwert hbar gegen 0 einer Gaußfamilie
Kapitel: 15
Baut auf: Basis/Polar/PolarTrennung; Basis/Polar/KnotenQuantenpotential
Aussage: Eine gleichmäßig kleine Funktion Q (|Q| ≤ δ für beliebiges δ > 0) kann eine beliebig große Ableitung haben, also kontrolliert |Q| allein nicht die Quantenkraft; für die Gaußamplitude R = exp(-x^2/(4s)) mit s > 0 und m ungleich 0 ist Q = -(hbar^2/2m)R''/R = (hbar^2/2m)(1/(2s) - x^2/(4s^2)), bei festem Zustand gehen Q und die Kraft für hbar gegen 0 gegen null, für die Zustandsfamilie s = hbar c (c ungleich 0) aber gilt Q = hbar/(4mc) - x^2/(8mc^2) mit von hbar unabhängiger Kraft x/(4mc^2) und dem Grenzwert -x^2/(8mc^2), der für x ungleich 0 nicht verschwindet.
-/



namespace QuantenpotentialGrenze

open Real Filter Topology

/-- Kleines Q kontrolliert nicht die Ableitung: zu jedem δ > 0 und jeder Schranke M gibt es
ein Q mit |Q| ≤ δ überall und |Q'(0)| > M. -/
theorem small_potential_large_force (δ M : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℝ → ℝ, ∃ D : ℝ, (∀ x, |Q x| ≤ δ) ∧ HasDerivAt Q D 0 ∧ M < |D| := by
  set K := (|M| + 1) / δ with hK
  refine ⟨fun x => δ * sin (K * x), δ * K, ?_, ?_, ?_⟩
  · intro x
    rw [abs_mul, abs_of_pos hδ]
    have := abs_sin_le_one (K * x)
    nlinarith
  · have h := ((hasDerivAt_id (0 : ℝ)).const_mul K).sin
    have h' : HasDerivAt (fun y => sin (K * y)) (cos (K * 0) * K) 0 := by
      simpa using h
    convert h'.const_mul δ using 1
    simp
  · have hδK : δ * K = |M| + 1 := by
      rw [hK]; field_simp
    rw [hδK, abs_of_pos (by positivity)]
    linarith [le_abs_self M]

/-- Erste Ableitung der Gaußamplitude. -/
theorem gauss_amp_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun y => exp (-y ^ 2 / (4 * s)))
      (-(x / (2 * s)) * exp (-x ^ 2 / (4 * s))) x := by
  have hin : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * s)) (-(x / (2 * s))) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const (4 * s)
    convert this using 1
    by_cases hs : s = 0
    · simp [hs]
    · field_simp; ring
  convert hin.exp using 1
  ring

/-- Zweite Ableitung der Gaußamplitude. -/
theorem gauss_amp_second_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun y => -(y / (2 * s)) * exp (-y ^ 2 / (4 * s)))
      ((x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * exp (-x ^ 2 / (4 * s))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * s))) (-(1 / (2 * s))) x := by
    simpa using ((hasDerivAt_id x).div_const (2 * s)).neg
  convert h1.mul (gauss_amp_hasDerivAt s x) using 1
  by_cases hs : s = 0
  · simp [hs]
  · field_simp; ring

/-- Quantenpotential der Gaußamplitude als Funktion von hbar, m, s und x. -/
noncomputable def Qgauss (hbar m s x : ℝ) : ℝ :=
  hbar ^ 2 / (2 * m) * (1 / (2 * s) - x ^ 2 / (4 * s ^ 2))

/-- Q = -(hbar^2/2m) R''/R für die Gaußamplitude, wobei R'' über die Ableitungen bestimmt ist. -/
theorem gauss_quantum_potential (hbar m s x R2 : ℝ)
    (hR2 : HasDerivAt (fun y => -(y / (2 * s)) * exp (-y ^ 2 / (4 * s))) R2 x) :
    -(hbar ^ 2 / (2 * m)) * (R2 / exp (-x ^ 2 / (4 * s))) = Qgauss hbar m s x := by
  rw [hR2.unique (gauss_amp_second_hasDerivAt s x)]
  have he : exp (-x ^ 2 / (4 * s)) ≠ 0 := (exp_pos _).ne'
  unfold Qgauss
  field_simp
  ring

/-- Ortsableitung von Q (die Quantenkraft ist ihr Negatives). -/
theorem Qgauss_hasDerivAt (hbar m s x : ℝ) :
    HasDerivAt (fun y => Qgauss hbar m s y) (-(hbar ^ 2 / (2 * m)) * (x / (2 * s ^ 2))) x := by
  unfold Qgauss
  have h := (((hasDerivAt_pow 2 x).div_const (4 * s ^ 2)).const_sub (1 / (2 * s))).const_mul
    (hbar ^ 2 / (2 * m))
  convert h using 1
  by_cases hs : s = 0
  · simp [hs]
  · field_simp; ring

/-- Fester Zustand: Q geht für hbar gegen 0 gegen null. -/
theorem fixed_state_potential_limit (m s x : ℝ) :
    Tendsto (fun hbar => Qgauss hbar m s x) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun hbar => Qgauss hbar m s x) := by
    unfold Qgauss; fun_prop
  simpa [Qgauss] using hc.tendsto 0

/-- Fester Zustand: auch die Kraft geht für hbar gegen 0 gegen null. -/
theorem fixed_state_force_limit (m s x : ℝ) :
    Tendsto (fun hbar => -(hbar ^ 2 / (2 * m)) * (x / (2 * s ^ 2))) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun hbar : ℝ => -(hbar ^ 2 / (2 * m)) * (x / (2 * s ^ 2))) := by
    fun_prop
  simpa using hc.tendsto 0

/-- Zustandsfamilie s = hbar c: Q = hbar/(4mc) - x^2/(8mc^2). -/
theorem family_potential (hbar m c x : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    Qgauss hbar m (hbar * c) x = hbar / (4 * m * c) - x ^ 2 / (8 * m * c ^ 2) := by
  unfold Qgauss
  by_cases hm : m = 0
  · simp [hm]
  · field_simp; ring

/-- Zustandsfamilie: die Ortsableitung von Q ist von hbar unabhängig. -/
theorem family_force (hbar m c x : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun y => Qgauss hbar m (hbar * c) y) (-(x / (4 * m * c ^ 2))) x := by
  convert Qgauss_hasDerivAt hbar m (hbar * c) x using 1
  by_cases hm : m = 0
  · simp [hm]
  · field_simp; ring

/-- Zustandsfamilie: der Grenzwert von Q für hbar gegen 0 ist -x^2/(8mc^2). -/
theorem family_potential_limit (m c x : ℝ) (hc : c ≠ 0) :
    Tendsto (fun hbar => Qgauss hbar m (hbar * c) x) (𝓝[≠] 0)
      (𝓝 (-(x ^ 2 / (8 * m * c ^ 2)))) := by
  have hcont : Continuous (fun hbar : ℝ => hbar / (4 * m * c) - x ^ 2 / (8 * m * c ^ 2)) := by
    fun_prop
  have hlim : Tendsto (fun hbar : ℝ => hbar / (4 * m * c) - x ^ 2 / (8 * m * c ^ 2)) (𝓝[≠] 0)
      (𝓝 (-(x ^ 2 / (8 * m * c ^ 2)))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with hbar hh
  exact (family_potential hbar m c x hh hc).symm

/-- Der Grenzwert der Familie verschwindet für x, m, c ungleich 0 nicht. -/
theorem family_limit_ne_zero (m c x : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) :
    -(x ^ 2 / (8 * m * c ^ 2)) ≠ 0 := by
  have : x ^ 2 / (8 * m * c ^ 2) ≠ 0 := by positivity
  exact neg_ne_zero.mpr this

/-- Die von hbar unabhängige Kraft der Familie verschwindet für x, m, c ungleich 0 nicht. -/
theorem family_force_ne_zero (m c x : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) :
    -(x / (4 * m * c ^ 2)) ≠ 0 := by
  have : x / (4 * m * c ^ 2) ≠ 0 := by positivity
  exact neg_ne_zero.mpr this

end QuantenpotentialGrenze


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
