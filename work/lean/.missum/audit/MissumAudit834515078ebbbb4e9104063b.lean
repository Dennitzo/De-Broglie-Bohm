import Lean
import Mathlib
/-
Beweis: Tangentialität des punktweisen Impulsconstraints im K=2-Fluss am Ausgangspunkt
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/ZweiModenDynamik; Funktional/Modenturm/ZweiModen/ZweiModenSektor; Funktional/Modenturm/ZweiModen/ImpulsquadratischeBohm
Aussage: Mit den Gradienten des Ausgangspunkts (K_C = -1/18, {C_1,H} = 0, {C_2,H} = 1/27 + lambda/7776, Ableitung von H nach p_k gleich 2/3, Ableitung von C_1 nach p_k gleich -1/6, von C_2 nach p_k gleich 0) ist die Dirac-Bewegung k-Punkt = {k,H} + {k,C_1}{C_2,H}/K_C - {k,C_2}{C_1,H}/K_C = 7/9 + lambda/2592; für s_4 = 2 B P_B + 2 k p_k folgt am Punkt B = P_B = k = 0, p_k = 1/3 die Rate (2/3) k-Punkt = 14/27 + lambda/3888 ungleich 0; die Ergänzung P -> P + eps sin 3theta ändert r = P'/3 - P alpha' - p phi' mit alpha' = A cos - 2B sin 2theta punktweise um eps cos 3theta - (eps A/2)(sin 4theta + sin 2theta) + eps B (cos theta - cos 5theta); mit s_2-Punkt = 0, A-Punkt = -14/9 - lambda/1296 und eps = 1/9 sind die Raten der ergänzten Koeffizienten s_2 - eps A/2 und s_4 - eps A/2 gleich 7/81 + lambda/23328 und 49/81 + 7 lambda/23328, beide ungleich 0 für lambda >= 0; ist f(tau(s)) die Komponente in der Uhrzeit mit dtau/ds = -P_0 ungleich 0, so ist ihre tau-Rate die s-Rate geteilt durch -P_0.
-/



namespace Tangentialitaet

def klammer (fx fp gx gp : Fin 6 → ℝ) : ℝ := ∑ i, (fx i * gp i - fp i * gx i)

/-- Gradienten am Ausgangspunkt in der Reihenfolge (a_0, A, B, c, q, k) bzw. der Impulse. -/
noncomputable def C1x (P0 : ℝ) : Fin 6 → ℝ := ![0, -(P0 / 2), 2 / 3, 0, -(2 / 3), 0]
noncomputable def C1p : Fin 6 → ℝ := ![0, 1 / 3, 0, -(1 / 6), 0, -(1 / 6)]
noncomputable def C2x (P0 : ℝ) : Fin 6 → ℝ := ![0, -(1 / 3), P0, 0, 0, 1]
noncomputable def C2p : Fin 6 → ℝ := ![0, 0, -(2 / 3), 0, -(1 / 6), 0]
noncomputable def Hx (P0 m lam Ha0 : ℝ) : Fin 6 → ℝ :=
  ![Ha0, 2 * P0, -(5 / 3) + 1 / 72 - m ^ 2 / 24 - lam / 2592, 0, (1 + m ^ 2) / 6 + lam / 432, 0]
noncomputable def Hp (P0 : ℝ) : Fin 6 → ℝ := ![-P0, -(4 / 3), 0, 1, 0, 2 / 3]

theorem k_punkt (P0 m lam Ha0 : ℝ) :
    let KC := klammer (C1x P0) C1p (C2x P0) C2p
    let C1H := klammer (C1x P0) C1p (Hx P0 m lam Ha0) (Hp P0)
    let C2H := klammer (C2x P0) C2p (Hx P0 m lam Ha0) (Hp P0)
    KC = -(1 / 18) ∧ C1H = 0 ∧ C2H = 1 / 27 + lam / 7776 ∧
    Hp P0 5 + (C1p 5 * C2H - C2p 5 * C1H) / KC = 7 / 9 + lam / 2592 := by
  intro KC C1H C2H
  have hK : KC = -(1 / 18) := by
    simp [KC, klammer, Fin.sum_univ_succ, C1x, C1p, C2x, C2p]
    norm_num
  have h1 : C1H = 0 := by
    simp [C1H, klammer, Fin.sum_univ_succ, C1x, C1p, Hx, Hp]
    ring
  have h2 : C2H = 1 / 27 + lam / 7776 := by
    simp [C2H, klammer, Fin.sum_univ_succ, C2x, C2p, Hx, Hp]
    ring
  refine ⟨hK, h1, h2, ?_⟩
  rw [hK, h1, h2]
  simp [Hp, C1p, C2p]
  ring

/-- Rate von s_4 = 2 B P_B + 2 k p_k am Ausgangspunkt. -/
theorem s4_rate (B PB k pk : ℝ → ℝ) (B' PB' pk' lam s0 : ℝ)
    (hB : HasDerivAt B B' s0) (hPB : HasDerivAt PB PB' s0)
    (hk : HasDerivAt k (7 / 9 + lam / 2592) s0) (hpk : HasDerivAt pk pk' s0)
    (h0 : B s0 = 0) (h1 : PB s0 = 0) (h2 : k s0 = 0) (h3 : pk s0 = 1 / 3) :
    HasDerivAt (fun s => 2 * B s * PB s + 2 * k s * pk s) (14 / 27 + lam / 3888) s0 := by
  have h := ((hB.const_mul 2).mul hPB).add ((hk.const_mul 2).mul hpk)
  convert h using 1
  rw [h0, h1, h2, h3]
  ring

theorem s4_rate_ne (lam : ℝ) (hl : 0 ≤ lam) : 14 / 27 + lam / 3888 ≠ 0 := by
  have : 0 < 14 / 27 + lam / 3888 := by positivity
  exact this.ne'

/-- Wirkung der Ergänzung eps sin 3theta auf das Residual. -/
theorem ergaenzung (ε A B θ : ℝ) :
    HasDerivAt (fun t => ε * Real.sin (3 * t)) (3 * ε * Real.cos (3 * θ)) θ ∧
    1 / 3 * (3 * ε * Real.cos (3 * θ))
      - ε * Real.sin (3 * θ) * (A * Real.cos θ - 2 * B * Real.sin (2 * θ))
      = ε * Real.cos (3 * θ) - ε * A / 2 * (Real.sin (4 * θ) + Real.sin (2 * θ))
        + ε * B * (Real.cos θ - Real.cos (5 * θ)) := by
  constructor
  · have h := (((hasDerivAt_id θ).const_mul 3).sin).const_mul ε
    convert h using 1
    simp only [id]
    ring
  · have p1 : Real.sin (3 * θ) * Real.cos θ = (Real.sin (4 * θ) + Real.sin (2 * θ)) / 2 := by
      rw [show 4 * θ = 3 * θ + θ by ring, show 2 * θ = 3 * θ - θ by ring, Real.sin_add,
        Real.sin_sub]
      ring
    have p2 : Real.sin (3 * θ) * Real.sin (2 * θ) = (Real.cos θ - Real.cos (5 * θ)) / 2 := by
      have e1 : Real.cos θ = Real.cos (3 * θ - 2 * θ) := by ring_nf
      rw [show 5 * θ = 3 * θ + 2 * θ by ring, e1, Real.cos_add, Real.cos_sub]
      ring
    linear_combination (-(ε * A)) * p1 + (2 * ε * B) * p2

/-- Raten der ergänzten Koeffizienten am Ausgangspunkt. -/
theorem ergaenzte_raten (s2 s4 A : ℝ → ℝ) (lam s0 : ℝ) (hs2 : HasDerivAt s2 0 s0)
    (hs4 : HasDerivAt s4 (14 / 27 + lam / 3888) s0)
    (hA : HasDerivAt A (-(14 / 9) - lam / 1296) s0) :
    HasDerivAt (fun s => s2 s - 1 / 9 * A s / 2) (7 / 81 + lam / 23328) s0 ∧
    HasDerivAt (fun s => s4 s - 1 / 9 * A s / 2) (49 / 81 + 7 * lam / 23328) s0 := by
  constructor
  · convert hs2.sub ((hA.const_mul (1 / 9)).div_const 2) using 1
    ring
  · convert hs4.sub ((hA.const_mul (1 / 9)).div_const 2) using 1
    ring

theorem ergaenzte_raten_ne (lam : ℝ) (hl : 0 ≤ lam) :
    7 / 81 + lam / 23328 ≠ 0 ∧ 49 / 81 + 7 * lam / 23328 ≠ 0 := by
  constructor
  · have : 0 < 7 / 81 + lam / 23328 := by positivity
    exact this.ne'
  · have : 0 < 49 / 81 + 7 * lam / 23328 := by positivity
    exact this.ne'

/-- Umrechnung in die Uhrzeit: tau-Rate = s-Rate / (-P_0). -/
theorem uhr_rate (f τ : ℝ → ℝ) (f' S' P0 s0 : ℝ) (hP : P0 ≠ 0)
    (hf : HasDerivAt f f' (τ s0)) (hτ : HasDerivAt τ (-P0) s0)
    (hS : HasDerivAt (fun s => f (τ s)) S' s0) : f' = -(S' / P0) := by
  have h := hf.comp s0 hτ
  have e := h.unique hS
  field_simp
  linarith

end Tangentialitaet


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
