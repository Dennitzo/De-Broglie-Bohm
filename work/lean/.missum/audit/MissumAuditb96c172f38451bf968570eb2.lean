import Lean
import Mathlib
/-
Beweis: Christoffelsymbole, Ricci-Skalar und Impulsconstraint des konform flachen Ansatzes
Kapitel: 19
Baut auf: GeometrieFeld/ADM/ADMConstraintLegendre
Aussage: Für h_ij = E delta_ij mit E = e^{2 alpha} und Gradient a = d alpha ist das Levi-Civita-Symbol Gamma^k_ij = delta_ki a_j + delta_kj a_i - delta_ij a_k mit Spur Gamma^j_ji = 3 a_i, der Ricci-Skalar ist -E^{-1}(4 Laplace alpha + 2|a|^2); für die Impulsdichte pi_i^j = (P/6) delta_i^j vom Gewicht 1 ist die Dichtedivergenz sqrt h D_j(pi_i^j/sqrt h) = (d_i P - 3 P a_i)/6, die ungewichtete Rechnung gibt d_i P/6 und weicht um -P a_i/2 ab, die Impulsconstraint ist -2 pi_i^j|_j + p d_i phi = -(1/3) d_i P + P a_i + p d_i phi; dieselbe Constraint ist der Koeffizient von N^i im Lie-Ableitungsfunktional pi^ij L_N h_ij + p L_N phi bis auf die Divergenz d_k(P N^k/3), und auf dem Kreis gilt für periodische Felder das Integral von P N alpha' + P N'/3 + p N phi' gleich dem Integral von N(-P'/3 + P alpha' + p phi'), womit die Variation nach P den Transport N alpha' + N'/3 von alpha liefert.
-/



/-!
Konform flacher Ansatz der Abschnitte 19.5 und 19.6 in drei Raumdimensionen.

Die Felder werden punktweise durch ihre Jets dargestellt: `a k` ist die partielle
Ableitung von alpha, `H m k` die zweite, `dP k` die von P, `dphi k` die von phi und
`dN i k` die Ableitung d_i N^k der Verschiebung. Das metrische Gewicht
`E = e^{2 alpha}` geht als positive Zahl ein. Die Ableitungsjets der Produktterme werden
nach der Produktregel angesetzt; dass diese Regel fuer die tatsaechlichen Funktionen gilt,
zeigt `dichte_ableitung` an einer Koordinatenlinie.
-/

noncomputable section

open Real

namespace KonformImpuls

/-- Kronecker-Symbol. -/
def δ (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Geschlossene Form der Christoffelsymbole. -/
def Γ (a : Fin 3 → ℝ) (k i j : Fin 3) : ℝ := δ k i * a j + δ k j * a i - δ i j * a k

/-- Christoffelsymbole aus der Metrik `h = E delta`, ihrer Inversen `E^{-1} delta` und
ihrer Ableitung `d_m h_ij = 2 E a_m delta_ij`. -/
def ΓLC (E : ℝ) (a : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l, (E⁻¹ * δ k l) *
    (2 * E * a i * δ l j + 2 * E * a j * δ i l - 2 * E * a l * δ i j)

theorem christoffel (E : ℝ) (hE : E ≠ 0) (a : Fin 3 → ℝ) (k i j : Fin 3) :
    ΓLC E a k i j = Γ a k i j := by
  unfold ΓLC Γ δ
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three] <;> field_simp <;> ring

theorem christoffel_spur (a : Fin 3 → ℝ) (i : Fin 3) : ∑ j, Γ a j j i = 3 * a i := by
  unfold Γ δ
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Ableitungsjet der Christoffelsymbole: `d_m Gamma^k_ij`. -/
def dΓ (H : Fin 3 → Fin 3 → ℝ) (m k i j : Fin 3) : ℝ :=
  δ k i * H m j + δ k j * H m i - δ i j * H m k

/-- Ricci-Tensor `R_ij = d_k Gamma^k_ij - d_j Gamma^k_ik + Gamma^k_kl Gamma^l_ij
- Gamma^k_jl Gamma^l_ik`. -/
def ricci (a : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, dΓ H k k i j - ∑ k, dΓ H j k i k + ∑ k, ∑ l, Γ a k k l * Γ a l i j
    - ∑ k, ∑ l, Γ a k j l * Γ a l i k

theorem ricci_skalar (E : ℝ) (hE : E ≠ 0) (a : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, (E⁻¹ * δ i j) * ricci a H i j
      = -E⁻¹ * (4 * (H 0 0 + H 1 1 + H 2 2) + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) := by
  unfold ricci dΓ Γ δ
  simp [Fin.sum_univ_three]
  field_simp
  ring

/-! Dichtedivergenz der Impulsdichte -/

/-- Kovariante Divergenz `D_j T_i^j` eines gemischten Tensors vom Gewicht null mit
Ableitungsjet `dT m i j = d_m T_i^j`. -/
def divT (a : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) (dT : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  ∑ j, dT j i j + ∑ j, ∑ m, Γ a j j m * T i m - ∑ j, ∑ m, Γ a m j i * T m j

/-- Gewichtsbereinigte Form `pi_i^j / sqrt h = (P/6) e^{-3 alpha} delta_i^j` mit dem
Produktregel-Jet `delta_i^j (d_m P - 3 P a_m) e^{-3 alpha} / 6`. -/
def Tw (P F : ℝ) (i j : Fin 3) : ℝ := P / 6 * F * δ i j
def dTw (P F : ℝ) (dP a : Fin 3 → ℝ) (m i j : Fin 3) : ℝ := δ i j * (dP m - 3 * P * a m) * F / 6

/-- Der Produktregel-Jet ist die tatsaechliche Ableitung entlang einer Koordinatenlinie. -/
theorem dichte_ableitung (P α : ℝ → ℝ) (P' α' x : ℝ) (hP : HasDerivAt P P' x)
    (hα : HasDerivAt α α' x) :
    HasDerivAt (fun y => P y / 6 * exp (-3 * α y))
      ((P' - 3 * P x * α') * exp (-3 * α x) / 6) x := by
  have h := (hP.div_const 6).mul ((hα.const_mul (-3)).exp)
  convert h using 1
  ring

/-- Dichtedivergenz `sqrt h D_j(pi_i^j/sqrt h) = (d_i P - 3 P a_i)/6`, mit
`sqrt h = e^{3 alpha}` und `F = e^{-3 alpha}`. -/
theorem dichte_divergenz (P e3 F : ℝ) (hF : e3 * F = 1) (dP a : Fin 3 → ℝ) (i : Fin 3) :
    e3 * divT a (Tw P F) (dTw P F dP a) i = (dP i - 3 * P * a i) / 6 := by
  unfold divT Tw dTw Γ δ
  fin_cases i <;> simp [Fin.sum_univ_three] <;> linear_combination (dP _ - 3 * P * a _) / 6 * hF

/-- Ungewichtete Rechnung (pi_i^j als gewoehnlicher Tensor): die Christoffelbeitraege
heben sich auf, es bleibt `d_i P / 6`. -/
theorem ungewichtet (P : ℝ) (dP a : Fin 3 → ℝ) (i : Fin 3) :
    divT a (fun i j => P / 6 * δ i j) (fun m i j => δ i j * dP m / 6) i = dP i / 6 := by
  unfold divT Γ δ
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Die ungewichtete Rechnung verfehlt pro Komponente genau `P a_i / 2`; nach
Multiplikation mit `-2` ist das das fehlende Glied `P a_i` der frueheren Fassung. -/
theorem differenz_gewicht (P e3 F : ℝ) (hF : e3 * F = 1) (dP a : Fin 3 → ℝ) (i : Fin 3) :
    e3 * divT a (Tw P F) (dTw P F dP a) i
      - divT a (fun i j => P / 6 * δ i j) (fun m i j => δ i j * dP m / 6) i = -(P * a i / 2) := by
  rw [dichte_divergenz P e3 F hF, ungewichtet]
  ring

/-- Korrigierte Impulsconstraint `H_i = -2 pi_i^j|_j + p d_i phi`. -/
theorem impulsconstraint (P p e3 F : ℝ) (hF : e3 * F = 1) (dP a dphi : Fin 3 → ℝ) (i : Fin 3) :
    -2 * (e3 * divT a (Tw P F) (dTw P F dP a) i) + p * dphi i
      = -(1 / 3) * dP i + P * a i + p * dphi i := by
  rw [dichte_divergenz P e3 F hF]
  ring

/-- Homogener Geometriesektor: ohne Gradienten von alpha und P bleibt nur der
materielle Anteil `p d_i phi`, das Entscheidungstor von Abschnitt 19.5. -/
theorem homogen (P p e3 F : ℝ) (hF : e3 * F = 1) (dphi : Fin 3 → ℝ) (i : Fin 3) :
    -2 * (e3 * divT (fun _ => 0) (Tw P F) (dTw P F (fun _ => 0) (fun _ => 0)) i) + p * dphi i
      = p * dphi i := by
  rw [impulsconstraint P p e3 F hF]
  ring

/-! Zweiter Weg: das zur Verschiebung konjugierte Funktional -/

/-- Lie-Ableitung der Metrik `L_N h_ij = N^k d_k h_ij + h_kj d_i N^k + h_ik d_j N^k`. -/
def lieH (E : ℝ) (a N : Fin 3 → ℝ) (dN : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, N k * (2 * E * a k * δ i j) + ∑ k, E * δ k j * dN i k + ∑ k, E * δ i k * dN j k

/-- Punktweise: `pi^ij L_N h_ij + p L_N phi = N^k H_k + d_k(P N^k / 3)` mit
`pi^ij = (P/6) E^{-1} delta^ij`; die Divergenz faellt auf dem Torus weg. -/
theorem lie_funktional (E P p : ℝ) (hE : E ≠ 0) (a N dP dphi : Fin 3 → ℝ)
    (dN : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, (P / 6 * E⁻¹ * δ i j) * lieH E a N dN i j + p * ∑ k, N k * dphi k
      = ∑ k, N k * (-(1 / 3) * dP k + P * a k + p * dphi k)
        + ∑ k, (dP k * N k + P * dN k k) / 3 := by
  unfold lieH δ
  simp [Fin.sum_univ_three]
  field_simp
  ring

/-- Eindimensionale Integralform auf dem Kreis: fuer periodisches `P N` ist das
Lie-Ableitungsfunktional gleich `Integral N H_theta`; als Funktional von P gelesen ist sein
Koeffizient `N alpha' + N'/3`, also der Transport von alpha. -/
theorem lie_integral (P P' N N' α' p φ' : ℝ → ℝ)
    (hP : ∀ θ, HasDerivAt P (P' θ) θ) (hN : ∀ θ, HasDerivAt N (N' θ) θ)
    (cP : Continuous P) (cP' : Continuous P') (cN : Continuous N) (cN' : Continuous N')
    (cα : Continuous α') (cp : Continuous p) (cφ : Continuous φ')
    (hper : P (2 * π) * N (2 * π) = P 0 * N 0) :
    ∫ θ in (0:ℝ)..2 * π, (P θ * N θ * α' θ + P θ * N' θ / 3 + p θ * N θ * φ' θ)
      = ∫ θ in (0:ℝ)..2 * π, N θ * (-(1 / 3) * P' θ + P θ * α' θ + p θ * φ' θ) := by
  have hd : ∀ θ, HasDerivAt (fun t => P t * N t / 3) ((P' θ * N θ + P θ * N' θ) / 3) θ := by
    intro θ
    have h := ((hP θ).mul (hN θ)).div_const 3
    convert h using 1
  have hint : ∫ θ in (0:ℝ)..2 * π, (P' θ * N θ + P θ * N' θ) / 3 = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((by fun_prop : Continuous fun θ => (P' θ * N θ + P θ * N' θ) / 3).intervalIntegrable _ _)]
    simp only
    rw [hper]
    ring
  have hsplit : (fun θ => P θ * N θ * α' θ + P θ * N' θ / 3 + p θ * N θ * φ' θ)
      = fun θ => N θ * (-(1 / 3) * P' θ + P θ * α' θ + p θ * φ' θ)
        + (P' θ * N θ + P θ * N' θ) / 3 := by
    funext θ
    ring
  rw [hsplit, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ => N θ * (-(1 / 3) * P' θ + P θ * α' θ + p θ * φ' θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => (P' θ * N θ + P θ * N' θ) / 3).intervalIntegrable _ _), hint]
  ring

end KonformImpuls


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
