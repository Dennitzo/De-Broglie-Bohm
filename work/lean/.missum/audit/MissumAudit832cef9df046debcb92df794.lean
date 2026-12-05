import Lean
import Mathlib
/-
Beweis: Konsistenzidentität zwischen Austauschbilanz und Constraintfortpflanzung für n Felder
Kapitel: 10
Baut auf: NFelder/NFieldConstraintPropagation; NFelder/Rueckwirkung/AustauschbilanzN
Aussage: Für β ≠ 0, ρ = K_v/(2β) + 𝒰 + Q_c, p = K_v/(2β) - 𝒰 - (e^{-3α}/3)Q_{M,α}, E = H^2 - 2βρ, 𝓑 = ρ̇ + 3H(ρ + p) und 𝒢 = Ḣ + (3/2)H^2 + (3/2)K_v - 3β𝒰 - βe^{-3α}Q_{M,α} gilt Ė + 3HE = 2H𝒢 - 2β𝓑 (ohne β ≠ 0 im Allgemeinen nicht); unter 𝒢 = 0 ist Ė = -3HE genau dann, wenn 𝓑 = 0, ohne Division durch H, auch bei H = 0; gilt 𝒢 = 0 und 𝓑 = 0 für alle t entlang α̇ = H, so ist E(t) = e^{3α(t_0) - 3α(t)}E(t_0), also E ≡ 0 genau bei E(t_0) = 0, und E(t_0) ≠ 0 bleibt überall ungleich null; umgekehrt folgt aus E ≡ 0 und 𝒢 = 0 die Bilanz 𝓑 = 0.
-/



/-!
Bilanz und Constraintfortpflanzung als verknüpfte Identitäten (Abschnitt 10.5)

`Kv` steht für `K_v`, `Uc` für `𝒰`, `Qc` für `e^{-3α}Q_M`, `qaW` für `e^{-3α}Q_{M,α}`.
Die Dichte `ρ` ist als Funktion der Zeit gegeben, ihre Ableitung `dρ` beliebig: die
Identität benötigt keine Feldgleichung. Die Fortpflanzung `Ė = -3HE` aus
`NFelder/NFieldConstraintPropagation` ist der Spezialfall `𝒢 = 0`, `𝓑 = 0`.
-/

namespace BilanzZwangIdentitaet

noncomputable section

/-- Gesamtdichte `ρ = K_v/(2β) + 𝒰 + Q_c`. -/
def rho (β Kv Uc Qc : ℝ) : ℝ := Kv / (2 * β) + Uc + Qc
/-- Gesamtdruck `p = K_v/(2β) - 𝒰 - qaW/3`. -/
def pres (β Kv Uc qaW : ℝ) : ℝ := Kv / (2 * β) - Uc - qaW / 3
/-- Zwang `E = H^2 - 2βρ`. -/
def zwang (β H Kv Uc Qc : ℝ) : ℝ := H ^ 2 - 2 * β * rho β Kv Uc Qc
/-- Bilanzrest `𝓑 = ρ̇ + 3H(ρ + p)`. -/
def bilanz (β H Kv Uc Qc qaW dρ : ℝ) : ℝ := dρ + 3 * H * (rho β Kv Uc Qc + pres β Kv Uc qaW)
/-- Geometrischer Euler-Lagrange-Rest `𝒢 = Ḣ + (3/2)H^2 + (3/2)K_v - 3β𝒰 - β qaW`. -/
def geomRest (β H Kv Uc qaW dH : ℝ) : ℝ :=
  dH + 3 / 2 * H ^ 2 + 3 / 2 * Kv - 3 * β * Uc - β * qaW

/-- **Konsistenzidentität (algebraisch).** Mit `Ė = 2HḢ - 2βρ̇` gilt
`Ė + 3HE = 2H𝒢 - 2β𝓑`. -/
theorem consistency_identity (β H Kv Uc Qc qaW dH dρ : ℝ) (hβ : β ≠ 0) :
    (2 * H * dH - 2 * β * dρ) + 3 * H * zwang β H Kv Uc Qc
      = 2 * H * geomRest β H Kv Uc qaW dH - 2 * β * bilanz β H Kv Uc Qc qaW dρ := by
  unfold zwang bilanz geomRest rho pres
  field_simp
  ring

/-- Ohne `β ≠ 0` gilt die Identität nicht (mit der Konvention `x/0 = 0`): bei `β = 0`,
`H = 1`, `K_v = 1` und allen übrigen Größen null ist die linke Seite `3`, die rechte `6`. -/
theorem consistency_needs_beta :
    (2 * 1 * 0 - 2 * 0 * 0) + 3 * 1 * zwang 0 1 1 0 0
      ≠ 2 * 1 * geomRest 0 1 1 0 0 0 - 2 * 0 * bilanz 0 1 1 0 0 0 0 := by
  norm_num [zwang, geomRest, bilanz, rho, pres]

/-- **Konsistenzidentität entlang der Zeit.** Sind `H` und `ρ` differenzierbar, so ist
die Ableitung des Zwangs `E = H^2 - 2βρ` gleich `2H𝒢 - 2β𝓑 - 3HE`. -/
theorem consistency_hasDerivAt (β : ℝ) (hβ : β ≠ 0) (H Kv Uc Qc qaW : ℝ → ℝ) (t dH dρ : ℝ)
    (hH : HasDerivAt H dH t)
    (hρ : HasDerivAt (fun s => rho β (Kv s) (Uc s) (Qc s)) dρ t) :
    HasDerivAt (fun s => zwang β (H s) (Kv s) (Uc s) (Qc s))
      (2 * H t * geomRest β (H t) (Kv t) (Uc t) (qaW t) dH
        - 2 * β * bilanz β (H t) (Kv t) (Uc t) (Qc t) (qaW t) dρ
        - 3 * H t * zwang β (H t) (Kv t) (Uc t) (Qc t)) t := by
  have h := (hH.pow 2).sub (hρ.const_mul (2 * β))
  unfold zwang
  convert h using 1
  have hc := consistency_identity β (H t) (Kv t) (Uc t) (Qc t) (qaW t) dH dρ hβ
  unfold zwang at hc
  rw [← hc]
  push_cast
  ring

/-- **Äquivalenz ohne Division durch `H`.** Unter `𝒢 = 0` und `β ≠ 0` ist
`Ė = -3HE` genau dann, wenn `𝓑 = 0`; das gilt auch bei `H = 0` (Bounce). -/
theorem propagation_iff_balance (β H Kv Uc Qc qaW dH dρ : ℝ) (hβ : β ≠ 0)
    (hG : geomRest β H Kv Uc qaW dH = 0) :
    (2 * H * dH - 2 * β * dρ = -3 * H * zwang β H Kv Uc Qc)
      ↔ bilanz β H Kv Uc Qc qaW dρ = 0 := by
  have hc := consistency_identity β H Kv Uc Qc qaW dH dρ hβ
  rw [hG, mul_zero, zero_sub] at hc
  constructor
  · intro h
    have h2 : 2 * β * bilanz β H Kv Uc Qc qaW dρ = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero two_ne_zero hβ)
    · exact h3
  · intro h
    rw [h, mul_zero, neg_zero] at hc
    linarith

/-- **Fortpflanzung mit Anfangswert.** Gilt `α̇ = H`, `𝒢 = 0` und `𝓑 = 0` für alle `t`,
so ist `E(t) = e^{3α(t₀) - 3α(t)}E(t₀)`. -/
theorem zwang_explicit (β : ℝ) (hβ : β ≠ 0) (α H Kv Uc Qc qaW dH dρ : ℝ → ℝ)
    (hα : ∀ t, HasDerivAt α (H t) t) (hH : ∀ t, HasDerivAt H (dH t) t)
    (hρ : ∀ t, HasDerivAt (fun s => rho β (Kv s) (Uc s) (Qc s)) (dρ t) t)
    (hG : ∀ t, geomRest β (H t) (Kv t) (Uc t) (qaW t) (dH t) = 0)
    (hB : ∀ t, bilanz β (H t) (Kv t) (Uc t) (Qc t) (qaW t) (dρ t) = 0) (t₀ t : ℝ) :
    zwang β (H t) (Kv t) (Uc t) (Qc t)
      = Real.exp (3 * α t₀ - 3 * α t) * zwang β (H t₀) (Kv t₀) (Uc t₀) (Qc t₀) := by
  set Z : ℝ → ℝ := fun s => zwang β (H s) (Kv s) (Uc s) (Qc s) with hZ
  have hd : ∀ s, HasDerivAt Z (-3 * H s * Z s) s := by
    intro s
    have h := consistency_hasDerivAt β hβ H Kv Uc Qc qaW s (dH s) (dρ s) (hH s) (hρ s)
    rw [hG s, hB s] at h
    convert h using 1
    ring
  have hw : ∀ s, HasDerivAt (fun r => Real.exp (3 * α r) * Z r) 0 s := by
    intro s
    have hexp : HasDerivAt (fun r => Real.exp (3 * α r)) (Real.exp (3 * α s) * (3 * H s)) s :=
      ((hα s).const_mul 3).exp
    convert hexp.mul (hd s) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hw s).differentiableAt) (fun s => (hw s).deriv) t t₀
  have he : Real.exp (3 * α t₀ - 3 * α t) = Real.exp (3 * α t₀) / Real.exp (3 * α t) := by
    rw [Real.exp_sub]
  rw [he]
  have hpos : Real.exp (3 * α t) ≠ 0 := Real.exp_ne_zero _
  field_simp
  simpa [hZ, mul_comm] using hconst

/-- **Anfangsbedingung nötig.** Unter denselben Voraussetzungen gilt `E ≡ 0` genau dann,
wenn `E(t₀) = 0`; ist `E(t₀) ≠ 0`, so verschwindet `E` nirgends. -/
theorem zwang_zero_iff (β : ℝ) (hβ : β ≠ 0) (α H Kv Uc Qc qaW dH dρ : ℝ → ℝ)
    (hα : ∀ t, HasDerivAt α (H t) t) (hH : ∀ t, HasDerivAt H (dH t) t)
    (hρ : ∀ t, HasDerivAt (fun s => rho β (Kv s) (Uc s) (Qc s)) (dρ t) t)
    (hG : ∀ t, geomRest β (H t) (Kv t) (Uc t) (qaW t) (dH t) = 0)
    (hB : ∀ t, bilanz β (H t) (Kv t) (Uc t) (Qc t) (qaW t) (dρ t) = 0) (t₀ : ℝ) :
    ((∀ t, zwang β (H t) (Kv t) (Uc t) (Qc t) = 0) ↔ zwang β (H t₀) (Kv t₀) (Uc t₀) (Qc t₀) = 0) ∧
    (zwang β (H t₀) (Kv t₀) (Uc t₀) (Qc t₀) ≠ 0 → ∀ t, zwang β (H t) (Kv t) (Uc t) (Qc t) ≠ 0) := by
  have hx := zwang_explicit β hβ α H Kv Uc Qc qaW dH dρ hα hH hρ hG hB t₀
  constructor
  · constructor
    · intro h
      exact h t₀
    · intro h t
      rw [hx t, h, mul_zero]
  · intro h t
    rw [hx t]
    exact mul_ne_zero (Real.exp_ne_zero _) h

/-- **Umkehrung.** Ist der Zwang an `t` mit Ableitung null erhalten (`E = 0`, `Ė = 0`)
und `𝒢 = 0`, so gilt die Bilanz `𝓑 = 0`: Constraintfortpflanzung und Bilanz sind
unter der geometrischen Gleichung nicht unabhängig. -/
theorem balance_from_constraint (β H Kv Uc Qc qaW dH dρ : ℝ) (hβ : β ≠ 0)
    (hG : geomRest β H Kv Uc qaW dH = 0) (hE : zwang β H Kv Uc Qc = 0)
    (hdE : 2 * H * dH - 2 * β * dρ = 0) :
    bilanz β H Kv Uc Qc qaW dρ = 0 := by
  refine (propagation_iff_balance β H Kv Uc Qc qaW dH dρ hβ hG).mp ?_
  rw [hdE, hE, mul_zero]

end

end BilanzZwangIdentitaet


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
