import Lean
import Mathlib
/-
Beweis: Trennung der Schrödinger-Gleichung in Hamilton-Jacobi- und Amplitudengleichung
Kapitel: 2
Baut auf: Basis/Polar/PolarAbleitungen
Aussage: Auf einem knotenfreien Gebiet (R ungleich 0, m und hbar ungleich 0) ist die Schrödinger-Gleichung in Polardarstellung genau dann erfüllt, wenn die Hamilton-Jacobi-Gleichung mit Quantenpotential Q = -(hbar^2/2m) Delta R/R und die Amplitudengleichung gelten; aus der Amplitudengleichung folgt die Kontinuitätsgleichung für rho = R^2 mit v = grad S/m, und der Strom (hbar/m) Im(conj psi grad psi) ist rho grad S/m.
-/



namespace PolarTrennung

open Complex

/-- Punktweise Trennung. Die Größen sind die lokalen Werte
LR = Delta R, gRS = grad R · grad S, LS = Delta S, gS2 = |grad S|^2;
e ist der nichtverschwindende Phasenfaktor exp(i S/hbar). -/
theorem schroedinger_polar_iff (hbar m R Rt St LR gRS LS gS2 V : ℝ) (e : ℂ)
    (hh : hbar ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) (he : e ≠ 0) :
    (I * (hbar : ℂ) * (((Rt : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (St : ℂ)) * e) =
        -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
            (((LR : ℂ) + 2 * I / (hbar : ℂ) * (gRS : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (LS : ℂ)
              - (R : ℂ) * (gS2 : ℂ) / (hbar : ℂ) ^ 2) * e)
          + (V : ℂ) * ((R : ℂ) * e)) ↔
      (St + gS2 / (2 * m) + V + (-(hbar ^ 2 / (2 * m)) * (LR / R)) = 0 ∧
        Rt = -(1 / m) * gRS - R / (2 * m) * LS) := by
  have hh' : (hbar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have key : (I * (hbar : ℂ) * (((Rt : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (St : ℂ)) * e) =
        -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
            (((LR : ℂ) + 2 * I / (hbar : ℂ) * (gRS : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (LS : ℂ)
              - (R : ℂ) * (gS2 : ℂ) / (hbar : ℂ) ^ 2) * e)
          + (V : ℂ) * ((R : ℂ) * e)) ↔
      (((-(R * St) : ℝ) : ℂ) + I * ((hbar * Rt : ℝ) : ℂ) =
        ((-(hbar ^ 2 / (2 * m)) * LR + R * gS2 / (2 * m) + V * R : ℝ) : ℂ)
          + I * ((-(hbar / m) * gRS - hbar * R / (2 * m) * LS : ℝ) : ℂ)) := by
    constructor
    · intro h
      have h2 := mul_right_cancel₀ he (by
        calc (I * (hbar : ℂ) * ((Rt : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (St : ℂ))) * e
            = I * (hbar : ℂ) * (((Rt : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (St : ℂ)) * e) := by ring
          _ = _ := h
          _ = (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
                ((LR : ℂ) + 2 * I / (hbar : ℂ) * (gRS : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (LS : ℂ)
                  - (R : ℂ) * (gS2 : ℂ) / (hbar : ℂ) ^ 2) + (V : ℂ) * (R : ℂ)) * e := by ring)
      push_cast
      field_simp at h2 ⊢
      linear_combination h2 + (-2 * (m : ℂ) * R * St) * I_sq
    · intro h
      push_cast at h
      have h3 : I * (hbar : ℂ) * ((Rt : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (St : ℂ)) =
          -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
              ((LR : ℂ) + 2 * I / (hbar : ℂ) * (gRS : ℂ) + I / (hbar : ℂ) * (R : ℂ) * (LS : ℂ)
                - (R : ℂ) * (gS2 : ℂ) / (hbar : ℂ) ^ 2) + (V : ℂ) * (R : ℂ) := by
        field_simp
        field_simp at h
        linear_combination h + (2 * (m : ℂ) * R * St) * I_sq
      linear_combination e * h3
  rw [key]
  have hsplit : ∀ a b c d : ℝ, ((a : ℂ) + I * (b : ℂ) = (c : ℂ) + I * (d : ℂ)) ↔ (a = c ∧ b = d) := by
    intro a b c d
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      exact ⟨hre, him⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hsplit]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp
      field_simp at h1
      linear_combination -h1
    · field_simp
      field_simp at h2
      linear_combination h2
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp at h1 ⊢
      linear_combination -h1
    · rw [h2]
      field_simp

/-- Kontinuitätsgleichung: mit d_t rho = 2 R d_t R und
div(rho v) = (2 R grad R · grad S + R^2 Delta S)/m folgt aus der Amplitudengleichung
d_t rho + div(rho v) = 0. -/
theorem continuity_from_amplitude (m R Rt gRS LS : ℝ) (hm : m ≠ 0)
    (hamp : Rt = -(1 / m) * gRS - R / (2 * m) * LS) :
    2 * R * Rt + (2 * R * gRS + R ^ 2 * LS) / m = 0 := by
  rw [hamp]
  field_simp
  ring

/-- Zeitableitung der Dichte rho = R^2 entlang der Zeit. -/
theorem rho_hasDerivAt (R : ℝ → ℝ) (t Rt : ℝ) (hR : HasDerivAt R Rt t) :
    HasDerivAt (fun s => R s ^ 2) (2 * R t * Rt) t := by
  convert hR.pow 2 using 1
  ring

/-- Strom in Phasenform: für psi = R e^{i theta} und grad psi = (gR + i R g theta) e^{i theta}
ist Im(conj psi · grad psi) = R^2 g theta; mit theta = S/hbar folgt
(hbar/m) Im(conj psi grad psi) = rho grad S/m. -/
theorem current_phase_form (R θ gR gθ : ℝ) :
    ((starRingEnd ℂ) ((R : ℂ) * cexp ((θ : ℂ) * I)) *
        (((gR : ℂ) + I * (R : ℂ) * (gθ : ℂ)) * cexp ((θ : ℂ) * I))).im = R ^ 2 * gθ := by
  have hc : (starRingEnd ℂ) (cexp ((θ : ℂ) * I)) * cexp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have : (starRingEnd ℂ) ((R : ℂ) * cexp ((θ : ℂ) * I)) *
        (((gR : ℂ) + I * (R : ℂ) * (gθ : ℂ)) * cexp ((θ : ℂ) * I))
      = (R : ℂ) * ((gR : ℂ) + I * (R : ℂ) * (gθ : ℂ)) *
          ((starRingEnd ℂ) (cexp ((θ : ℂ) * I)) * cexp ((θ : ℂ) * I)) := by
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [this, hc]
  simp
  ring

/-- Die Stromform mit physikalischen Konstanten: (hbar/m) R^2 (gS/hbar) = R^2 gS/m. -/
theorem current_rho_velocity (hbar m R gS : ℝ) (hh : hbar ≠ 0) :
    hbar / m * (R ^ 2 * (gS / hbar)) = R ^ 2 * (gS / m) := by
  field_simp

end PolarTrennung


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
