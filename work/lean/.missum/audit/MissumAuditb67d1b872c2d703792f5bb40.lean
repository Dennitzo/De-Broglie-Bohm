import Lean
import Mathlib
/-
Beweis: Lokale Bohmsche Struktur der impulsquadratisch entwickelten Hamilton-Bedingung
Kapitel: 19
Baut auf: GeometrieFeld/Quantenstruktur/KonfigurationsPolarzerlegung; Funktional/Konform/KonformeAufloesbarkeit; Funktional/Modenturm/ZweiModen/ZweiModenSektor
Aussage: Für symmetrisches G ist das Taylorpolynom F + v.(pi - pi*) + (pi - pi*).G(pi - pi*)/2 gleich pi.G pi/2 + w.pi + U mit w = v - G pi* und U = F - v.pi* + pi*.G pi*/2; für Psi = R e^(iS/hbar) mit R, mu, hbar ungleich 0 ist -i hbar (w Psi' + (mu w)' Psi/(2 mu)) = e^(iS/hbar) (R w S' - i hbar (mu R^2 w)'/(2 mu R)) mit (mu R^2 w)' = (mu w)' R^2 + 2 mu w R R'; das formale Adjungierte von w d auf Funktionen mit verschwindenden Randwerten von mu w phi psi ist -w d - mu^(-1)(mu w)', also int mu phi w psi' = -int (mu w phi' + (mu w)' phi) psi; hat der Uhrstrom ein festes Vorzeichen sigma, so ist |J| = sigma J mit Ableitung sigma J' und |J| (J^a/J) = sigma J^a; die Jetkorrektur d_n^2 Psi/f = -pi_n^2/hbar^2 - i D/(hbar G^nn) hebt den Rest -i hbar D f/2 der ebenen Phase exakt auf und liefert D + G^nn S_nn = 0 sowie R_nn = 0; die Ergänzung von P um sin 3theta/9 hebt am Kontrollpunkt den Rest -cos 3theta/9 auf, ändert den gemittelten Hamiltonian bei festem P_0 = P_0 um -1/324, und die Verkleinerung von P_0^2 um 1/162 stellt den Wert wieder her.
-/



/-!
Abschnitt 19.17. Die Polarzerlegung des quadratischen Anteils mit Massdichte steht in
`KonfigurationsPolarzerlegung` (Kapitel 6); hier folgen der lineare Anteil, die formale
Symmetrie, die Uhrvorzeichenregel, die Jetkorrektur und die punktweise Rekonstruktion.
Nicht formalisiert: die Existenz der Cauchy-Kowalewskaja-Loesung und die Fehlerabschaetzung
der Taylornaeherung.
-/

noncomputable section

open Real Complex Matrix

namespace ImpulsquadratischeBohm

/-! Taylorpolynom zweiter Ordnung -/

theorem taylor_form {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (hG : Gᵀ = G) (F : ℝ)
    (v p ps : Fin k → ℝ) :
    F + v ⬝ᵥ (p - ps) + 1 / 2 * ((p - ps) ⬝ᵥ (G *ᵥ (p - ps)))
      = 1 / 2 * (p ⬝ᵥ (G *ᵥ p)) + (v - G *ᵥ ps) ⬝ᵥ p
        + (F - v ⬝ᵥ ps + 1 / 2 * (ps ⬝ᵥ (G *ᵥ ps))) := by
  have hsym : ps ⬝ᵥ (G *ᵥ p) = p ⬝ᵥ (G *ᵥ ps) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hsym, dotProduct_comm (G *ᵥ ps) p]
  ring

/-! Polarzerlegung des linearen Anteils -/

theorem polar_linear (hbar μ w R R1 S1 mw1 : ℝ) (E : ℂ) (hh : hbar ≠ 0) (hμ : μ ≠ 0)
    (hR : R ≠ 0) :
    -I * hbar * (w * (E * (R1 + I * R * S1 / hbar)) + 1 / (2 * μ) * mw1 * (E * R))
      = E * (R * w * S1 + I * (-(hbar / (2 * μ * R)) * (mw1 * R ^ 2 + 2 * μ * w * R * R1))) := by
  have hh' : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem strom_produktregel (mw R : ℝ → ℝ) (mw1 R1 x : ℝ) (hm : HasDerivAt mw mw1 x)
    (hR : HasDerivAt R R1 x) :
    HasDerivAt (fun x => mw x * R x ^ 2) (mw1 * R x ^ 2 + 2 * mw x * R x * R1) x := by
  convert hm.mul (hR.pow 2) using 1
  simp
  ring

/-! Formale Symmetrie: partielle Integration -/

theorem adjungiert (mw φ ψ mw' φ' ψ' : ℝ → ℝ) (a b : ℝ)
    (hm : ∀ x, HasDerivAt mw (mw' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (cm : Continuous mw') (cφ : Continuous φ')
    (cψ : Continuous ψ') (ha : mw a * φ a * ψ a = 0) (hb : mw b * φ b * ψ b = 0) :
    ∫ x in a..b, mw x * φ x * ψ' x = -∫ x in a..b, (mw x * φ' x + mw' x * φ x) * ψ x := by
  have c1 : Continuous mw := continuous_iff_continuousAt.2 fun x => (hm x).continuousAt
  have c2 : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have c3 : Continuous ψ := continuous_iff_continuousAt.2 fun x => (hψ x).continuousAt
  have hd : ∀ x, HasDerivAt (fun x => mw x * φ x * ψ x)
      ((mw x * φ' x + mw' x * φ x) * ψ x + mw x * φ x * ψ' x) x := by
    intro x
    convert ((hm x).mul (hφ x)).mul (hψ x) using 1
    simp only [Pi.mul_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x => (mw x * φ' x + mw' x * φ x) * ψ x
      + mw x * φ x * ψ' x)).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ha, hb] at hi
  linarith

/-! Uhrvorzeichen -/

theorem uhr_vorzeichen (J J0' x : ℝ → ℝ) (s : ℝ) (hJ : HasDerivAt J (J0' 0) (x 0))
    (habs : ∀ y, |J y| = s * J y) :
    HasDerivAt (fun y => |J y|) (s * J0' 0) (x 0) := by
  have : (fun y => |J y|) = fun y => s * J y := funext habs
  rw [this]
  exact hJ.const_mul s

theorem uhr_quotient (J0 Ja s : ℝ) (hJ : J0 ≠ 0) (habs : |J0| = s * J0) :
    |J0| * (Ja / J0) = s * Ja := by
  rw [habs]
  field_simp

/-! Jetkorrektur an der Startflaeche -/

theorem jetkorrektur (hbar Gnn D pn : ℝ) (f : ℂ) (hh : hbar ≠ 0) (hG : Gnn ≠ 0) :
    let δ : ℂ := -(I * D / (hbar * Gnn));
    -((hbar : ℂ) ^ 2 / 2) * Gnn * (δ * f) + -(I * hbar * D * f / 2) = 0 ∧
      hbar * (((-(pn : ℂ) ^ 2 / (hbar : ℂ) ^ 2 + δ) - (I * pn / hbar) ^ 2).im) = -(D / Gnn) ∧
      ((-(pn : ℂ) ^ 2 / (hbar : ℂ) ^ 2 + δ) - (I * pn / hbar) ^ 2).re
        + ((I * (pn : ℂ) / hbar).re) ^ 2 = 0 := by
  intro δ
  have hh' : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh
  have hG' : (Gnn : ℂ) ≠ 0 := by exact_mod_cast hG
  have e : ((-(pn : ℂ) ^ 2 / (hbar : ℂ) ^ 2 + δ) - (I * pn / hbar) ^ 2) = ((-(D / (hbar * Gnn)) : ℝ) : ℂ) * I := by
    simp only [δ]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [δ]
    field_simp
    ring_nf
  · rw [e]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp
    ring
  · have e2 : I * (pn : ℂ) / hbar = ((pn / hbar : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, e2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-! Punktweise Rekonstruktion am Kontrollpunkt -/

theorem sin3_ableitung (θ : ℝ) : HasDerivAt (fun θ => Real.sin (3 * θ) / 9) (Real.cos (3 * θ) / 3) θ := by
  have h := ((Real.hasDerivAt_sin (3 * θ)).comp θ ((hasDerivAt_id θ).const_mul 3)).div_const 9
  convert h using 1
  simp
  ring

/-- Der Zusatz Real.sin 3theta/9 in P hebt bei alpha' = 0 den Rest -Real.cos 3theta/9 auf. -/
theorem rest_aufgehoben (θ : ℝ) : -(Real.cos (3 * θ) / 9) + 1 / 3 * (Real.cos (3 * θ) / 3) = 0 := by
  ring

def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

theorem int_sin_pow_rek (k : ℕ) :
    ∫ x in (0:ℝ)..2 * π, Real.sin x ^ (k + 2) = (k + 1) / (k + 2) * ∫ x in (0:ℝ)..2 * π, Real.sin x ^ k := by
  rw [integral_sin_pow]
  simp

theorem int_s0 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 0 = 2 * π := by simp
theorem int_s1 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 1 = 0 := by simp
theorem int_s2 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 2 = π := by
  rw [int_sin_pow_rek 0, int_s0]; push_cast; ring
theorem int_s3 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 3 = 0 := by
  rw [int_sin_pow_rek 1, int_s1]; ring
theorem int_s4 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 4 = 3 * π / 4 := by
  rw [int_sin_pow_rek 2, int_s2]; push_cast; ring
theorem int_s5 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 5 = 0 := by
  rw [int_sin_pow_rek 3, int_s3]; ring
theorem int_s6 : ∫ x in (0:ℝ)..2 * π, Real.sin x ^ 6 = 5 * π / 8 := by
  rw [int_sin_pow_rek 4, int_s4]; push_cast; ring

theorem mittel_summe (a : ℕ → ℝ) :
    mittel (fun θ => ∑ k ∈ Finset.range 7, a k * Real.sin θ ^ k)
      = a 0 + a 2 / 2 + 3 * a 4 / 8 + 5 * a 6 / 16 := by
  unfold mittel
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (by fun_prop : Continuous (fun θ => a k * Real.sin θ ^ k)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    int_s0, int_s1, int_s2, int_s3, int_s4, int_s5, int_s6]
  field_simp
  ring

theorem mittel_poly6 (a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    mittel (fun θ => a0 + a1 * Real.sin θ + a2 * Real.sin θ ^ 2 + a3 * Real.sin θ ^ 3 + a4 * Real.sin θ ^ 4
      + a5 * Real.sin θ ^ 5 + a6 * Real.sin θ ^ 6) = a0 + a2 / 2 + 3 * a4 / 8 + 5 * a6 / 16 := by
  have h := mittel_summe (fun k => if k = 0 then a0 else if k = 1 then a1 else if k = 2 then a2
    else if k = 3 then a3 else if k = 4 then a4 else if k = 5 then a5 else a6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 2

/-- Aenderung des kinetischen Mittels -<P^2>/2 durch den Zusatz Real.sin 3theta/9 bei
P = P_0 + (4/3) sin: genau -1/324. -/
theorem mittel_aenderung (P0 : ℝ) :
    mittel (fun θ => -(1 / 2) * (P0 + 4 / 3 * Real.sin θ + Real.sin (3 * θ) / 9) ^ 2)
      - mittel (fun θ => -(1 / 2) * (P0 + 4 / 3 * Real.sin θ) ^ 2) = -(1 / 324) := by
  have h1 : (fun θ => -(1 / 2) * (P0 + 4 / 3 * Real.sin θ + Real.sin (3 * θ) / 9) ^ 2) = fun θ =>
      -(1 / 2) * P0 ^ 2 + (-(5 / 3) * P0) * Real.sin θ + (-(25 / 18)) * Real.sin θ ^ 2
        + (4 / 9 * P0) * Real.sin θ ^ 3 + 20 / 27 * Real.sin θ ^ 4 + 0 * Real.sin θ ^ 5
        + (-(8 / 81)) * Real.sin θ ^ 6 := by
    funext θ
    rw [Real.sin_three_mul]
    ring
  have h2 : (fun θ => -(1 / 2) * (P0 + 4 / 3 * Real.sin θ) ^ 2) = fun θ =>
      -(1 / 2) * P0 ^ 2 + (-(4 / 3) * P0) * Real.sin θ + (-(8 / 9)) * Real.sin θ ^ 2 + 0 * Real.sin θ ^ 3
        + 0 * Real.sin θ ^ 4 + 0 * Real.sin θ ^ 5 + 0 * Real.sin θ ^ 6 := by
    funext θ
    ring
  rw [h1, h2, mittel_poly6, mittel_poly6]
  ring

/-- Die Verkleinerung von P_0^2 um 1/162 stellt den kinetischen Mittelwert wieder her. -/
theorem p0_anpassung (P0sq : ℝ) : -(1 / 2) * (P0sq - 1 / 162) + -(1 / 324) = -(1 / 2) * P0sq := by
  ring

end ImpulsquadratischeBohm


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
