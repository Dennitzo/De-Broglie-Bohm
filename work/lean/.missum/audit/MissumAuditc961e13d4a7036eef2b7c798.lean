import Lean
import Mathlib
/-
Beweis: Störungspotential und seine C^2-Schranken auf der Raute
Kapitel: 12
Baut auf: Bounce/DuhamelRauteNeumann
Aussage: Mit phi = sqrt(beta) Phi und U = m^2 Phi^2/2 ist P = (e^(6 alpha)/beta)(m^2 phi^2/(2 beta)) = e^(6 alpha) m^2 phi^2/(2 beta^2); für R >= 1/3 ist auf der Raute |alpha - alpha_0| <= T, |phi| <= R + T - |alpha - alpha_0| das Supremum von P gleich P_max = e^(6(alpha_0+T)) m^2 R^2/(2 beta^2) und wird in der Ecke (alpha_0+T, R) angenommen; d_alpha P = 6P, d_phi P = e^(6 alpha) m^2 phi/beta^2 mit Schranke e^(6(alpha_0+T)) m^2 R/beta^2, d_phi^2 P = e^(6 alpha) m^2/beta^2 mit Schranke e^(6(alpha_0+T)) m^2/beta^2, d_alpha d_phi P = 6 d_phi P; die Steigung von e^(6u)(L-u)^2 ist proportional zu 6 - 2/(L-u); ohne R >= 1/3 liegt das Maximum im Allgemeinen nicht in der Ecke; für R = 1/2 ist die C^2-Norm 36 P_max.
-/



namespace PotentialSchranken
noncomputable section

/-- Das Störungspotential P(alpha,phi) der Normalform. -/
def P (β m α φ : ℝ) : ℝ := Real.exp (6 * α) * m ^ 2 * φ ^ 2 / (2 * β ^ 2)

/-- Der Eckwert P_max. -/
def Pmax (β m a T R : ℝ) : ℝ := Real.exp (6 * (a + T)) * m ^ 2 * R ^ 2 / (2 * β ^ 2)

/-- Zugehörigkeit zur charakteristisch abgeschlossenen Raute mit Mittellinie a. -/
def inD (a T R α φ : ℝ) : Prop := |α - a| ≤ T ∧ |φ| ≤ R + T - |α - a|

/-- Normalform des Potentials: Umrechnung von Phi auf phi = sqrt(beta) Phi und Produkt mit
e^(6 alpha)/beta. -/
theorem P_normalform (β m α φ : ℝ) (hβ : 0 < β) :
    Real.exp (6 * α) / β * (m ^ 2 * φ ^ 2 / (2 * β)) = P β m α φ ∧
    m ^ 2 * (φ / Real.sqrt β) ^ 2 / 2 = m ^ 2 * φ ^ 2 / (2 * β) := by
  have hs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hs0 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  refine ⟨?_, ?_⟩
  · unfold P; field_simp
  · rw [div_pow, hs]; field_simp

/-- Kernabschätzung: für R ≥ 1/3 und d ≥ 0 gilt R + d ≤ R e^(3d). -/
theorem lin_exp {R d : ℝ} (hR : 1 / 3 ≤ R) (hd : 0 ≤ d) : R + d ≤ R * Real.exp (3 * d) := by
  have h1 : 3 * d + 1 ≤ Real.exp (3 * d) := Real.add_one_le_exp _
  nlinarith

/-- Geometrie der Raute: mit d = T - |alpha - a| gilt alpha ≤ a + T - d und |phi| ≤ R + d. -/
theorem dreieck_geom {a T R α φ : ℝ} (h : inD a T R α φ) :
    ∃ d, 0 ≤ d ∧ α ≤ a + T - d ∧ |φ| ≤ R + d := by
  refine ⟨T - |α - a|, by linarith [h.1], ?_, by linarith [h.2]⟩
  linarith [le_abs_self (α - a)]

/-- Potentialschranke auf der Raute für R ≥ 1/3. -/
theorem P_le {β m a T R α φ : ℝ} (hR : 1 / 3 ≤ R) (h : inD a T R α φ) :
    P β m α φ ≤ Pmax β m a T R := by
  obtain ⟨d, hd, hα, hφ⟩ := dreieck_geom h
  unfold P Pmax
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hR0 : 0 ≤ R := by linarith
  have hφ2 : φ ^ 2 ≤ (R + d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφ 2
  have hl := lin_exp hR hd
  have hl2 : (R + d) ^ 2 ≤ R ^ 2 * Real.exp (6 * d) := by
    have : (R + d) ^ 2 ≤ (R * Real.exp (3 * d)) ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
    calc (R + d) ^ 2 ≤ (R * Real.exp (3 * d)) ^ 2 := this
      _ = R ^ 2 * Real.exp (6 * d) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have he : Real.exp (6 * α) * Real.exp (6 * d) ≤ Real.exp (6 * (a + T)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hm : 0 ≤ m ^ 2 := sq_nonneg m
  have hE : 0 ≤ Real.exp (6 * α) := (Real.exp_pos _).le
  calc Real.exp (6 * α) * m ^ 2 * φ ^ 2 ≤ Real.exp (6 * α) * m ^ 2 * (R ^ 2 * Real.exp (6 * d)) :=
        mul_le_mul_of_nonneg_left (hφ2.trans hl2) (mul_nonneg hE hm)
    _ = (Real.exp (6 * α) * Real.exp (6 * d)) * m ^ 2 * R ^ 2 := by ring
    _ ≤ Real.exp (6 * (a + T)) * m ^ 2 * R ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
        exact mul_le_mul_of_nonneg_right he hm

/-- P_max ist das Supremum (sogar Maximum) von P auf der Raute; angenommen in (a+T, R). -/
theorem Pmax_greatest {β m a T R : ℝ} (hR : 1 / 3 ≤ R) (hT : 0 ≤ T) :
    IsGreatest {p | ∃ α φ, inD a T R α φ ∧ p = P β m α φ} (Pmax β m a T R) := by
  refine ⟨⟨a + T, R, ⟨by simp [abs_of_nonneg hT], ?_⟩, by simp [P, Pmax]⟩, ?_⟩
  · simp [abs_of_nonneg hT]; rw [abs_of_nonneg (by linarith)]
  · rintro p ⟨α, φ, h, rfl⟩; exact P_le hR h

/-- Steigung von u ↦ e^(6u)(L-u)^2: der Funktionswert mal 6 - 2/(L-u). -/
theorem steigung (L u : ℝ) (hL : L - u ≠ 0) :
    HasDerivAt (fun u => Real.exp (6 * u) * (L - u) ^ 2)
      (Real.exp (6 * u) * (L - u) ^ 2 * (6 - 2 / (L - u))) u := by
  have h1 := ((hasDerivAt_id u).const_mul 6).exp
  have h2 := ((hasDerivAt_const u L).sub (hasDerivAt_id u)).pow 2
  convert h1.mul h2 using 1
  field_simp
  simp
  ring

/-- Die Bedingung R ≥ 1/3 ist nicht entbehrlich: für R = 1/10, T = 1, a = 0 ist der Wert bei
u = 4/5 größer als in der Ecke u = T. -/
theorem bedingung_noetig :
    Real.exp (6 * (4 / 5)) * (1 / 10 + 1 - 4 / 5) ^ 2 > Real.exp (6 * 1) * (1 / 10) ^ 2 := by
  have h2 : Real.exp 2 < 9 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have h : Real.exp (6 * 1) = Real.exp (6 * (4 / 5)) * Real.exp (6 / 5) := by
    rw [← Real.exp_add]; norm_num
  have h65 : Real.exp (6 / 5) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  rw [h]
  have hp := Real.exp_pos (6 * (4 / 5))
  nlinarith

/-- Erste phi-Ableitung von P. -/
def Pphi (β m α φ : ℝ) : ℝ := Real.exp (6 * α) * m ^ 2 * φ / β ^ 2

/-- Zweite phi-Ableitung von P. -/
def Pphiphi (β m α : ℝ) : ℝ := Real.exp (6 * α) * m ^ 2 / β ^ 2

theorem dP_alpha (β m α φ : ℝ) :
    HasDerivAt (fun x => P β m x φ) (6 * P β m α φ) α := by
  have h := (((hasDerivAt_id α).const_mul 6).exp.mul_const (m ^ 2 * φ ^ 2 / (2 * β ^ 2)))
  unfold P
  convert h using 1
  · funext x; simp; ring
  · simp; ring

theorem dP_phi (β m α φ : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (fun y => P β m α y) (Pphi β m α φ) φ := by
  have h := ((hasDerivAt_id φ).pow 2).const_mul (Real.exp (6 * α) * m ^ 2 / (2 * β ^ 2))
  unfold P Pphi
  convert h using 1
  · funext y; simp; ring
  · simp; field_simp

theorem dPphi_phi (β m α φ : ℝ) :
    HasDerivAt (fun y => Pphi β m α y) (Pphiphi β m α) φ := by
  have h := (hasDerivAt_id φ).const_mul (Real.exp (6 * α) * m ^ 2 / β ^ 2)
  unfold Pphi Pphiphi
  convert h using 1
  · funext y; simp; ring
  · simp

theorem dPphi_alpha (β m α φ : ℝ) :
    HasDerivAt (fun x => Pphi β m x φ) (6 * Pphi β m α φ) α := by
  have h := (((hasDerivAt_id α).const_mul 6).exp.mul_const (m ^ 2 * φ / β ^ 2))
  unfold Pphi
  convert h using 1
  · funext x; simp; ring
  · simp; ring

/-- Schranke der ersten phi-Ableitung auf der Raute (R ≥ 1/3). -/
theorem Pphi_le {β m a T R α φ : ℝ} (hR : 1 / 3 ≤ R) (h : inD a T R α φ) :
    |Pphi β m α φ| ≤ Real.exp (6 * (a + T)) * m ^ 2 * R / β ^ 2 := by
  obtain ⟨d, hd, hα, hφ⟩ := dreieck_geom h
  unfold Pphi
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg m),
    abs_of_nonneg (sq_nonneg β)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg β)
  have hl := lin_exp hR hd
  have h36 : Real.exp (3 * d) ≤ Real.exp (6 * d) := Real.exp_le_exp.mpr (by linarith)
  have hR0 : 0 ≤ R := by linarith
  have hφ' : |φ| ≤ R * Real.exp (6 * d) := by nlinarith
  have he : Real.exp (6 * α) * Real.exp (6 * d) ≤ Real.exp (6 * (a + T)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hm : 0 ≤ m ^ 2 := sq_nonneg m
  have hE : 0 ≤ Real.exp (6 * α) := (Real.exp_pos _).le
  calc Real.exp (6 * α) * m ^ 2 * |φ| ≤ Real.exp (6 * α) * m ^ 2 * (R * Real.exp (6 * d)) :=
        mul_le_mul_of_nonneg_left hφ' (mul_nonneg hE hm)
    _ = (Real.exp (6 * α) * Real.exp (6 * d)) * m ^ 2 * R := by ring
    _ ≤ Real.exp (6 * (a + T)) * m ^ 2 * R := by
        apply mul_le_mul_of_nonneg_right _ hR0
        exact mul_le_mul_of_nonneg_right he hm

/-- Schranke der zweiten phi-Ableitung auf der Raute. -/
theorem Pphiphi_le {β m a T R α φ : ℝ} (h : inD a T R α φ) :
    Pphiphi β m α ≤ Real.exp (6 * (a + T)) * m ^ 2 / β ^ 2 := by
  unfold Pphiphi
  apply div_le_div_of_nonneg_right _ (sq_nonneg β)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
  apply Real.exp_le_exp.mpr
  linarith [le_abs_self (α - a), h.1]

/-- Für R = 1/2 sind die sechs Schranken P_max, 6 P_max, 36 P_max, 4 P_max, 8 P_max, 24 P_max;
ihr Maximum, die C^2-Norm, ist 36 P_max. -/
theorem C2_norm_halb (β m a T : ℝ) :
    let p := Pmax β m a T (1 / 2)
    Real.exp (6 * (a + T)) * m ^ 2 * (1 / 2) / β ^ 2 = 4 * p ∧
    Real.exp (6 * (a + T)) * m ^ 2 / β ^ 2 = 8 * p ∧
    6 * (Real.exp (6 * (a + T)) * m ^ 2 * (1 / 2) / β ^ 2) = 24 * p ∧
    max (max p (6 * p)) (max (36 * p) (max (4 * p) (max (8 * p) (24 * p)))) = 36 * p := by
  intro p
  have hp : 0 ≤ p := by unfold p Pmax; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold p Pmax; ring
  · unfold p Pmax; ring
  · unfold p Pmax; ring
  · have h1 : max p (6 * p) = 6 * p := max_eq_right (by linarith)
    have h2 : max (8 * p) (24 * p) = 24 * p := max_eq_right (by linarith)
    have h3 : max (4 * p) (24 * p) = 24 * p := max_eq_right (by linarith)
    have h4 : max (36 * p) (24 * p) = 36 * p := max_eq_left (by linarith)
    have h5 : max (6 * p) (36 * p) = 36 * p := max_eq_right (by linarith)
    rw [h1, h2, h3, h4, h5]

end
end PotentialSchranken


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
