import Lean
import Mathlib
/-
Beweis: Fourierform, Rang und Kontrollpunkt der korrigierten K=1-Kette
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KorrigierteKette; Funktional/Modenturm/Trimmung/GalerkinProjektionen
Aussage: Für den K=1-Ansatz mit H_theta = -P'/3 + P alpha' + p phi' ist das Residual r = -H_theta punktweise gleich C_0 + 2C_s sin + 2C_c cos + (-a_1 P_1 + b_1 P_c - p_q q) sin 2theta + (-a_1 P_c - b_1 P_1) cos 2theta mit C_0 = b_1 P_1 - a_1 P_c, C_s = -P_c/3 + P_0 b_1/2, C_c = P_1/3 - (P_0 a_1 + p_0 q)/2; für konstantes P = P_0 und konstantes phi ist H_theta = P_0 (a_1 cos - b_1 sin), im Vergleichsmodell null; die 3x3-Klammermatrix der Projektionen hat Determinante null und den 2x2-Minor ({C_0,C_s})^2 = (C_c + p_0 q/2)^2, auf der Primärfläche C_c = 0 ist {C_0,C_s} = -p_0 q/2 und {C_0,C_c} = C_s, also Rang genau 2 bei p_0 q ungleich 0; am Kontrollpunkt beta = 1, m = 0, a_0 = a_1 = b_1 = c = P_c = p_q = 0, p_0 = 1, q = 1/3, P_1 = 1/2, P_0 = sqrt 5/3 verschwinden die drei Projektionen, {C_0,C_s} = -1/6, die gemittelte Hamilton-Constraint ist exakt null mit den Blöcken -19/36, 1/2 und 1/36, und die reduzierte kinetische Form ist -1/18.
-/



/-!
Abschnitt 19.11. Die Klammeridentitaeten selbst stehen in `KorrigierteKette`; hier folgen
die punktweise Fourierform des Residuals mit den beiden Leckkomponenten, die Negativprobe,
die Rangaussage auf der Primaerflaeche und der Kontrollpunkt.
-/

noncomputable section

open Real MvPolynomial

namespace KorrigierteKetteFourier

/-! Punktweise Fourierform -/

/-- Dichte der korrigierten Constraint fuer den K=1-Ansatz:
P' = 2P_1 cos - 2P_c sin, alpha' = a_1 cos - b_1 sin, phi' = q cos. -/
def hTheta (a1 b1 P0 P1 Pc p0 pq q θ : ℝ) : ℝ :=
  -((2 * P1 * cos θ - 2 * Pc * sin θ) / 3)
    + (P0 + 2 * P1 * sin θ + 2 * Pc * cos θ) * (a1 * cos θ - b1 * sin θ)
    + (p0 + 2 * pq * sin θ) * (q * cos θ)

theorem P_strich (P0 P1 Pc θ : ℝ) :
    HasDerivAt (fun θ => P0 + 2 * P1 * sin θ + 2 * Pc * cos θ)
      (2 * P1 * cos θ - 2 * Pc * sin θ) θ := by
  have h := (((hasDerivAt_sin θ).const_mul (2 * P1)).add ((hasDerivAt_cos θ).const_mul
    (2 * Pc))).const_add P0
  convert h using 1
  · funext θ
    simp only [Pi.add_apply]
    ring
  · ring

theorem alpha_strich (a0 a1 b1 θ : ℝ) :
    HasDerivAt (fun θ => a0 + a1 * sin θ + b1 * cos θ) (a1 * cos θ - b1 * sin θ) θ := by
  have h := (((hasDerivAt_sin θ).const_mul a1).add ((hasDerivAt_cos θ).const_mul b1)).const_add a0
  convert h using 1
  · funext θ
    simp only [Pi.add_apply]
    ring
  · ring

/-- r = -H_theta = C_0 + 2 C_s sin + 2 C_c cos + Leck(sin 2theta) + Leck(cos 2theta). -/
theorem residual_fourier (a1 b1 P0 P1 Pc p0 pq q θ : ℝ) :
    -hTheta a1 b1 P0 P1 Pc p0 pq q θ
      = (b1 * P1 - a1 * Pc) + 2 * (-(1 / 3) * Pc + 1 / 2 * P0 * b1) * sin θ
        + 2 * (1 / 3 * P1 - 1 / 2 * (P0 * a1 + p0 * q)) * cos θ
        + (-a1 * P1 + b1 * Pc - pq * q) * sin (2 * θ) + (-a1 * Pc - b1 * P1) * cos (2 * θ) := by
  unfold hTheta
  rw [sin_two_mul, cos_two_mul]
  linear_combination (2 * b1 * P1) * sin_sq_add_cos_sq θ

/-- Im Vergleichsmodell (ohne P alpha') bleibt nur das sin 2theta-Leck -p_q q. -/
theorem vergleich_fourier (P1 Pc p0 pq q θ : ℝ) :
    (2 * P1 * cos θ - 2 * Pc * sin θ) / 3 - (p0 + 2 * pq * sin θ) * (q * cos θ)
      = 2 * (-(1 / 3) * Pc) * sin θ + 2 * (1 / 3 * P1 - 1 / 2 * (p0 * q)) * cos θ
        - pq * q * sin (2 * θ) := by
  rw [sin_two_mul]
  ring

/-- Negativprobe: konstantes P = P_0, konstantes phi, inhomogenes alpha. -/
theorem negativprobe (a1 b1 P0 p0 θ : ℝ) :
    hTheta a1 b1 P0 0 0 p0 0 0 θ = P0 * (a1 * cos θ - b1 * sin θ) ∧
      (2 * 0 * cos θ - 2 * 0 * sin θ) / 3 - (p0 + 2 * 0 * sin θ) * (0 * cos θ) = 0 := by
  unfold hTheta
  constructor <;> ring

/-! Klammermatrix der korrigierten Projektionen -/

abbrev R := MvPolynomial ℕ ℚ

def d (i : ℕ) : R → R := fun p => (pderiv i) p

@[simp] theorem d_X (i j : ℕ) : d i (X j) = (if j = i then (1 : R) else 0) := by
  unfold d
  simp [pderiv_X, Pi.single_apply]

@[simp] theorem d_C (i : ℕ) (c : ℚ) : d i (C c) = 0 := by
  unfold d
  exact pderiv_C

@[simp] theorem d_mul (i : ℕ) (f g : R) : d i (f * g) = d i f * g + f * d i g := by
  unfold d
  exact pderiv_mul

@[simp] theorem d_add (i : ℕ) (f g : R) : d i (f + g) = d i f + d i g := by
  unfold d
  exact (pderiv i).map_add f g

@[simp] theorem d_sub (i : ℕ) (f g : R) : d i (f - g) = d i f - d i g := by
  unfold d
  exact (pderiv i).map_sub f g

/-- Indizes 0 = a_0, 1 = a_1, 2 = b_1, 3 = c, 4 = q, 5 = P_0, 6 = P_1, 7 = P_c, 8 = p_0,
9 = p_q; Poisson-Klammer ueber die Paare (i, i+5). -/
def pb (f g : R) : R :=
  (d 0 f * d 5 g - d 5 f * d 0 g) + (d 1 f * d 6 g - d 6 f * d 1 g) +
    (d 2 f * d 7 g - d 7 f * d 2 g) + (d 3 f * d 8 g - d 8 f * d 3 g) +
    (d 4 f * d 9 g - d 9 f * d 4 g)

@[simp] def C0 : R := X 2 * X 6 - X 1 * X 7
@[simp] def Cs : R := C (1 / 2) * X 5 * X 2 - C (1 / 3) * X 7
@[simp] def Cc : R := C (1 / 3) * X 6 - C (1 / 2) * (X 5 * X 1 + X 8 * X 4)

theorem pb_C0_Cs : pb C0 Cs = -(Cc + C (1 / 2) * X 8 * X 4) := by
  apply MvPolynomial.funext
  intro x
  simp [pb]
  ring

theorem pb_C0_Cc : pb C0 Cc = Cs := by
  apply MvPolynomial.funext
  intro x
  simp [pb]
  ring

theorem pb_Cs_Cc : pb Cs Cc = 0 := by
  apply MvPolynomial.funext
  intro x
  simp [pb]

/-- Klammermatrix der drei Projektionen. -/
def klammerMatrix : Matrix (Fin 3) (Fin 3) R :=
  !![0, pb C0 Cs, pb C0 Cc; -pb C0 Cs, 0, pb Cs Cc; -pb C0 Cc, -pb Cs Cc, 0]

theorem klammerMatrix_det : klammerMatrix.det = 0 := by
  rw [klammerMatrix, Matrix.det_fin_three]
  simp
  ring

theorem klammerMatrix_minor :
    klammerMatrix 0 0 * klammerMatrix 1 1 - klammerMatrix 0 1 * klammerMatrix 1 0
      = (Cc + C (1 / 2) * X 8 * X 4) ^ 2 := by
  have h : klammerMatrix 0 0 * klammerMatrix 1 1 - klammerMatrix 0 1 * klammerMatrix 1 0
      = pb C0 Cs ^ 2 := by
    simp [klammerMatrix]
    ring
  rw [h, pb_C0_Cs]
  ring

/-- Auf der Primaerflaeche C_c = 0 (reeller Punkt x): {C_0, C_s} = -p_0 q/2, {C_0, C_c} = C_s,
{C_s, C_c} = 0, und bei p_0 q ungleich 0 ist der Minor ungleich null, die Determinante null:
Rang genau 2. -/
theorem rang_zwei (x : ℕ → ℝ) (hC : aeval x Cc = 0) (hpq : x 8 * x 4 ≠ 0) :
    aeval x (pb C0 Cs) = -(1 / 2) * (x 8 * x 4) ∧ aeval x (pb C0 Cc) = aeval x Cs ∧
      aeval x (pb Cs Cc) = 0 ∧
      aeval x (klammerMatrix 0 0 * klammerMatrix 1 1 - klammerMatrix 0 1 * klammerMatrix 1 0) ≠ 0
      ∧ aeval x klammerMatrix.det = 0 := by
  refine ⟨?_, by rw [pb_C0_Cc], by rw [pb_Cs_Cc, map_zero], ?_, by rw [klammerMatrix_det, map_zero]⟩
  · rw [pb_C0_Cs, map_neg, map_add, hC]
    simp
    ring
  · rw [klammerMatrix_minor, map_pow, map_add, hC]
    simp
    exact ⟨left_ne_zero_of_mul hpq, right_ne_zero_of_mul hpq⟩

/-! Kontrollpunkt -/

/-- Die drei korrigierten Projektionen als reelle Funktionen. -/
def C0r (a1 b1 P1 Pc : ℝ) : ℝ := b1 * P1 - a1 * Pc
def Csr (b1 P0 Pc : ℝ) : ℝ := -(1 / 3) * Pc + 1 / 2 * P0 * b1
def Ccr (a1 P0 P1 p0 q : ℝ) : ℝ := 1 / 3 * P1 - 1 / 2 * (P0 * a1 + p0 * q)

theorem kontrollpunkt_projektionen :
    C0r 0 0 (1 / 2) 0 = 0 ∧ Csr 0 (√5 / 3) 0 = 0 ∧ Ccr 0 (√5 / 3) (1 / 2) 1 (1 / 3) = 0 ∧
      1 / 2 * (√5 / 3) * 0 - 1 / 3 * (1 / 2 : ℝ) = -(1 / 6) := by
  unfold C0r Csr Ccr
  refine ⟨by ring, by ring, by ring, by ring⟩

def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

theorem mittel_quadratisch (a0 a1 a2 : ℝ) :
    mittel (fun θ => a0 + a1 * sin θ + a2 * sin θ ^ 2) = a0 + a2 / 2 := by
  unfold mittel
  have h1 : IntervalIntegrable (fun θ => a0 + a1 * sin θ) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous (fun θ => a0 + a1 * sin θ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => a2 * sin θ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous (fun θ => a2 * sin θ ^ 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ => a1 * sin θ) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous (fun θ => a1 * sin θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add intervalIntegrable_const h3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    integral_sin_sq]
  simp
  field_simp

/-- Gemittelte Hamilton-Dichte bei alpha = 0 (a_0 = a_1 = b_1 = 0), beta = 1, m = 0:
1/2 (-P^2 + p^2) - (alpha')^2/6 + (phi')^2/2 mit P = sqrt 5/3 + sin, p = 1, phi' = cos/3. -/
def dichteKP (θ : ℝ) : ℝ :=
  1 / 2 * (-(√5 / 3 + 2 * (1 / 2) * sin θ) ^ 2 + 1 ^ 2) - (0 * cos θ) ^ 2 / 6
    + (1 / 3 * cos θ) ^ 2 / 2

theorem kontrollpunkt_hamilton :
    mittel (fun θ => -(1 / 2) * (√5 / 3 + 2 * (1 / 2) * sin θ) ^ 2) = -(19 / 36) ∧
      mittel (fun θ => (1 / 3 * cos θ) ^ 2 / 2) = 1 / 36 ∧ mittel dichteKP = 0 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g : (fun θ => -(1 / 2) * (√5 / 3 + 2 * (1 / 2) * sin θ) ^ 2)
      = fun θ => -(1 / 2) * (√5 / 3) ^ 2 + (-(√5 / 3)) * sin θ + (-(1 / 2)) * sin θ ^ 2 := by
    funext θ
    ring
  have r : (fun θ => (1 / 3 * cos θ) ^ 2 / 2) = fun θ => 1 / 18 + 0 * sin θ + (-(1 / 18)) * sin θ ^ 2 := by
    funext θ
    rw [mul_pow, cos_sq']
    ring
  have t : dichteKP = fun θ => (-(1 / 2) * (√5 / 3) ^ 2 + 1 / 2 + 1 / 18) + (-(√5 / 3)) * sin θ
      + (-(1 / 2) - 1 / 18) * sin θ ^ 2 := by
    funext θ
    unfold dichteKP
    simp only [mul_pow, cos_sq']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [g, mittel_quadratisch]
    rw [div_pow, h5]
    norm_num
  · rw [r, mittel_quadratisch]
    norm_num
  · rw [t, mittel_quadratisch]
    rw [div_pow, h5]
    norm_num

/-- Reduzierte kinetische Form am Kontrollpunkt: -P_0^2 + (1 - 9q^2/2) p_0^2 = -1/18. -/
theorem kontrollpunkt_kinetisch :
    -(√5 / 3) ^ 2 + (1 - 9 / 2 * (1 / 3 : ℝ) ^ 2) * 1 ^ 2 = -(1 / 18) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h5]
  norm_num

end KorrigierteKetteFourier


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
