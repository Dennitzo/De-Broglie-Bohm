import Lean
import Mathlib
/-
Beweis: Modeninventar, Projektionen, Dirac-Klammer und Kontrollpunkte des K=2-Sektors
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/DiracKlammerZweiModen; Funktional/Modenturm/Kette/KorrigierteKetteFourier
Aussage: Für alpha = a_0 + A sin + B cos 2theta, phi = c + q sin + k cos 2theta, P = P_0 + 2P_1 sin + 2P_B cos 2theta, p = p_0 + 2p_q sin + 2p_k cos 2theta ist r = P'/3 - P alpha' - p phi' punktweise gleich c_1 cos + s_2 sin 2theta + c_3 cos 3theta + s_4 sin 4theta mit den gedruckten Koeffizienten; die Jacobi-Determinante von (c_1, s_2) nach (P_0, P_B) ist 2A(3B+2)/3, die nach (P_1, P_B) ist -A^2 - 8B/3 - 8/9; für A ungleich 0 und 3B+2 ungleich 0 lösen die gedruckten P_0, P_B beide Projektionen, und die Lecks c_3, s_4 nehmen die gedruckten Werte an und verschwinden nicht identisch; in der kanonischen Klammer der zwölf Variablen ist K = {c_1, s_2} = 3AP_0 + AP_B + 2BP_1 - 2P_1 + 2kp_q + 3p_0 q + p_k q, die Zähler der Dirac-Klammern sind A^2 + 8B/3 + 8/9, 2AP_0 - 8P_1/3 + 2kp_q + 3p_0 q + p_k q und AP_0 + AP_B + 2BP_1 + 2P_1/3 + 2kp_q + 3p_0 q + p_k q; der erste Zähler ist für B >= -1/3 nichtnegativ und verschwindet dort nur bei A = 0, B = -1/3; für die Testfunktionen H = A^2 P_1 + AB + P_0 + k p_k + p_0 q und f = A^3 + A P_1 + B p_0 - p_q q sind die Multiplikatorzähler {s_2, H} und -{c_1, H} die gedruckten Polynome, sie erhalten beide Projektionen und reproduzieren K {f, H}_D; an den vier Kontrollpunkten der Tabelle gelten c_1 = s_2 = s_4 = 0, c_3 = -1/9 und die gedruckten Werte von det J, K und {A,B}_D.
-/



/-!
Abschnitt 19.15. Die abstrakte Dirac-Algebra (Schiefsymmetrie, Annullierung, inverse
Klammermatrix) steht in `DiracKlammerZweiModen`; hier werden die konkreten Polynome des
Sektors K = 2 nachgerechnet.
-/

noncomputable section

open Real MvPolynomial

namespace ZweiModenSektor

/-! Punktweises Modeninventar -/

/-- r = P'/3 - P alpha' - p phi' mit P' = 2P_1 cos - 4P_B sin 2theta, alpha' = A cos - 2B sin 2theta,
phi' = q cos - 2k sin 2theta. -/
def residual (A B q k P0 P1 PB p0 pq pk θ : ℝ) : ℝ :=
  (2 * P1 * cos θ - 4 * PB * sin (2 * θ)) / 3
    - (P0 + 2 * P1 * sin θ + 2 * PB * cos (2 * θ)) * (A * cos θ - 2 * B * sin (2 * θ))
    - (p0 + 2 * pq * sin θ + 2 * pk * cos (2 * θ)) * (q * cos θ - 2 * k * sin (2 * θ))

def c1 (A B q k P0 P1 PB p0 pq pk : ℝ) : ℝ :=
  -A * P0 - A * PB + 2 * B * P1 + 2 / 3 * P1 + 2 * k * pq - p0 * q - pk * q
def s2 (A B q k P0 P1 PB p0 pq : ℝ) : ℝ :=
  -A * P1 + 2 * B * P0 - 4 / 3 * PB + 2 * k * p0 - pq * q
def c3 (A B q k P1 PB pq pk : ℝ) : ℝ := -A * PB - 2 * B * P1 - 2 * k * pq - pk * q
def s4 (B k PB pk : ℝ) : ℝ := 2 * B * PB + 2 * k * pk

theorem P_strich (P0 P1 PB θ : ℝ) :
    HasDerivAt (fun θ => P0 + 2 * P1 * sin θ + 2 * PB * cos (2 * θ))
      (2 * P1 * cos θ - 4 * PB * sin (2 * θ)) θ := by
  have h2 : HasDerivAt (fun θ => cos (2 * θ)) (-sin (2 * θ) * 2) θ := by
    simpa using (hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
  have h := (((hasDerivAt_sin θ).const_mul (2 * P1)).add (h2.const_mul (2 * PB))).const_add P0
  convert h using 1
  · funext θ
    simp only [Pi.add_apply]
    ring
  · ring

theorem modeninventar (A B q k P0 P1 PB p0 pq pk θ : ℝ) :
    residual A B q k P0 P1 PB p0 pq pk θ
      = c1 A B q k P0 P1 PB p0 pq pk * cos θ + s2 A B q k P0 P1 PB p0 pq * sin (2 * θ)
        + c3 A B q k P1 PB pq pk * cos (3 * θ) + s4 B k PB pk * sin (4 * θ) := by
  have h4 : sin (4 * θ) = 2 * (2 * sin θ * cos θ) * (2 * cos θ ^ 2 - 1) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, sin_two_mul, sin_two_mul, cos_two_mul]
  unfold residual c1 s2 c3 s4
  rw [h4, cos_three_mul, sin_two_mul, cos_two_mul]
  linear_combination (8 * cos θ * (B * P1 + k * pq)) * sin_sq_add_cos_sq θ

/-! Aufloesung der beiden Projektionen und Lecks -/

def P0sol (A B q k P1 p0 pq pk : ℝ) : ℝ :=
  (9 * A ^ 2 * P1 - 18 * A * k * p0 + 9 * A * pq * q + 24 * B * P1 + 8 * P1 + 24 * k * pq
    - 12 * p0 * q - 12 * pk * q) / (6 * A * (3 * B + 2))
def PBsol (A B q k P1 p0 pq pk : ℝ) : ℝ :=
  (-3 * A ^ 2 * P1 + 6 * A * k * p0 - 3 * A * pq * q + 12 * B ^ 2 * P1 + 4 * B * P1
    + 12 * B * k * pq - 6 * B * p0 * q - 6 * B * pk * q) / (2 * A * (3 * B + 2))

theorem jacobi_P0_PB (A B : ℝ) :
    Matrix.det !![-A, -A; 2 * B, -(4 / 3)] = 2 * A * (3 * B + 2) / 3 := by
  rw [Matrix.det_fin_two_of]
  ring

theorem jacobi_P1_PB (A B : ℝ) :
    Matrix.det !![2 * B + 2 / 3, -A; -A, -(4 / 3)] = -A ^ 2 - 8 * B / 3 - 8 / 9 := by
  rw [Matrix.det_fin_two_of]
  ring

theorem aufloesung (A B q k P1 p0 pq pk : ℝ) (hA : A ≠ 0) (hB : 3 * B + 2 ≠ 0) :
    c1 A B q k (P0sol A B q k P1 p0 pq pk) P1 (PBsol A B q k P1 p0 pq pk) p0 pq pk = 0 ∧
      s2 A B q k (P0sol A B q k P1 p0 pq pk) P1 (PBsol A B q k P1 p0 pq pk) p0 pq = 0 := by
  unfold c1 s2 P0sol PBsol
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * B + 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hD ▸ hB
  have hB3 : B = (D - 2) / 3 := by rw [hD]; ring
  rw [← hD]
  subst hB3
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem lecks (A B q k P1 p0 pq pk : ℝ) (hA : A ≠ 0) (hB : 3 * B + 2 ≠ 0) :
    c3 A B q k P1 (PBsol A B q k P1 p0 pq pk) pq pk
      = (3 * A ^ 2 * P1 - 6 * A * k * p0 + 3 * A * pq * q - 24 * B ^ 2 * P1 - 12 * B * P1
        - 24 * B * k * pq + 6 * B * p0 * q - 8 * k * pq - 4 * pk * q) / (2 * (3 * B + 2)) ∧
    s4 B k (PBsol A B q k P1 p0 pq pk) pk
      = -(3 * A ^ 2 * B * P1 - 6 * A * B * k * p0 - 6 * A * B * k * pk + 3 * A * B * pq * q
        - 4 * A * k * pk - 12 * B ^ 3 * P1 - 4 * B ^ 2 * P1 - 12 * B ^ 2 * k * pq
        + 6 * B ^ 2 * p0 * q + 6 * B ^ 2 * pk * q) / (A * (3 * B + 2)) := by
  unfold c3 s4 PBsol
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * B + 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hD ▸ hB
  have hB3 : B = (D - 2) / 3 := by rw [hD]; ring
  rw [← hD]
  subst hB3
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Die Lecks verschwinden nicht identisch (A = 1, B = 0, P_1 = 1, sonst 0). -/
theorem lecks_nicht_null :
    c3 1 0 0 0 1 (PBsol 1 0 0 0 1 0 0 0) 0 0 ≠ 0 ∧ s4 1 1 (PBsol 1 1 0 1 1 0 0 1) 1 ≠ 0 := by
  unfold c3 s4 PBsol
  norm_num

/-- Zaehler von {A,B}_D: fuer B >= -1/3 nichtnegativ, null nur bei A = 0, B = -1/3. -/
theorem zaehler_nichtnegativ (A B : ℝ) (hB : -(1 / 3) ≤ B) :
    0 ≤ A ^ 2 + 8 / 3 * B + 8 / 9 ∧
      (A ^ 2 + 8 / 3 * B + 8 / 9 = 0 ↔ A = 0 ∧ B = -(1 / 3)) := by
  refine ⟨by nlinarith [sq_nonneg A], ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]; norm_num⟩⟩
  have hA : A ^ 2 = 0 := by nlinarith [sq_nonneg A]
  refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hA, by nlinarith⟩

/-! Klammeralgebra in den zwoelf kanonischen Variablen -/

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

@[simp] theorem d_neg (i : ℕ) (f : R) : d i (-f) = -d i f := by
  unfold d
  exact (pderiv i).map_neg f

/-- Indizes 0 = a_0, 1 = A, 2 = B, 3 = c, 4 = q, 5 = k, 6 = P_0, 7 = P_1, 8 = P_B, 9 = p_0,
10 = p_q, 11 = p_k; Klammer ueber die Paare (i, i+6). -/
def pb (f g : R) : R :=
  (d 0 f * d 6 g - d 6 f * d 0 g) + (d 1 f * d 7 g - d 7 f * d 1 g) +
    (d 2 f * d 8 g - d 8 f * d 2 g) + (d 3 f * d 9 g - d 9 f * d 3 g) +
    (d 4 f * d 10 g - d 10 f * d 4 g) + (d 5 f * d 11 g - d 11 f * d 5 g)

@[simp] def A' : R := X 1
@[simp] def B' : R := X 2
@[simp] def P1' : R := X 7
@[simp] def PB' : R := X 8

@[simp] def C1 : R :=
  -(X 1 * X 6) - X 1 * X 8 + C 2 * X 2 * X 7 + C (2 / 3) * X 7 + C 2 * X 5 * X 10 - X 9 * X 4
    - X 11 * X 4
@[simp] def C2 : R :=
  -(X 1 * X 7) + C 2 * X 2 * X 6 - C (4 / 3) * X 8 + C 2 * X 5 * X 9 - X 10 * X 4

@[simp] def Kp : R :=
  C 3 * X 1 * X 6 + X 1 * X 8 + C 2 * X 2 * X 7 - C 2 * X 7 + C 2 * X 5 * X 10 + C 3 * X 9 * X 4
    + X 11 * X 4

theorem klammer_K : pb C1 C2 = Kp := by
  apply MvPolynomial.funext
  intro x
  simp [pb]
  ring

theorem dirac_zaehler :
    pb A' B' = 0 ∧
    pb A' C1 * pb C2 B' - pb A' C2 * pb C1 B' = X 1 ^ 2 + C (8 / 3) * X 2 + C (8 / 9) ∧
    Kp * pb A' P1' + (pb A' C1 * pb C2 P1' - pb A' C2 * pb C1 P1')
      = C 2 * X 1 * X 6 - C (8 / 3) * X 7 + C 2 * X 5 * X 10 + C 3 * X 9 * X 4 + X 11 * X 4 ∧
    Kp * pb B' PB' + (pb B' C1 * pb C2 PB' - pb B' C2 * pb C1 PB')
      = X 1 * X 6 + X 1 * X 8 + C 2 * X 2 * X 7 + C (2 / 3) * X 7 + C 2 * X 5 * X 10
        + C 3 * X 9 * X 4 + X 11 * X 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro x <;> simp [pb] <;> ring

/-- Testfunktionen der Multiplikatorpruefung. -/
@[simp] def Ht : R := X 1 * X 1 * X 7 + X 1 * X 2 + X 6 + X 5 * X 11 + X 9 * X 4
@[simp] def ft : R := X 1 * X 1 * X 1 + X 1 * X 7 + X 2 * X 9 - X 10 * X 4

@[simp] def U1 : R := X 1 ^ 2 * X 7 + X 1 * X 2 + C (4 / 3) * X 1 + C 2 * X 5 * X 9 + X 9 * X 4
@[simp] def U2 : R :=
  X 1 ^ 2 * X 6 + X 1 ^ 2 * X 8 - X 1 ^ 2 + C 4 * X 1 * X 2 * X 7 + C (4 / 3) * X 1 * X 7
    + C 2 * X 2 ^ 2 + C (2 / 3) * X 2 + C 2 * X 5 * X 9 - C 2 * X 5 * X 10 - X 11 * X 4

/-- Multiplikatorzaehler u^1 K = {C_2, H}, u^2 K = -{C_1, H}; sie erhalten beide Projektionen,
und K({f,H} + u^1{f,C_1} + u^2{f,C_2}) = K{f,H} + {f,C_1}{C_2,H} - {f,C_2}{C_1,H}. -/
theorem multiplikatoren :
    pb C2 Ht = U1 ∧ -(pb C1 Ht) = U2 ∧
    Kp * pb C1 Ht + pb C1 C2 * U2 = 0 ∧
    Kp * pb C2 Ht + pb C2 C1 * U1 = 0 ∧
    Kp * pb ft Ht + U1 * pb ft C1 + U2 * pb ft C2
      = Kp * pb ft Ht + (pb ft C1 * pb C2 Ht - pb ft C2 * pb C1 Ht) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro x <;> simp [pb] <;> ring

/-! Kontrollpunkte der Tabelle: q = k = 1/3, p_0 = 1, P_1 = 2/3, p_q = p_k = 0 -/

def Kr (A B q k P0 P1 PB p0 pq pk : ℝ) : ℝ :=
  3 * A * P0 + A * PB + 2 * B * P1 - 2 * P1 + 2 * k * pq + 3 * p0 * q + pk * q

theorem punkt_1 :
    c1 (1 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 3) 1 0 0 = 0 ∧
    s2 (1 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 3) 1 0 = 0 ∧
    c3 (1 / 3) 0 (1 / 3) (1 / 3) (2 / 3) (1 / 3) 0 0 = -(1 / 9) ∧ s4 0 (1 / 3) (1 / 3) 0 = 0 ∧
    2 * (1 / 3 : ℝ) * (3 * 0 + 2) / 3 = 4 / 9 ∧ Kr (1 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 3) 1 0 0 = -(2 / 9)
    ∧ ((1 / 3 : ℝ) ^ 2 + 8 / 3 * 0 + 8 / 9) / (-(2 / 9)) = -(9 / 2) := by
  unfold c1 s2 c3 s4 Kr
  norm_num

theorem punkt_2 :
    c1 (2 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 6) 1 0 0 = 0 ∧
    s2 (2 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 6) 1 0 = 0 ∧
    c3 (2 / 3) 0 (1 / 3) (1 / 3) (2 / 3) (1 / 6) 0 0 = -(1 / 9) ∧ s4 0 (1 / 3) (1 / 6) 0 = 0 ∧
    2 * (2 / 3 : ℝ) * (3 * 0 + 2) / 3 = 8 / 9 ∧ Kr (2 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (1 / 6) 1 0 0 = -(2 / 9)
    ∧ ((2 / 3 : ℝ) ^ 2 + 8 / 3 * 0 + 8 / 9) / (-(2 / 9)) = -6 := by
  unfold c1 s2 c3 s4 Kr
  norm_num

/-- Punkte 3 und 4 (Vorzeichen e = -1 bzw. +1): A = 1/2 + e sqrt 11/6, B = 1/12,
P_0 = -2 + e 2 sqrt 11/3, P_B = 0. -/
theorem punkte_3_4 (e : ℝ) (he : e ^ 2 = 1) :
    let r := √11
    let A := 1 / 2 + e * r / 6
    let P0 := -2 + e * 2 * r / 3
    c1 A (1 / 12) (1 / 3) (1 / 3) P0 (2 / 3) 0 1 0 0 = 0 ∧
    s2 A (1 / 12) (1 / 3) (1 / 3) P0 (2 / 3) 0 1 0 = 0 ∧
    c3 A (1 / 12) (1 / 3) (1 / 3) (2 / 3) 0 0 0 = -(1 / 9) ∧ s4 (1 / 12) (1 / 3) 0 0 = 0 ∧
    2 * A * (3 * (1 / 12) + 2) / 3 = 3 / 4 + e * r / 4 ∧
    Kr A (1 / 12) (1 / 3) (1 / 3) P0 (2 / 3) 0 1 0 0 = 4 / 9 ∧
    (A ^ 2 + 8 / 3 * (1 / 12) + 8 / 9) / (4 / 9) = 15 / 4 + e * (3 * r / 8) := by
  intro r A P0
  have h11 : r ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [A, P0]
  unfold c1 s2 c3 s4 Kr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-(1 / 9) * e ^ 2) * h11 + (-(11 / 9)) * he
  · ring
  · ring
  · ring
  · ring
  · linear_combination (1 / 3 * e ^ 2) * h11 + (11 / 3) * he
  · linear_combination (1 / 16 * e ^ 2) * h11 + (11 / 16) * he

end ZweiModenSektor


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
