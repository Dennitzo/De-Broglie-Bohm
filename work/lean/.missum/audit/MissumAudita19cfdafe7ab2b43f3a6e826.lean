import Lean
import Mathlib
/-
Beweis: Kovariante ADM-Legendre-Identitäten mit Shift
Kapitel: 5
Baut auf: GeometrieFeld/ADM/ADMConstraintLegendre
Aussage: Für eine symmetrische invertierbare Raummetrik h_{ij} (nicht nur im Orthonormalrahmen), symmetrisches K_{ij} und π^{ij} = c(K^{ij} - h^{ij}K) mit c ≠ 0 (c = √h/(2κ)) gelten π = -2cK, die Spurumkehr K^{ij} = c^{-1}(π^{ij} - (1/2)h^{ij}π), π^{ij}π_{ij} - (1/2)π^2 = c^2(K_{ij}K^{ij} - K^2), π^{ij}K_{ij} = L_kin/N, π^{ij}ḣ_{ij} = 2L_kin + π^{ij}S_{ij} für ḣ = S + 2NK mit beliebigem Shiftanteil S, die Legendre-Transformierte π^{ij}ḣ_{ij} - L_kin = (N/c)(π^{ij}π_{ij} - (1/2)π^2) + π^{ij}S_{ij}, die Impulsableitung von H_kin = (N/c)(π^{ij}π_{ij} - (1/2)π^2) ist (2N/c)(π_{ij} - (1/2)h_{ij}π) und gibt am Impuls von K genau 2NK_{ij} zurück, die Variation von h_{ik}h_{jl}π^{ij}π^{kl} nach h_{ij} bei festem π ist 2π^{ik}π^{j}_{k}, für symmetrisches π gilt π^{ij}(M_{ij} + M_{ji}) = 2π^{ij}M_{ij}, und im homogenen Fall K = H h ist π^{ij} = -2cH h^{ij} sowie K_{ij}K^{ij} - K^2 = -6H^2.
-/



/-!
Kovariante Legendre-Identitäten (Abschnitte 5.6 bis 5.8 und 5.11)

`h` ist die Raummetrik, `hi` ihre Inverse. Untere Tensoren (`K`, `S`, `δ`)
und obere Tensoren (`P` für `π^{ij}`) sind 3x3-Matrizen; die Kontraktion
`P^{ij}A_{ij}` ist `tr(P Aᵀ)`, Hochziehen ist `hi * K * hi`, Herunterziehen
`h * P * h`. Das Dichtegewicht steckt in der Konstante `c = √h/(2κ)`.
Gegenüber `ADMConstraintLegendre` (Orthonormalrahmen, Shift null) ist hier
die Metrik beliebig und der Shiftanteil `S = £_N h` frei. Nicht formalisiert
ist die Lie-Ableitung selbst als Differentialoperator.
-/

namespace ADMKovariantLegendre

open Matrix

noncomputable section

variable (h hi : Matrix (Fin 3) (Fin 3) ℝ)

/-- Kontraktion `P^{ij}A_{ij}`. -/
def pair (P A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Matrix.trace (P * Aᵀ)

/-- Spur eines unteren Tensors `K = h^{ij}K_{ij}`. -/
def trLow (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Matrix.trace (hi * K)

/-- Spur eines oberen Tensors `π = h_{ij}π^{ij}`. -/
def trUp (P : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Matrix.trace (h * P)

/-- Der kanonische Impuls `π^{ij} = c(K^{ij} - h^{ij}K)`. -/
def piOf (c : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  c • (hi * K * hi - trLow hi K • hi)

/-- `K_{ij}K^{ij} - K^2`. -/
def kinForm (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := pair (hi * K * hi) K - (trLow hi K) ^ 2

/-- `π^{ij}π_{ij} - (1/2)π^2`. -/
def quadForm (P : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := pair P (h * P * h) - (trUp h P) ^ 2 / 2

/-- Die kinetische Lagrange-Dichte `L_kin = N c (K_{ij}K^{ij} - K^2)`. -/
def lKin (N c : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := N * c * kinForm hi K

section Algebra

variable {h hi}

theorem trace_three : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by norm_num

theorem pair_symm_right (P A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    pair P A = Matrix.trace (P * A) := by
  unfold pair
  rw [hA.eq]

/-- Herunterziehen des Impulses: `h π h = c(K - K h)`. -/
theorem lower_piOf (hh : h * hi = 1) (hih : hi * h = 1) (c : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    h * piOf hi c K * h = c • (K - trLow hi K • h) := by
  unfold piOf
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, Matrix.one_mul, Matrix.mul_assoc, hih,
    Matrix.mul_one, hh, Matrix.one_mul]

/-- **Impulsspur** `π = -2cK`. -/
theorem trUp_piOf (hh : h * hi = 1) (c : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    trUp h (piOf hi c K) = -2 * c * trLow hi K := by
  unfold trUp piOf trLow
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, hh, trace_three, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hh,
    Matrix.one_mul, Matrix.trace_mul_comm, smul_eq_mul, smul_eq_mul]
  ring

/-- **Spurumkehr:** `K^{ij} = c^{-1}(π^{ij} - (1/2)h^{ij}π)` und `K = -π/(2c)`. -/
theorem inverse_piOf (hh : h * hi = 1) (c : ℝ) (hc : c ≠ 0) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    hi * K * hi = c⁻¹ • (piOf hi c K - (trUp h (piOf hi c K) / 2) • hi) ∧
      trLow hi K = -(trUp h (piOf hi c K)) / (2 * c) := by
  rw [trUp_piOf hh c K]
  constructor
  · unfold piOf
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, smul_smul]
    rw [show c⁻¹ * (-2 * c * trLow hi K / 2) = -trLow hi K by field_simp]
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  · field_simp
    ring

/-- **Quadratform:** `π^{ij}π_{ij} - (1/2)π^2 = c^2(K_{ij}K^{ij} - K^2)`. -/
theorem quadForm_piOf (hh : h * hi = 1) (hih : hi * h = 1) (hs : h.IsSymm) (hK : K.IsSymm)
    (c : ℝ) : quadForm h (piOf hi c K) = c ^ 2 * kinForm hi K := by
  unfold quadForm kinForm
  rw [lower_piOf hh hih c K, trUp_piOf hh c K]
  have hsym : (c • (K - trLow hi K • h)).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, hK.eq, hs.eq]
  rw [pair_symm_right _ _ hsym, pair_symm_right _ _ hK]
  unfold piOf trLow
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, smul_eq_mul]
  have e1 : Matrix.trace (hi * K * hi * h) = Matrix.trace (hi * K) := by
    rw [Matrix.mul_assoc, hih, Matrix.mul_one]
  have e2 : Matrix.trace (hi * h) = 3 := by rw [hih, trace_three]
  rw [e1, e2]
  ring

/-- **`π^{ij}K_{ij} = L_kin/N`** (allgemeine Metrik). -/
theorem pair_piOf_K (hK : K.IsSymm) (N c : ℝ) (hN : N ≠ 0) :
    pair (piOf hi c K) K = lKin hi N c K / N := by
  unfold lKin kinForm
  rw [pair_symm_right _ _ hK, pair_symm_right _ _ hK]
  unfold piOf trLow
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **Euler-Identität mit Shift:** für `ḣ = S + 2NK` gilt `π^{ij}ḣ_{ij} = 2L_kin + π^{ij}S_{ij}`. -/
theorem euler_with_shift (hK : K.IsSymm) (N c : ℝ) (hN : N ≠ 0) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    pair (piOf hi c K) (S + (2 * N) • K) = 2 * lKin hi N c K + pair (piOf hi c K) S := by
  have h1 : pair (piOf hi c K) (S + (2 * N) • K)
      = pair (piOf hi c K) S + (2 * N) * pair (piOf hi c K) K := by
    unfold pair
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h1, pair_piOf_K hK N c hN]
  field_simp
  ring

/-- **Legendre-Transformation:** `π^{ij}ḣ_{ij} - L_kin = (N/c)(π^{ij}π_{ij} - (1/2)π^2) + π^{ij}S_{ij}`;
mit `c = √h/(2κ)` ist `N/c = 2κN/√h`. -/
theorem legendre_kinetic (hh : h * hi = 1) (hih : hi * h = 1) (hs : h.IsSymm) (hK : K.IsSymm)
    (N c : ℝ) (hN : N ≠ 0) (hc : c ≠ 0) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    pair (piOf hi c K) (S + (2 * N) • K) - lKin hi N c K
      = N / c * quadForm h (piOf hi c K) + pair (piOf hi c K) S := by
  rw [euler_with_shift hK N c hN S, quadForm_piOf hh hih hs hK c]
  unfold lKin
  field_simp
  ring

/-- **Impulsableitung des kinetischen Hamiltonians** in Richtung `S`:
`d/ds H_kin(π + sS) = (2N/c)(π_{ij} - (1/2)h_{ij}π) S^{ij}`. -/
theorem hKin_hasDerivAt (hs : h.IsSymm) (N c : ℝ) (P S : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P.IsSymm) (hS : S.IsSymm) :
    HasDerivAt (fun s : ℝ => N / c * quadForm h (P + s • S))
      (2 * N / c * pair S (h * P * h - (trUp h P / 2) • h)) 0 := by
  have hq : ∀ s : ℝ, quadForm h (P + s • S) = quadForm h P
      + s * (2 * pair S (h * P * h - (trUp h P / 2) • h)) + s ^ 2 * quadForm h S := by
    intro s
    have hl : (h * P * h).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, hP.eq, Matrix.mul_assoc]
    have hlS : (h * S * h).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, hS.eq, Matrix.mul_assoc]
    have hsum : (h * (P + s • S) * h).IsSymm := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact hl.add (hlS.smul s)
    have hdiff : (h * P * h - (trUp h P / 2) • h).IsSymm := hl.sub (hs.smul _)
    unfold quadForm
    rw [pair_symm_right _ _ hsum, pair_symm_right _ _ hl, pair_symm_right _ _ hlS,
      pair_symm_right _ _ hdiff]
    unfold trUp
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
    have c1 : Matrix.trace (S * (h * P * h)) = Matrix.trace (P * (h * S * h)) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (h * S * h * P) h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have c2 : Matrix.trace (S * h) = Matrix.trace (h * S) := Matrix.trace_mul_comm S h
    rw [c2]
    linear_combination (-s) * c1
  have hpoly : (fun s : ℝ => N / c * quadForm h (P + s • S)) = fun s => N / c * (quadForm h P
      + s * (2 * pair S (h * P * h - (trUp h P / 2) • h)) + s ^ 2 * quadForm h S) := by
    funext s
    rw [hq s]
  rw [hpoly]
  have d1 := ((hasDerivAt_id (0:ℝ)).mul_const (2 * pair S (h * P * h - (trUp h P / 2) • h)))
  have d2 := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (quadForm h S)
  have d := ((d1.const_add (quadForm h P)).add d2).const_mul (N / c)
  convert d using 1
  · funext s
    simp only [id]
  · simp
    ring

/-- Am Impuls von `K` liefert die Impulsableitung die shiftbereinigte Geschwindigkeit:
`(2N/c)(π_{ij} - (1/2)h_{ij}π) = 2NK_{ij}`. -/
theorem velocity_from_momentum (hh : h * hi = 1) (hih : hi * h = 1) (N c : ℝ) (hc : c ≠ 0)
    (K : Matrix (Fin 3) (Fin 3) ℝ) :
    (2 * N / c) • (h * piOf hi c K * h - (trUp h (piOf hi c K) / 2) • h) = (2 * N) • K := by
  rw [lower_piOf hh hih c K, trUp_piOf hh c K]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **Metrikvariation bei festem Impuls:** `d/ds tr(π(h+sδ)π(h+sδ))` an `s = 0` ist
`2 tr(πδπh) = 2(π^{ik}π^{j}_{k})δ_{ij}`. -/
theorem variation_fixed_momentum (P δ : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (P * (h + s • δ) * P * (h + s • δ)))
      (2 * Matrix.trace (P * h * P * δ)) 0 := by
  have hq : ∀ s : ℝ, Matrix.trace (P * (h + s • δ) * P * (h + s • δ))
      = Matrix.trace (P * h * P * h) + s * (2 * Matrix.trace (P * h * P * δ))
        + s ^ 2 * Matrix.trace (P * δ * P * δ) := by
    intro s
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have c1 : Matrix.trace (P * δ * P * h) = Matrix.trace (P * h * P * δ) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (h * P * δ) P, ← Matrix.mul_assoc]
    rw [c1]
    ring
  have hf : (fun s : ℝ => Matrix.trace (P * (h + s • δ) * P * (h + s • δ)))
      = fun s => Matrix.trace (P * h * P * h) + s * (2 * Matrix.trace (P * h * P * δ))
        + s ^ 2 * Matrix.trace (P * δ * P * δ) := by
    funext s
    exact hq s
  rw [hf]
  have d1 := (hasDerivAt_id (0:ℝ)).mul_const (2 * Matrix.trace (P * h * P * δ))
  have d2 := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (Matrix.trace (P * δ * P * δ))
  convert (d1.const_add (Matrix.trace (P * h * P * h))).add d2 using 1
  · funext s
    simp only [id]
  · simp

/-- Der Gradient der Variation ist `2π h π`, also `2π^{ik}π^{j}_{k}`. -/
theorem variation_gradient (P δ : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) (hs : h.IsSymm) :
    2 * Matrix.trace (P * h * P * δ) = pair ((2 : ℝ) • (P * h * P)) δ ∧
      ((2 : ℝ) • (P * h * P)).IsSymm := by
  have hsym : (P * h * P).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, hs.eq, Matrix.mul_assoc]
  constructor
  · unfold pair
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hsym.eq,
      Matrix.trace_mul_comm]
  · exact hsym.smul 2

/-- **Shiftterm:** für symmetrisches `π` ist `π^{ij}(M_{ij} + M_{ji}) = 2π^{ij}M_{ij}`, also
`π^{ij}£_N h_{ij} = 2π^{ij}∇_iN_j` bei `£_N h_{ij} = ∇_iN_j + ∇_jN_i`. -/
theorem shift_symmetrize (P M : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) :
    pair P (M + Mᵀ) = 2 * pair P M := by
  unfold pair
  rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.mul_add, Matrix.trace_add]
  have h1 : Matrix.trace (P * M) = Matrix.trace (P * Mᵀ) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hP.eq, Matrix.trace_mul_comm]
  rw [h1]
  ring

/-- **Homogener Impuls:** für `K = H h` ist `π^{ij} = -2cH h^{ij}`; mit `c = √h/(2κ)` also
`π^{ij} = -(H/κ)√h h^{ij}`. -/
theorem piOf_homogeneous (hih : hi * h = 1) (c H : ℝ) :
    piOf hi c (H • h) = (-2 * c * H) • hi := by
  unfold piOf trLow
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hih, Matrix.one_mul, Matrix.mul_smul,
    Matrix.trace_smul, trace_three, smul_eq_mul, smul_sub, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- **Homogene kinetische Form:** `K_{ij}K^{ij} - K^2 = -6H^2` für `K = H h`. -/
theorem kinForm_homogeneous (hih : hi * h = 1) (hs : h.IsSymm) (H : ℝ) :
    kinForm hi (H • h) = -6 * H ^ 2 := by
  have hK : (H • h).IsSymm := hs.smul H
  unfold kinForm trLow
  rw [pair_symm_right _ _ hK]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hih, Matrix.one_mul, hih, trace_three]
  ring

end Algebra

end
end ADMKovariantLegendre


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
