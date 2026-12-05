import Lean
import Mathlib
/-
Beweis: Kanonische Transformation des korrigierten K=1-Paritätssektors
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KorrigierteKette
Aussage: Im Paritätssektor B = P_c = 0 mit den kanonischen Paaren (a_0,P_0), (A,P_1), (c,p_0), (q,p_q) sind die neuen Variablen n_a0 = a_0 + 3A^2/4, A, n_c = c + 3Aq/2, n_q = q, K_0 = P_0, Pi = P_1 - 3(P_0 A + p_0 q)/2, k_0 = p_0, k_p = p_q - 3A p_0/2 kanonisch (alle Poisson-Klammern in Standardform), sie entstehen aus der erzeugenden Funktion G = a_0 K_0 + A Pi + 3K_0 A^2/4 + c k_0 + 3k_0 q A/2 + q k_p über P_i = dG/dx^i und Q^i = dG/dP'_i mit G - sum P'_i Q^i = 0, die kanonische Einsform bleibt Koeffizient für Koeffizient erhalten, die Constraint ist exakt C_c = Pi/3, und in den neuen kanonischen Koordinaten gilt für jede Observable H die Kettenform {Pi/3, H} = -(1/3) dH/dA und {Pi/3, {Pi/3, H}} = (1/9) d^2H/dA^2.
-/



/-!
Abschnitt 19.12, algebraischer Kern der kanonischen Reduktion.

Observablenring: Polynome in abzaehlbar vielen Variablen ueber Q; im Paritaetssektor
werden die Indizes 0 = a_0, 1 = A, 2 = c, 3 = q, 4 = P_0, 5 = P_1, 6 = p_0, 7 = p_q
benutzt, die Poisson-Klammer ist die Summe ueber die vier kanonischen Paare (i, i+4).
Fuer die erzeugende Funktion und die neue kanonische Darstellung werden dieselben Indizes
als (a_0, A, c, q, K_0, Pi, k_0, k_p) gelesen.
-/

noncomputable section

open MvPolynomial

namespace KanonischeReduktion

abbrev R := MvPolynomial ℕ ℚ

/-- Formale partielle Ableitung. -/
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

@[simp] theorem d_pow2 (i : ℕ) (f : R) : d i (f ^ 2) = 2 * f * d i f := by
  rw [pow_two, d_mul]
  ring

/-- Poisson-Klammer ueber die vier kanonischen Paare (i, i+4). -/
def pb (f g : R) : R :=
  (d 0 f * d 4 g - d 4 f * d 0 g) + (d 1 f * d 5 g - d 5 f * d 1 g) +
    (d 2 f * d 6 g - d 6 f * d 2 g) + (d 3 f * d 7 g - d 7 f * d 3 g)

/-! Neue Variablen als Polynome in den alten -/

@[simp] def na0 : R := X 0 + C (3 / 4) * X 1 ^ 2
@[simp] def An : R := X 1
@[simp] def nc : R := X 2 + C (3 / 2) * X 1 * X 3
@[simp] def nq : R := X 3
@[simp] def K0 : R := X 4
@[simp] def Pin : R := X 5 - C (3 / 2) * (X 4 * X 1 + X 6 * X 3)
@[simp] def k0 : R := X 6
@[simp] def kp : R := X 7 - C (3 / 2) * X 1 * X 6

/-- Die acht neuen Variablen in der Reihenfolge (n_a0, A, n_c, n_q, K_0, Pi, k_0, k_p). -/
def neu : Fin 8 → R := ![na0, An, nc, nq, K0, Pin, k0, kp]

/-- Kanonische Normalform: Eins auf (i, i+4), minus Eins auf (i+4, i). -/
def J (i j : Fin 8) : R :=
  if (j : ℕ) = (i : ℕ) + 4 then 1 else if (i : ℕ) = (j : ℕ) + 4 then -1 else 0

/-- Die Poisson-Matrix der neuen Variablen ist die Standardform: alle 64 Eintraege. -/
theorem poisson_matrix_standard : ∀ i j : Fin 8, pb (neu i) (neu j) = J i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pb, neu, J] <;> ring

/-- Die verbleibende Constraint des Paritaetssektors ist exakt C_c = Pi/3. -/
theorem constraint_kanonisch :
    C (1 / 3) * X 5 - C (1 / 2) * (X 4 * X 1 + X 6 * X 3) = C (1 / 3) * Pin := by
  simp only [Pin]
  rw [show (C (1 / 3 : ℚ) : R) = C (1 / 3) * 1 by ring]
  simp only [← C_mul, mul_sub, ← mul_assoc]
  ring_nf
  simp only [← C_mul]
  norm_num
  ring

/-- Die Einsform bleibt erhalten: der Koeffizient von dx^i in sum P'_j dQ^j ist P_i. -/
theorem einsform_erhalten :
    (K0 * d 0 na0 + Pin * d 0 An + k0 * d 0 nc + kp * d 0 nq = X 4) ∧
    (K0 * d 1 na0 + Pin * d 1 An + k0 * d 1 nc + kp * d 1 nq = X 5) ∧
    (K0 * d 2 na0 + Pin * d 2 An + k0 * d 2 nc + kp * d 2 nq = X 6) ∧
    (K0 * d 3 na0 + Pin * d 3 An + k0 * d 3 nc + kp * d 3 nq = X 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring_nf <;> simp only [← C_mul] <;> norm_num <;> ring

/-! Erzeugende Funktion zweiten Typs; Indizes 0..3 = (a_0, A, c, q), 4..7 = (K_0, Pi, k_0, k_p). -/

@[simp] def G : R :=
  X 0 * X 4 + X 1 * X 5 + C (3 / 4) * X 4 * X 1 ^ 2 + X 2 * X 6 + C (3 / 2) * X 6 * X 3 * X 1
    + X 3 * X 7

/-- Alte Impulse aus P_i = dG/dx^i. -/
theorem impulse_aus_G :
    d 0 G = X 4 ∧ d 1 G = X 5 + C (3 / 2) * (X 4 * X 1 + X 6 * X 3) ∧ d 2 G = X 6 ∧
      d 3 G = X 7 + C (3 / 2) * X 1 * X 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring_nf <;> simp only [← C_mul] <;> norm_num <;> ring

/-- Neue Koordinaten aus Q^i = dG/dP'_i. -/
theorem koordinaten_aus_G :
    d 4 G = X 0 + C (3 / 4) * X 1 ^ 2 ∧ d 5 G = X 1 ∧ d 6 G = X 2 + C (3 / 2) * X 1 * X 3 ∧
      d 7 G = X 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- G - sum P'_i Q^i verschwindet identisch: die Transformation ist eine Punkttransformation. -/
theorem erzeugende_rest_null :
    G - (X 4 * d 4 G + X 5 * d 5 G + X 6 * d 6 G + X 7 * d 7 G) = 0 := by
  simp
  ring

/-! Kettenform in den neuen kanonischen Koordinaten (Indizes wie bei G) -/

/-- Fuer jede Observable H: {Pi/3, H} = -(1/3) dH/dA. -/
theorem klammer_Pi_ableitung (H : R) : pb (C (1 / 3) * X 5) H = -(C (1 / 3) * d 1 H) := by
  unfold pb
  simp
  ring

/-- Zweite Kettenstufe W = {Pi/3, D} = (1/9) d^2 H/dA^2 fuer D = {Pi/3, H}. -/
theorem zweite_kette (H : R) :
    pb (C (1 / 3) * X 5) (pb (C (1 / 3) * X 5) H) = C (1 / 9) * d 1 (d 1 H) := by
  rw [klammer_Pi_ableitung, klammer_Pi_ableitung]
  unfold d
  simp only [map_neg, map_mul, pderiv_C, zero_mul, zero_add, neg_neg, Derivation.leibniz,
    smul_eq_mul, mul_zero]
  rw [← mul_assoc, ← C_mul]
  norm_num

end KanonischeReduktion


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
