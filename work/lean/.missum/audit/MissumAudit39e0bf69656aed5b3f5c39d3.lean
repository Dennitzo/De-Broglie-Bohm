import Lean
import Mathlib
/-
Beweis: Cosinus-Projektion der Transversalität, Momente aller Ordnungen und Zweigverschiebung
Kapitel: 19
Baut auf: Funktional/Modenturm/PotentialKriterium; Funktional/Modenturm/Reduktion/HomogenerZweig
Aussage: Für jedes stetig differenzierbare Potential V gilt die Totalableitungsidentität <sin V(c + q sin)> = q <cos^2 V'(c + q sin)>, also T(V) = 3<sin V> - (3/2) q <V'> = (3/2) q <cos 2theta V'(c + q sin)>; für alle m ist <sin^(2m)> = binom(2m,m)/4^m, <sin^(2m+1)> = 0, <sin^(2m+2)> = (2m+1)/(2m+2) <sin^(2m)>, <cos 2theta sin^(2m)> = -m/(m+1) <sin^(2m)> und <cos 2theta sin^(2m+1)> = 0; die Transversalität der Monome hat die Werte T_7 = (315/128) q^3 (-16c^4 - 16c^2 q^2 - q^4) und T_8 = -63 c^5 q^3 - 105 c^3 q^5 - (315/16) c q^7, für V = sum v_k y^k bis Grad sechs ist sum v_k T_k = 3q^3(-60c^3 v_6 - 30c^2 v_5 - 30c q^2 v_6 - 12c v_4 - 5q^2 v_5 - 3v_3)/8, der quartische Term lambda y^4/24 liefert dH_pot/dA = -(3 lambda/16) e^(3n) c q^3/beta und D = (lambda/16) e^(3n) c q^3/beta; im quadratischen Modell H = H_0 + L A^2/2 + lambda (H_1 + F A) mit L ungleich 0 ist A* = -lambda F/L stationär mit H(A*) = H_0 + lambda H_1 - lambda^2 F^2/(2L); die Jacobi-Determinante des Paares (H_A, H) nach (A, K_0) ist auf H_A = 0 gleich H_AA H_K0; und am Datenpunkt beta = 3/2, n = 1/2, m = 7/10, k_0 = 5/4, k_p = -1/3, q = 2/5, c = 3/4 ist dA*/dlambda = -H_1A/H_0AA negativ.
-/



/-!
Abschnitt 19.14. Ergaenzt `PotentialKriterium` um die Umformung der Transversalitaet in die
Cosinus-Projektion fuer beliebige stetig differenzierbare Potentiale, um die Momentrelationen
fuer alle Ordnungen (statt m bis 4), um die Grade sieben und acht und um die Zweigrechnung
des quadratischen Vergleichsmodells.
-/

noncomputable section

open Real Finset

namespace PotentialProjektion

/-! Totalableitungsidentitaet und Cosinus-Projektion -/

def mittel (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..2 * π, f θ) / (2 * π)

theorem totalableitung (V V' : ℝ → ℝ) (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (c q : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, sin θ * V (c + q * sin θ)
      = q * ∫ θ in (0:ℝ)..2 * π, cos θ ^ 2 * V' (c + q * sin θ) := by
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun y => (hV y).continuousAt
  have hd : ∀ θ, HasDerivAt (fun θ => cos θ * V (c + q * sin θ))
      (-(sin θ * V (c + q * sin θ)) + q * (cos θ ^ 2 * V' (c + q * sin θ))) θ := by
    intro θ
    have hi : HasDerivAt (fun θ => c + q * sin θ) (q * cos θ) θ :=
      ((hasDerivAt_sin θ).const_mul q).const_add c
    have h := (hasDerivAt_cos θ).mul ((hV (c + q * sin θ)).comp θ hi)
    convert h using 1
    simp only [Function.comp_apply]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous (fun θ => -(sin θ * V (c + q * sin θ))
      + q * (cos θ ^ 2 * V' (c + q * sin θ)))).intervalIntegrable 0 (2 * π))
  simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero, mul_zero, add_zero, one_mul,
    sub_self] at hint
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hint
  linarith

/-- Transversalitaet der Potentialgruppe fuer ein allgemeines Potential. -/
def Tf (V V' : ℝ → ℝ) (c q : ℝ) : ℝ :=
  3 * mittel (fun θ => sin θ * V (c + q * sin θ)) - 3 / 2 * q * mittel (fun θ => V' (c + q * sin θ))

theorem transversalitaet_projektion (V V' : ℝ → ℝ) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hV' : Continuous V') (c q : ℝ) :
    Tf V V' c q = 3 / 2 * q * mittel (fun θ => cos (2 * θ) * V' (c + q * sin θ)) := by
  unfold Tf mittel
  rw [totalableitung V V' hV hV' c q]
  have e : (fun θ => cos (2 * θ) * V' (c + q * sin θ))
      = fun θ => 2 * (cos θ ^ 2 * V' (c + q * sin θ)) - V' (c + q * sin θ) := by
    funext θ
    rw [cos_two_mul]
    ring
  rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  ring

/-! Momente aller Ordnungen -/

theorem int_sin_pow_rek (k : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin x ^ (k + 2) = (k + 1) / (k + 2) * ∫ x in (0:ℝ)..2 * π, sin x ^ k := by
  rw [integral_sin_pow]
  simp

theorem int_sin_gerade (m : ℕ) :
    ∫ x in (0:ℝ)..2 * π, sin x ^ (2 * m) = 2 * π * (Nat.centralBinom m : ℝ) / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc := Nat.succ_mul_centralBinom_succ m
    have hc' : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)
        = 2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by exact_mod_cast hc
    have hcb : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) / (m + 1) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, int_sin_pow_rek, ih, hcb]
    push_cast
    field_simp
    ring

theorem int_sin_ungerade (m : ℕ) : ∫ x in (0:ℝ)..2 * π, sin x ^ (2 * m + 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, int_sin_pow_rek, ih]
    ring

theorem moment_gerade (m : ℕ) :
    mittel (fun θ => sin θ ^ (2 * m)) = (Nat.centralBinom m : ℝ) / 4 ^ m := by
  unfold mittel
  rw [int_sin_gerade]
  field_simp

theorem moment_ungerade (m : ℕ) : mittel (fun θ => sin θ ^ (2 * m + 1)) = 0 := by
  unfold mittel
  rw [int_sin_ungerade]
  simp

/-- Verschiebungsrelation fuer alle m. -/
theorem moment_verschiebung (m : ℕ) :
    mittel (fun θ => sin θ ^ (2 * m + 2))
      = (2 * m + 1) / (2 * m + 2) * mittel (fun θ => sin θ ^ (2 * m)) := by
  unfold mittel
  rw [int_sin_pow_rek]
  push_cast
  ring

/-- Cosinus-Projektion der geraden Momente fuer alle m: -m/(m+1). -/
theorem projektion_gerade (m : ℕ) :
    mittel (fun θ => cos (2 * θ) * sin θ ^ (2 * m))
      = -((m : ℝ) / (m + 1)) * mittel (fun θ => sin θ ^ (2 * m)) := by
  have e : (fun θ => cos (2 * θ) * sin θ ^ (2 * m))
      = fun θ => sin θ ^ (2 * m) - 2 * sin θ ^ (2 * m + 2) := by
    funext θ
    rw [cos_two_mul, cos_sq']
    ring
  have hv := moment_verschiebung m
  unfold mittel at hv ⊢
  rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  rw [sub_div, mul_div_assoc, hv]
  field_simp
  ring

theorem projektion_ungerade (m : ℕ) : mittel (fun θ => cos (2 * θ) * sin θ ^ (2 * m + 1)) = 0 := by
  have e : (fun θ => cos (2 * θ) * sin θ ^ (2 * m + 1))
      = fun θ => sin θ ^ (2 * m + 1) - 2 * sin θ ^ (2 * (m + 1) + 1) := by
    funext θ
    rw [cos_two_mul, cos_sq']
    ring
  unfold mittel
  rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    int_sin_ungerade, int_sin_ungerade]
  simp

/-- Leitkoeffizient der Projektion: <cos 2theta sin^2> = -1/4. -/
theorem projektion_quadrat : mittel (fun θ => cos (2 * θ) * sin θ ^ 2) = -(1 / 4) := by
  have h := projektion_gerade 1
  rw [moment_gerade] at h
  simp only [mul_one] at h
  have hc : Nat.centralBinom 1 = 2 := by decide
  rw [h, hc]
  norm_num

/-! Transversalitaet der Monome bis Grad acht (rationale Momentfolge wie in PotentialKriterium) -/

theorem c21 : Nat.choose 2 1 = 2 := by decide
theorem c31 : Nat.choose 3 1 = 3 := by decide
theorem c32 : Nat.choose 3 2 = 3 := by decide
theorem c41 : Nat.choose 4 1 = 4 := by decide
theorem c42 : Nat.choose 4 2 = 6 := by decide
theorem c43 : Nat.choose 4 3 = 4 := by decide
theorem c51 : Nat.choose 5 1 = 5 := by decide
theorem c52 : Nat.choose 5 2 = 10 := by decide
theorem c53 : Nat.choose 5 3 = 10 := by decide
theorem c54 : Nat.choose 5 4 = 5 := by decide
theorem c61 : Nat.choose 6 1 = 6 := by decide
theorem c62 : Nat.choose 6 2 = 15 := by decide
theorem c63 : Nat.choose 6 3 = 20 := by decide
theorem c64 : Nat.choose 6 4 = 15 := by decide
theorem c65 : Nat.choose 6 5 = 6 := by decide
theorem c71 : Nat.choose 7 1 = 7 := by decide
theorem c72 : Nat.choose 7 2 = 21 := by decide
theorem c73 : Nat.choose 7 3 = 35 := by decide
theorem c74 : Nat.choose 7 4 = 35 := by decide
theorem c75 : Nat.choose 7 5 = 21 := by decide
theorem c76 : Nat.choose 7 6 = 7 := by decide
theorem c81 : Nat.choose 8 1 = 8 := by decide
theorem c82 : Nat.choose 8 2 = 28 := by decide
theorem c83 : Nat.choose 8 3 = 56 := by decide
theorem c84 : Nat.choose 8 4 = 70 := by decide
theorem c85 : Nat.choose 8 5 = 56 := by decide
theorem c86 : Nat.choose 8 6 = 28 := by decide
theorem c87 : Nat.choose 8 7 = 8 := by decide

/-- Rationale Momentfolge <sin^n>. -/
def M (n : ℕ) : ℚ :=
  if n % 2 = 1 then 0 else (Nat.choose n (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem M_0 : M 0 = 1 := by rw [M]; norm_num
theorem M_1 : M 1 = 0 := by rw [M]; norm_num
theorem M_2 : M 2 = 1 / 2 := by rw [M]; norm_num [c21]
theorem M_3 : M 3 = 0 := by rw [M]; norm_num
theorem M_4 : M 4 = 3 / 8 := by rw [M]; norm_num [c42]
theorem M_5 : M 5 = 0 := by rw [M]; norm_num
theorem M_6 : M 6 = 5 / 16 := by rw [M]; norm_num [c63]
theorem M_7 : M 7 = 0 := by rw [M]; norm_num
theorem M_8 : M 8 = 35 / 128 := by rw [M]; norm_num [c84]
theorem M_9 : M 9 = 0 := by rw [M]; norm_num

/-- Die rationale Folge stimmt mit den Mitteln ueberein (gerade Ordnung). -/
theorem M_gleich_mittel (m : ℕ) : ((M (2 * m) : ℚ) : ℝ) = mittel (fun θ => sin θ ^ (2 * m)) := by
  rw [moment_gerade, M]
  have h2 : (2 * m) % 2 = 0 := by omega
  have h3 : 2 * m / 2 = m := by omega
  rw [if_neg (by omega), h3, Nat.centralBinom_eq_two_mul_choose]
  push_cast
  ring

def T (k : ℕ) (c q : ℚ) : ℚ :=
  (3 * Finset.sum (range (k + 1)) fun j =>
      (Nat.choose k j : ℚ) * c ^ (k - j) * q ^ j * M (j + 1))
    - ((3 / 2) * (k : ℚ) * q * Finset.sum (range k) fun i =>
        (Nat.choose (k - 1) i : ℚ) * c ^ (k - 1 - i) * q ^ i * M i)

theorem T_wert_3 (c q : ℚ) : T 3 c q = -(9 / 8) * q ^ 3 := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_1, M_2, M_0, M_3, M_4, c21, c31, c32]
  ring

theorem T_wert_4 (c q : ℚ) : T 4 c q = -(9 / 2) * c * q ^ 3 := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, c21, c31, c32, c41, c42, c43]
  ring

theorem T_wert_5 (c q : ℚ) : T 5 c q = 15 / 8 * q ^ 3 * (-6 * c ^ 2 - q ^ 2) := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, c21, c31, c32, c41, c42, c43, c51, c52, c53, c54]
  ring

theorem T_wert_6 (c q : ℚ) : T 6 c q = 45 / 4 * c * q ^ 3 * (-2 * c ^ 2 - q ^ 2) := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, c21, c31, c32, c41, c42, c43, c51, c52, c53,
    c54, c61, c62, c63, c64, c65]
  ring

theorem T_wert_7 (c q : ℚ) :
    T 7 c q = 315 / 128 * q ^ 3 * (-16 * c ^ 4 - 16 * c ^ 2 * q ^ 2 - q ^ 4) := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, M_8, c21, c31, c32, c41, c42, c43, c51, c52,
    c53, c54, c61, c62, c63, c64, c65, c71, c72, c73, c74, c75, c76]
  ring

theorem T_wert_8 (c q : ℚ) :
    T 8 c q = -63 * c ^ 5 * q ^ 3 - 105 * c ^ 3 * q ^ 5 - 315 / 16 * c * q ^ 7 := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, zero_add]
  norm_num [M_0, M_1, M_2, M_3, M_4, M_5, M_6, M_7, M_8, M_9, c21, c31, c32, c41, c42, c43, c51,
    c52, c53, c54, c61, c62, c63, c64, c65, c71, c72, c73, c74, c75, c76, c81, c82, c83, c84, c85,
    c86, c87]
  ring

theorem T_7_8_nicht_null : T 7 1 1 ≠ 0 ∧ T 8 1 1 ≠ 0 := by
  rw [T_wert_7, T_wert_8]
  norm_num

/-- Geschlossene Form fuer ein allgemeines Polynom bis Grad sechs. -/
theorem polynom_grad_sechs (v3 v4 v5 v6 c q : ℚ) :
    v3 * T 3 c q + v4 * T 4 c q + v5 * T 5 c q + v6 * T 6 c q
      = 3 * q ^ 3 * (-60 * c ^ 3 * v6 - 30 * c ^ 2 * v5 - 30 * c * q ^ 2 * v6 - 12 * c * v4
        - 5 * q ^ 2 * v5 - 3 * v3) / 8 := by
  rw [T_wert_3, T_wert_4, T_wert_5, T_wert_6]
  ring

/-- Konkrete Potentiale: lambda y^4/24, g y^3/6 und y^2/2 + y^5/120. -/
theorem konkrete_potentiale (lam g c q : ℚ) :
    lam / 24 * T 4 c q = -(3 * lam / 16) * c * q ^ 3 ∧ g / 6 * T 3 c q = -(3 * g / 16) * q ^ 3 ∧
      1 / 120 * T 5 c q = q ^ 3 / 64 * (-6 * c ^ 2 - q ^ 2) := by
  rw [T_wert_3, T_wert_4, T_wert_5]
  refine ⟨by ring, by ring, by ring⟩

/-- Quartischer Term: dH_pot/dA(0) = e^(3n)/beta (lambda/24) T_4 und D = -(1/3) davon. -/
theorem quartisch (lam β E3 c q : ℝ) :
    E3 / β * (lam / 24 * (-(9 / 2) * c * q ^ 3)) = -(3 * lam / 16) * (E3 / β) * c * q ^ 3 ∧
      -(1 / 3) * (-(3 * lam / 16) * (E3 / β) * c * q ^ 3) = lam / 16 * (E3 / β) * c * q ^ 3 := by
  constructor <;> ring

/-! Zweigverschiebung im quadratischen Vergleichsmodell -/

/-- H(A) = H_0 + L A^2/2 + lambda (H_1 + F A): stationaerer Punkt und eliminierter Wert. -/
theorem quadratische_elimination (H0 H1 L F lam : ℝ) (hL : L ≠ 0) :
    L * (-(lam * F / L)) + lam * F = 0 ∧
      H0 + L * (-(lam * F / L)) ^ 2 / 2 + lam * (H1 + F * (-(lam * F / L)))
        = H0 + lam * H1 - lam ^ 2 * F ^ 2 / (2 * L) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Die lineare Antwort A*(lambda) = -lambda F/L hat die Steigung -F/L. -/
theorem steigung (F L : ℝ) : HasDerivAt (fun lam : ℝ => -(lam * F / L)) (-(F / L)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const F).div_const L |>.neg
  convert h using 1
  simp

/-- Jacobi-Determinante des Paares (H_A, H) nach (A, K_0): auf H_A = 0 gleich H_AA H_K0. -/
theorem jacobi_auf_flaeche (HAA HAK HA HK : ℝ) (h : HA = 0) :
    Matrix.det !![HAA, HAK; HA, HK] = HAA * HK := by
  rw [Matrix.det_fin_two_of, h]
  ring

/-- Vorzeichen der Steigung am Datenpunkt: H_1A = -3 c q^3 e^(3n)/(16 beta) < 0 und
H_0AA = -3 dD/dA < 0 (Transversale positiv), also dA*/dlambda = -H_1A/H_0AA < 0. -/
theorem steigung_negativ :
    let β : ℝ := 3 / 2
    let n : ℝ := 1 / 2
    let m : ℝ := 7 / 10
    let k0 : ℝ := 5 / 4
    let kp : ℝ := -(1 / 3)
    let q : ℝ := 2 / 5
    let c : ℝ := 3 / 4
    let H1A := -(3 * c * q ^ 3 * exp (3 * n)) / (16 * β)
    let H0AA := -3 * ((135 * β ^ 2 * (9 * k0 ^ 2 * q ^ 2 - 4 * kp ^ 2)
      + (81 * m ^ 2 * q ^ 2 * exp (2 * n) + 15 * q ^ 2 + 8) * exp (4 * n)) * exp (-3 * n)
        / (144 * β))
    H1A < 0 ∧ H0AA < 0 ∧ -(H1A / H0AA) < 0 := by
  intro β n m k0 kp q c H1A H0AA
  have h1 : H1A < 0 := by
    simp only [H1A, β, q, c]
    have := exp_pos (3 * n)
    have : 0 < 3 * (3 / 4 : ℝ) * (2 / 5) ^ 3 * exp (3 * n) := by positivity
    rw [neg_div]
    exact neg_neg_of_pos (by positivity)
  have h2 : H0AA < 0 := by
    simp only [H0AA, β, k0, kp, q, m]
    have e2 := exp_pos (2 * n)
    have e4 := exp_pos (4 * n)
    have e3 := exp_pos (-3 * n)
    have : (0 : ℝ) < 9 * (5 / 4) ^ 2 * (2 / 5) ^ 2 - 4 * (-(1 / 3)) ^ 2 := by norm_num
    have : 0 < (135 * (3 / 2) ^ 2 * (9 * (5 / 4) ^ 2 * (2 / 5) ^ 2 - 4 * (-(1 / 3)) ^ 2)
      + (81 * (7 / 10) ^ 2 * (2 / 5) ^ 2 * exp (2 * n) + 15 * (2 / 5) ^ 2 + 8) * exp (4 * n))
        * exp (-3 * n) / (144 * (3 / 2) : ℝ) := by positivity
    linarith
  refine ⟨h1, h2, ?_⟩
  have : 0 < H1A / H0AA := div_pos_of_neg_of_neg h1 h2
  linarith

end PotentialProjektion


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
