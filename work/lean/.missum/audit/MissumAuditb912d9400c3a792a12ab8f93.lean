import Lean
import Mathlib
/-
Beweis: Leiterrelationen der momentanen Oszillatorbasis und Uhrenkopplungen
Kapitel: 19
Baut auf: Funktional/Modenturm/Reduziert/LaplaceBeltramiOrdnung
Aussage: Ist rho > 0 differenzierbar mit rho' = (omega/2) rho, sigma = rho^2 (also sigma'/sigma = omega) und sind chi_k = pi^(-1/4) sigma^(-1/2) H_k(c/sigma) exp(-c^2/(2 sigma^2))/sqrt(2^k k!) für k = 0, 2, 4 die normierten Hermite-Funktionen, so gilt d_n chi_0 = (omega/sqrt 2) chi_2 und d_n chi_2 = omega (sqrt 3 chi_4 - chi_0/sqrt 2), also d_n^2 chi_0 = omega^2 (sqrt 6 chi_4/2 - chi_0/2); für sigma = sqrt(hbar beta/m) e^(-3n/2) ist omega = -3/2; für jedes in der zweiten Stelle lineare Skalarprodukt, in dem chi_0, chi_2, chi_4 orthonormal sind, folgen A_00 = <chi_0, d_n chi_0> = 0, A_02 = <chi_0, d_n chi_2> = -omega/sqrt 2 = 3 sqrt 2/4, B_00 = <chi_0, d_n^2 chi_0> = -omega^2/2 = -9/8 und <chi_4, d_n^2 chi_0> = sqrt 6 omega^2/2 = 9 sqrt 6/8, und ohne den Normierungsfaktor (2^k k!)^(-1/2) wäre <chi_0, d_n (sqrt 8 chi_2)> = -2 omega = 3.
-/



/-!
Abschnitt 19.13, Konventionsberichtigung zur momentanen Basis. Die Orthonormalitaet der
Hermite-Funktionen wird als Hypothese ueber ein lineares Skalarprodukt gefuehrt, nicht aus
Gauss-Integralen hergeleitet.
-/

noncomputable section

open Real

namespace UhrenBasis

variable (N c ω : ℝ) (ρ : ℝ → ℝ)

/-- Hermite-Funktionen mit sigma = rho^2: N/rho * h_k(c/rho^2) * exp(-c^2/(2 rho^4)). -/
def χ0 (n : ℝ) : ℝ := N / ρ n * exp (-c ^ 2 / (2 * ρ n ^ 4))
def χ2 (n : ℝ) : ℝ := N / ρ n * ((4 * c ^ 2 / ρ n ^ 4 - 2) / √8) * exp (-c ^ 2 / (2 * ρ n ^ 4))
def χ4 (n : ℝ) : ℝ :=
  N / ρ n * ((16 * c ^ 4 / ρ n ^ 8 - 48 * c ^ 2 / ρ n ^ 4 + 12) / √384)
    * exp (-c ^ 2 / (2 * ρ n ^ 4))

theorem wurzel_acht : √8 = 2 * √2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem wurzel_384 : √384 = 8 * (√2 * √3) := by
  rw [show (384 : ℝ) = 8 ^ 2 * (2 * 3) by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num)]

theorem exp_ableitung (n : ℝ) (hρ : HasDerivAt ρ (ω / 2 * ρ n) n) (hp : 0 < ρ n) :
    HasDerivAt (fun n => exp (-c ^ 2 / (2 * ρ n ^ 4)))
      (exp (-c ^ 2 / (2 * ρ n ^ 4)) * (ω * c ^ 2 / ρ n ^ 4)) n := by
  have h4 := (hρ.pow 4).const_mul 2
  have hne : 2 * ρ n ^ 4 ≠ 0 := by positivity
  have hg := (h4.inv hne).const_mul (-c ^ 2)
  have he := hg.exp
  convert he using 1
  · funext n
    simp only [Pi.pow_apply]
    rw [div_eq_mul_inv]
  · field_simp
    ring

theorem leiter_0 (n : ℝ) (hρ : HasDerivAt ρ (ω / 2 * ρ n) n) (hp : 0 < ρ n) :
    HasDerivAt (fun n => χ0 N c ρ n) (ω / √2 * χ2 N c ρ n) n := by
  have he := exp_ableitung c ω ρ n hρ hp
  have hi := (hρ.inv hp.ne').const_mul N
  have h := hi.mul he
  unfold χ0 χ2
  convert h using 1
  · funext n
    rw [div_eq_mul_inv]
  · rw [wurzel_acht]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (0 : ℝ) < √2 := by positivity
    field_simp
    linear_combination (N * ω * ρ n ^ 4 * exp (-c ^ 2 / (2 * ρ n ^ 4)) * (4 * c ^ 2 - 2 * ρ n ^ 4)
      * 0) * h2

theorem leiter_2 (n : ℝ) (hρ : HasDerivAt ρ (ω / 2 * ρ n) n) (hp : 0 < ρ n) :
    HasDerivAt (fun n => χ2 N c ρ n) (ω * (√3 * χ4 N c ρ n - χ0 N c ρ n / √2)) n := by
  have he := exp_ableitung c ω ρ n hρ hp
  have hi := (hρ.inv hp.ne').const_mul N
  have hq := (((hρ.pow 4).inv (by positivity)).const_mul (4 * c ^ 2)).sub_const 2 |>.div_const √8
  have h := (hi.mul hq).mul he
  unfold χ0 χ2 χ4
  convert h using 1
  · funext n
    simp only [Pi.pow_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv (4 * c ^ 2)]
  · rw [wurzel_acht, wurzel_384]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (0 : ℝ) < √2 := by positivity
    have hs3 : (0 : ℝ) < √3 := by positivity
    field_simp
    linear_combination (0 : ℝ) * h2

/-- Zweite Ableitung: d_n^2 chi_0 = omega^2 (sqrt 6 chi_4/2 - chi_0/2). -/
theorem leiter_00 (n : ℝ) (hρ : HasDerivAt ρ (ω / 2 * ρ n) n) (hp : 0 < ρ n) :
    HasDerivAt (fun n => ω / √2 * χ2 N c ρ n)
      (ω ^ 2 * (√6 / 2 * χ4 N c ρ n - χ0 N c ρ n / 2)) n := by
  have h := (leiter_2 N c ω ρ n hρ hp).const_mul (ω / √2)
  convert h using 1
  have h6 : √6 = √2 * √3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  rw [h6]
  field_simp
  linear_combination (0 : ℝ) * h2

/-- Fuer sigma = K^2 e^(-3n/2) (K = (hbar beta/m)^(1/4)) ist rho = K e^(-3n/4) mit
rho' = (omega/2) rho, omega = -3/2. -/
theorem omega_wert (K n : ℝ) :
    HasDerivAt (fun n => K * exp (-(3 / 4) * n)) (-(3 / 2) / 2 * (K * exp (-(3 / 4) * n))) n ∧
      HasDerivAt (fun n => (K * exp (-(3 / 4) * n)) ^ 2)
        (-(3 / 2) * (K * exp (-(3 / 4) * n)) ^ 2) n := by
  have h := (((hasDerivAt_id' n).const_mul (-(3 / 4))).exp).const_mul K
  refine ⟨?_, ?_⟩
  · convert h using 1
    ring
  · convert h.pow 2 using 1
    · funext n
      simp
    · push_cast
      ring

/-! Uhrenkopplungen aus Orthonormalitaet -/

theorem kopplungen (ip : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (e0 e2 e4 : ℝ → ℝ)
    (hlin : ∀ f g h : ℝ → ℝ, ∀ a b : ℝ, ip f (fun x => a * g x + b * h x) = a * ip f g + b * ip f h)
    (h00 : ip e0 e0 = 1) (h02 : ip e0 e2 = 0) (h04 : ip e0 e4 = 0) (h40 : ip e4 e0 = 0)
    (h44 : ip e4 e4 = 1) :
    ip e0 (fun x => ω / √2 * e2 x + 0 * e0 x) = 0 ∧
    ip e0 (fun x => ω * √3 * e4 x + (-(ω / √2)) * e0 x) = -(ω / √2) ∧
    ip e0 (fun x => ω ^ 2 * (√6 / 2) * e4 x + (-(ω ^ 2 / 2)) * e0 x) = -(ω ^ 2 / 2) ∧
    ip e4 (fun x => ω ^ 2 * (√6 / 2) * e4 x + (-(ω ^ 2 / 2)) * e0 x) = √6 / 2 * ω ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlin, h02, h00]
    ring
  · rw [hlin, h04, h00]
    ring
  · rw [hlin, h04, h00]
    ring
  · rw [hlin, h44, h40]
    ring

/-- Zahlenwerte bei omega = -3/2 und der unnormierte Vergleichswert. -/
theorem zahlenwerte :
    -((-(3 / 2) : ℝ) / √2) = 3 * √2 / 4 ∧ -((-(3 / 2) : ℝ) ^ 2 / 2) = -(9 / 8) ∧
      √6 / 2 * (-(3 / 2) : ℝ) ^ 2 = 9 * √6 / 8 ∧ √8 * (-((-(3 / 2) : ℝ) / √2)) = 3 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  refine ⟨?_, by norm_num, by ring, ?_⟩
  · field_simp
    linear_combination (3 / 2 : ℝ) * h2
  · rw [wurzel_acht]
    field_simp
    ring

end UhrenBasis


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
