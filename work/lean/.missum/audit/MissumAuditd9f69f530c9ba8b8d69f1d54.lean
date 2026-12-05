import Lean
import Mathlib
/-
Beweis: Laplace-Beltrami-Ordnung, Normalform und Cauchy-Daten des reduzierten homogenen Modells
Kapitel: 19
Baut auf: Funktional/Modenturm/Reduktion/HomogenerZweig; GeometrieFeld/Quantenstruktur/KonfigurationsPolarzerlegung
Aussage: Für G = diag(-beta e^(-3n), beta e^(-3n)(1 - 9q^2/2), 2 beta e^(-3n)) mit beta > 0 und d = 1 - 9q^2/2 > 0 ist det G = -2 beta^3 e^(-9n) d, die Maßdichte mu = e^(9n/2)/(sqrt 2 beta^(3/2) sqrt d) erfüllt mu^2 det G + 1 = 0, die Driftkoeffizienten b^i = mu^(-1) d_i(mu G^ii) sind b^n = -3 beta e^(-3n)/2, b^c = 0 und b^q = 9 beta e^(-3n) q/d = -18 beta q e^(-3n)/(9q^2 - 2), die naive Ordnung unterscheidet sich von der Laplace-Beltrami-Ordnung genau um (hbar^2/2) b^i d_i; der Koeffizient von d_n^2 ist hbar^2 beta e^(-3n)/2 > 0, der Rekursionsfaktor hbar^2 beta e^(-3n*)(k+2)(k+1)/2 verschwindet für kein k; H_q Psi = 0 ist äquivalent zur Normalform Psi_nn + (3/2) Psi_n = d Psi_cc + 2 Psi_qq + (9q/d) Psi_q - 2 e^(3n) V Psi/(hbar^2 beta); mit den Gaußdaten f = exp(-(c^2+q^2)/(2L^2)) und Psi_n = i omega_0 f ist an (c,q) = (0,0) der zweite Taylorkoeffizient -3/(2L^2) - 3 i omega_0/4, bei L = 11/10 und omega_0 = 3/2 also -150/121 - 9i/8; die ersten normierten Normalableitungen sind i omega_0, B_f - 3i omega_0/2 und E_f - 3B_f/2 + i omega_0 (B_f + 9/4) mit reellem B_f = (D f)/f und E_f = (d_n D f)/f, der Imaginärteil des x^3-Koeffizienten von log(Psi/f) ist -omega_0 B_f/3 + 3 omega_0/8 - omega_0^3/3, sein B_f-abhängiger Teil also -omega_0 B_f/3, und der x^2-Koeffizient hat Imaginärteil -3 omega_0/4; auf der Datenfläche ist die Führung v^n = -beta e^(-3n*) hbar omega_0, v^c = v^q = 0.
-/



/-!
Abschnitt 19.13. Formalisiert sind die Geometrie der kinetischen Matrix, die Driftterme der
Laplace-Beltrami-Ordnung, die Normalform der Constraintgleichung und die algebraischen
Aussagen ueber die Cauchy-Daten. Die Polarzerlegung und die Kontinuitaetsgleichung mit
Massdichte stehen allgemein in `KonfigurationsPolarzerlegung` (Kapitel 6). Nicht
formalisiert: der Satz von Cauchy-Kowalewskaja, die Konvergenz der Reihe und die
Reihenentwicklung des Logarithmus selbst (benutzt werden ihre Koeffizientenformeln).
-/

noncomputable section

open Real Complex

namespace LaplaceBeltramiReduziert

variable (β : ℝ)

def Gnn (n : ℝ) : ℝ := -β * Real.exp (-3 * n)
def Gcc (n q : ℝ) : ℝ := β * Real.exp (-3 * n) * (1 - 9 / 2 * q ^ 2)
def Gqq (n : ℝ) : ℝ := 2 * β * Real.exp (-3 * n)

theorem determinante (n q : ℝ) :
    Gnn β n * Gcc β n q * Gqq β n = -2 * β ^ 3 * Real.exp (-9 * n) * (1 - 9 / 2 * q ^ 2) := by
  unfold Gnn Gcc Gqq
  have e : Real.exp (-9 * n) = Real.exp (-3 * n) * Real.exp (-3 * n) * Real.exp (-3 * n) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  ring

/-- Massdichte mu = e^(9n/2)/(sqrt 2 beta sqrt beta sqrt d). -/
def mu (n q : ℝ) : ℝ :=
  Real.exp (9 / 2 * n) / (√2 * (β * √β) * √(1 - 9 / 2 * q ^ 2))

theorem mu_quadrat (hβ : 0 < β) (n q : ℝ) (hd : 0 < 1 - 9 / 2 * q ^ 2) :
    mu β n q ^ 2 = Real.exp (9 * n) / (2 * β ^ 3 * (1 - 9 / 2 * q ^ 2)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : (√β) ^ 2 = β := Real.sq_sqrt hβ.le
  have hdd : (√(1 - 9 / 2 * q ^ 2)) ^ 2 = 1 - 9 / 2 * q ^ 2 := Real.sq_sqrt hd.le
  have he : Real.exp (9 / 2 * n) ^ 2 = Real.exp (9 * n) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold mu
  rw [div_pow, mul_pow, mul_pow, mul_pow, h2, hb, hdd, he]
  ring

theorem mu_det (hβ : 0 < β) (n q : ℝ) (hd : 0 < 1 - 9 / 2 * q ^ 2) :
    mu β n q ^ 2 * (Gnn β n * Gcc β n q * Gqq β n) + 1 = 0 := by
  rw [determinante, mu_quadrat β hβ n q hd]
  have he : Real.exp (-9 * n) = (Real.exp (9 * n))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have hE : Real.exp (9 * n) ≠ 0 := (Real.exp_pos _).ne'
  rw [he]
  generalize Real.exp (9 * n) = E at hE ⊢
  generalize 1 - 9 / 2 * q ^ 2 = D at hd ⊢
  field_simp
  ring

/-- Driftkoeffizienten. -/
def bn (n : ℝ) : ℝ := -(3 / 2) * β * Real.exp (-3 * n)
def bq (n q : ℝ) : ℝ := 9 * β * Real.exp (-3 * n) * q / (1 - 9 / 2 * q ^ 2)

theorem drift_n (n q : ℝ) :
    HasDerivAt (fun n => mu β n q * Gnn β n) (mu β n q * bn β n) n := by
  unfold mu Gnn bn
  set K := √2 * (β * √β) * √(1 - 9 / 2 * q ^ 2)
  have h1 := ((hasDerivAt_id' n).const_mul (9 / 2)).exp
  have h2 := ((hasDerivAt_id' n).const_mul (-3)).exp
  have h := (h1.div_const K).mul (h2.const_mul (-β))
  convert h using 1
  ring

theorem drift_q (hβ : 0 < β) (n q : ℝ) (hd : 0 < 1 - 9 / 2 * q ^ 2) :
    HasDerivAt (fun q => mu β n q * Gqq β n) (mu β n q * bq β n q) q := by
  unfold mu Gqq bq
  have hD : HasDerivAt (fun q => 1 - 9 / 2 * q ^ 2) (-(9 * q)) q := by
    have := ((hasDerivAt_id q).pow 2).const_mul (9 / 2) |>.const_sub 1
    convert this using 1
    simp
    ring
  have hs := hD.sqrt hd.ne'
  have hsd : 0 < √(1 - 9 / 2 * q ^ 2) := Real.sqrt_pos.mpr hd
  have hdd : (√(1 - 9 / 2 * q ^ 2)) ^ 2 = 1 - 9 / 2 * q ^ 2 := Real.sq_sqrt hd.le
  have hK := ((hs.const_mul (√2 * (β * √β))).inv (by positivity)).const_mul
    (Real.exp (9 / 2 * n)) |>.mul_const (2 * β * Real.exp (-3 * n))
  convert hK using 1
  have hsb : 0 < √β := Real.sqrt_pos.mpr hβ
  generalize √(1 - 9 / 2 * q ^ 2) = t at hsd hdd ⊢
  rw [← hdd]
  field_simp
  ring

/-- Gleichwertige Form der Drift in q. -/
theorem bq_form (n q : ℝ) (hd : 1 - 9 / 2 * q ^ 2 ≠ 0) :
    bq β n q = -18 * β * q * Real.exp (-3 * n) / (9 * q ^ 2 - 2) := by
  unfold bq
  rw [show 9 * q ^ 2 - 2 = -2 * (1 - 9 / 2 * q ^ 2) by ring]
  generalize 1 - 9 / 2 * q ^ 2 = D at hd ⊢
  field_simp
  ring

/-- Operatoridentitaet in einer Richtung: (mu G psi')' = mu (b psi' + G psi''), also
H_naiv - H_q = (hbar^2/2) b psi' bei mu ungleich 0. -/
theorem operator_differenz (muG G psi1 : ℝ → ℝ) (μ b ψ2 hbar x : ℝ)
    (hmuG : HasDerivAt muG (μ * b) x) (hψ : HasDerivAt psi1 ψ2 x) (hG : muG x = μ * G x)
    (hμ : μ ≠ 0) :
    HasDerivAt (fun x => muG x * psi1 x) (μ * (b * psi1 x + G x * ψ2)) x ∧
      -(hbar ^ 2 / 2) * G x * ψ2 - (-(hbar ^ 2 / 2) / μ * (μ * (b * psi1 x + G x * ψ2)))
        = hbar ^ 2 / 2 * b * psi1 x := by
  refine ⟨?_, ?_⟩
  · convert hmuG.mul hψ using 1
    rw [hG]
    ring
  · field_simp
    ring

/-! Nichtcharakteristik und Rekursion -/

theorem nichtcharakteristisch (hβ : 0 < β) (hbar n : ℝ) (hh : hbar ≠ 0) :
    -(hbar ^ 2 / 2) * Gnn β n = hbar ^ 2 * β / 2 * Real.exp (-3 * n) ∧
      0 < hbar ^ 2 * β / 2 * Real.exp (-3 * n) := by
  unfold Gnn
  refine ⟨by ring, by positivity⟩

theorem rekursion_faktor (hβ : 0 < β) (hbar n : ℝ) (hh : hbar ≠ 0) (k : ℕ) :
    hbar ^ 2 * β / 2 * Real.exp (-3 * n) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by
  positivity

/-! Normalform der Constraintgleichung -/

/-- H_q Psi in einer Komponente, mit den Driftkoeffizienten. -/
def Hq (hbar n q V : ℝ) (Ψ Ψn Ψnn Ψcc Ψq Ψqq : ℂ) : ℂ :=
  -((hbar : ℂ) ^ 2 / 2) * ((Gnn β n : ℂ) * Ψnn + (Gcc β n q : ℂ) * Ψcc + (Gqq β n : ℂ) * Ψqq
    + (bn β n : ℂ) * Ψn + (bq β n q : ℂ) * Ψq) + (V : ℂ) * Ψ

theorem normalform (hβ : β ≠ 0) (hbar n q V : ℝ) (hh : hbar ≠ 0) (hd : 1 - 9 / 2 * q ^ 2 ≠ 0)
    (Ψ Ψn Ψnn Ψcc Ψq Ψqq : ℂ) :
    Hq β hbar n q V Ψ Ψn Ψnn Ψcc Ψq Ψqq
      = (hbar ^ 2 * β / 2 * Real.exp (-3 * n) : ℝ) * (Ψnn + 3 / 2 * Ψn
        - ((1 - 9 / 2 * q ^ 2 : ℝ) * Ψcc + 2 * Ψqq + (9 * q / (1 - 9 / 2 * q ^ 2) : ℝ) * Ψq
          - (2 * Real.exp (3 * n) * V / (hbar ^ 2 * β) : ℝ) * Ψ)) := by
  unfold Hq Gnn Gcc Gqq bn bq
  have he : Real.exp (3 * n) = (Real.exp (-3 * n))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have hE : Real.exp (-3 * n) ≠ 0 := (Real.exp_pos _).ne'
  rw [he]
  generalize Real.exp (-3 * n) = E at hE ⊢
  generalize 1 - 9 / 2 * q ^ 2 = D at hd ⊢
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hd
  have hb' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hh' : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh
  push_cast
  field_simp
  ring

theorem normalform_aequivalent (hβ : β ≠ 0) (hbar n q V : ℝ) (hh : hbar ≠ 0)
    (hd : 1 - 9 / 2 * q ^ 2 ≠ 0) (Ψ Ψn Ψnn Ψcc Ψq Ψqq : ℂ) :
    Hq β hbar n q V Ψ Ψn Ψnn Ψcc Ψq Ψqq = 0 ↔
      Ψnn + 3 / 2 * Ψn = (1 - 9 / 2 * q ^ 2 : ℝ) * Ψcc + 2 * Ψqq
        + (9 * q / (1 - 9 / 2 * q ^ 2) : ℝ) * Ψq - (2 * Real.exp (3 * n) * V / (hbar ^ 2 * β) : ℝ) * Ψ := by
  rw [normalform β hβ hbar n q V hh hd]
  have hne : ((hbar ^ 2 * β / 2 * Real.exp (-3 * n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : hbar ^ 2 * β / 2 * Real.exp (-3 * n) ≠ 0)
  rw [mul_eq_zero, or_iff_right hne, sub_eq_zero]

/-! Cauchy-Daten -/

/-- Gaussdaten in einer Richtung: f = exp(-c^2/(2L^2)), f' = -c f/L^2, f''(0) = -1/L^2. -/
theorem gauss_ableitungen (L c : ℝ) :
    HasDerivAt (fun c => Real.exp (-(c ^ 2) / (2 * L ^ 2)))
      (-(c / L ^ 2) * Real.exp (-(c ^ 2) / (2 * L ^ 2))) c ∧
    HasDerivAt (fun c => -(c / L ^ 2) * Real.exp (-(c ^ 2) / (2 * L ^ 2)))
      ((-(1 / L ^ 2) + c ^ 2 / L ^ 4) * Real.exp (-(c ^ 2) / (2 * L ^ 2))) c := by
  have hg : HasDerivAt (fun c => -(c ^ 2) / (2 * L ^ 2)) (-(c / L ^ 2)) c := by
    have := ((hasDerivAt_id c).pow 2).neg.div_const (2 * L ^ 2)
    convert this using 1
    by_cases hL : L = 0
    · simp [hL]
    · field_simp
      ring
  have hf := (Real.hasDerivAt_exp _).comp c hg
  refine ⟨?_, ?_⟩
  · convert hf using 1
    ring
  · have h := ((hasDerivAt_id c).div_const (L ^ 2)).neg.mul hf
    convert h using 1
    by_cases hL : L = 0
    · simp [hL]
    · simp only [Function.comp_apply, id]
      field_simp
      ring

/-- Zweiter Taylorkoeffizient an (c,q) = (0,0): aus der Normalform mit f = 1,
f_cc = f_qq = -1/L^2, f_q = 0, V = 0 und Psi_n = i omega_0. -/
theorem psi2_zentrum (L ω0 : ℝ) (Ψnn : ℂ)
    (hNF : Ψnn + 3 / 2 * (I * ω0) = (1 : ℂ) * (-(1 / (L : ℂ) ^ 2)) + 2 * (-(1 / (L : ℂ) ^ 2))) :
    Ψnn / 2 = -(3 / (2 * (L : ℂ) ^ 2)) - 3 * I * ω0 / 4 := by
  have : Ψnn = -(3 / (L : ℂ) ^ 2) - 3 / 2 * (I * ω0) := by
    linear_combination hNF
  rw [this]
  ring

theorem psi2_zahlenwert :
    -(3 / (2 * ((11 / 10 : ℝ) : ℂ) ^ 2)) - 3 * I * ((3 / 2 : ℝ) : ℂ) / 4
      = (-(150 / 121) : ℂ) - 9 / 8 * I := by
  push_cast
  ring

/-- Normierte Normalableitungen aus der Normalform: Psi_1 = i omega_0 f,
Psi_2 = D f - 3 Psi_1/2, Psi_3 = (d_n D) f + D Psi_1 - 3 Psi_2/2 mit D f = B f, D Psi_1 = i omega_0 B f. -/
theorem normalableitungen (ω0 B E : ℝ) (f : ℂ) (hf : f ≠ 0) (Ψ1 Ψ2 Ψ3 : ℂ)
    (h1 : Ψ1 = I * ω0 * f) (h2 : Ψ2 = B * f - 3 / 2 * Ψ1)
    (h3 : Ψ3 = E * f + I * ω0 * (B * f) - 3 / 2 * Ψ2) :
    Ψ1 / f = I * ω0 ∧ Ψ2 / f = B - 3 / 2 * I * ω0 ∧
      Ψ3 / f = E - 3 / 2 * B + I * ω0 * (B + 9 / 4) := by
  subst h1
  subst h2
  subst h3
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp [I_sq] <;> ring

/-- Phasenkoeffizienten von log(Psi/f) = c_1 x + c_2 x^2 + c_3 x^3 + ... mit
c_2 = a_2 - a_1^2/2, c_3 = a_3 - a_1 a_2 + a_1^3/3 und a_k = Psi_k/(k! f). -/
theorem phasenkoeffizienten (ω0 B E : ℝ) :
    let a1 : ℂ := I * ω0
    let a2 : ℂ := (B - 3 / 2 * I * ω0) / 2
    let a3 : ℂ := (E - 3 / 2 * B + I * ω0 * (B + 9 / 4)) / 6
    (a2 - a1 ^ 2 / 2).im = -(3 / 4) * ω0 ∧
      (a3 - a1 * a2 + a1 ^ 3 / 3).im = -(ω0 * B / 3) + 3 / 8 * ω0 - ω0 ^ 3 / 3 := by
  intro a1 a2 a3
  simp only [a1, a2, a3]
  constructor
  · simp [pow_two, Complex.mul_im, Complex.mul_re]
    ring
  · simp [pow_succ, Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.div_re]
    ring

/-- Fuehrung auf der Datenflaeche: S_i = hbar Im(Psi_i/Psi) mit reellem f ungleich 0,
Psi_n = i omega_0 f und reellen Psi_c, Psi_q. -/
theorem fuehrung_datenflaeche (hbar n ω0 f fc fq : ℝ) (hf : f ≠ 0) :
    hbar * ((I * ω0 * f) / (f : ℂ)).im = hbar * ω0 ∧ hbar * ((fc : ℂ) / f).im = 0 ∧
      hbar * ((fq : ℂ) / f).im = 0 ∧
      Gnn β n * (hbar * ω0) = -(β * Real.exp (-3 * n) * hbar * ω0) := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, div_self hf', mul_one]
    simp
  · rw [← Complex.ofReal_div]
    simp
  · rw [← Complex.ofReal_div]
    simp
  · unfold Gnn
    ring

end LaplaceBeltramiReduziert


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
