import Lean
import Mathlib
/-
Beweis: Gowdy-Modell: Flächenzeit-Eichung, Lapse aus Eicherhaltung, Modengleichung und Killing-Erhalt der Modenabschneidung
Kapitel: 19
Baut auf: Funktional/Gowdy/GowdyAlgebra
Aussage: Aus e^{b+c} = t für t > 0 folgt b' + c' = 1/t; mit den aus der gedruckten Dichte folgenden Hamilton-Gleichungen b' = N kappa e^{-a} P_b/4, c' = N kappa e^{-a} P_c/4 ist die Eicherhaltung genau dann erfüllt, wenn P_b + P_c ungleich 0 und N = 4 e^a/(kappa t (P_b+P_c)), so dass die Eichung P_b + P_c = 0 mit ihr unverträglich ist und N = e^a/P_a sie nur unter kappa t (P_b+P_c) = 4 P_a erhält; die Hamilton-Gleichungen der Mode H_k = (p^2 + t^2 k^2 q^2)/(2t) ergeben q'' + q'/t + k^2 q = 0, die für eine Lösung Z der Bessel-Gleichung nullter Ordnung durch q(t) = Z(k t) gelöst wird, während die gedruckte Gleichung q'' + q'/t + k^2 q/t^2 = 0 die Euler-Lösung cos(k ln t) hat und mit der richtigen Gleichung bei t ungleich 1 nur q = 0 gemeinsam erfüllt; die Translation theta -> theta + xi dreht jedes reelle Modenpaar um k xi, kommutiert mit der Abschneidung |k| <= K und erhält die abgeschnittene DeWitt-Form und die Gradientenenergie exakt; der Randterm -P_a' integriert periodisch zu 0, der Term P_a a' im Integral der Impulsconstraint aber nicht allgemein.
-/



/-!
Foliation, Eichung und Regularisierung im polarisierten Gowdy-Modell
(Kapitel 19, unnummerierter Abschnitt). Die Hamilton-Gleichungen
b' = N dH/dP_b der gedruckten Dichte aus `GowdyAlgebra` werden als Hypothesen
eingesetzt. Eine Besselfunktion gibt es in der Bibliothek nicht; ihre
Differentialgleichung z^2 Z'' + z Z' + z^2 Z = 0 geht als Hypothese ein.
-/

noncomputable section

open Real

namespace GowdyEichung

/-- Flächenzeit-Eichung: aus e^{b+c} = t auf t > 0 folgt b' + c' = 1/t. -/
theorem flaechenzeit (b c : ℝ → ℝ) (b1 c1 t : ℝ) (ht : 0 < t)
    (hbc : ∀ s, 0 < s → exp (b s + c s) = s)
    (hb : HasDerivAt b b1 t) (hc : HasDerivAt c c1 t) :
    b1 + c1 = 1 / t := by
  have hev : (fun s => b s + c s) =ᶠ[nhds t] log := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    show b s + c s = log s
    rw [← log_exp (b s + c s), hbc s hs]
  have h1 : HasDerivAt log (b1 + c1) t := (hb.fun_add hc).congr_of_eventuallyEq hev.symm
  have h2 : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.ne'
  rw [h1.unique h2, one_div]

/-- Lapse aus der Eicherhaltung: mit b' = N kappa e^{-a} P_b/4, c' = N kappa e^{-a} P_c/4
ist b' + c' = 1/t genau dann erfüllt, wenn P_b + P_c ungleich 0 und
N = 4 e^a/(kappa t (P_b + P_c)). -/
theorem lapse_aus_eicherhaltung (N κ a Pb Pc t : ℝ) (hκ : 0 < κ) (ht : 0 < t) :
    N * κ * exp (-a) * Pb / 4 + N * κ * exp (-a) * Pc / 4 = 1 / t
      ↔ (Pb + Pc ≠ 0 ∧ N = 4 * exp a / (κ * t * (Pb + Pc))) := by
  have hE : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  have hEa : 0 < exp a := exp_pos a
  constructor
  · intro h
    have h' : N * κ * exp (-a) * (Pb + Pc) * t = 4 := by
      have h2 : N * κ * exp (-a) * (Pb + Pc) * t
          = (N * κ * exp (-a) * Pb / 4 + N * κ * exp (-a) * Pc / 4) * (4 * t) := by ring
      rw [h2, h]
      field_simp
    have hS : Pb + Pc ≠ 0 := by
      intro h0; rw [h0] at h'; simp at h'
    refine ⟨hS, ?_⟩
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ.ne' ht.ne') hS)]
    linear_combination exp a * h' - N * κ * (Pb + Pc) * t * hE
  · rintro ⟨hS, hN⟩
    rw [hN]
    have hd : κ * t * (Pb + Pc) ≠ 0 := mul_ne_zero (mul_ne_zero hκ.ne' ht.ne') hS
    field_simp
    linear_combination hE

/-- Die gedruckte Eichung P_b + P_c = 0 ist mit der Eicherhaltung unverträglich:
dann ist b' + c' = 0, nicht 1/t. -/
theorem eichung_widerspruch (N κ a Pb Pc t : ℝ) (ht : 0 < t) (h0 : Pb + Pc = 0) :
    N * κ * exp (-a) * Pb / 4 + N * κ * exp (-a) * Pc / 4 = 0
      ∧ N * κ * exp (-a) * Pb / 4 + N * κ * exp (-a) * Pc / 4 ≠ 1 / t := by
  have h : N * κ * exp (-a) * Pb / 4 + N * κ * exp (-a) * Pc / 4
      = N * κ * exp (-a) * (Pb + Pc) / 4 := by ring
  rw [h, h0]
  refine ⟨by ring, ?_⟩
  have : 0 < 1 / t := by positivity
  intro h1; linarith

/-- Die gedruckte Lapse N = e^a/P_a gibt b' + c' = kappa (P_b + P_c)/(4 P_a) und
erhält die Eichung genau dann, wenn kappa t (P_b + P_c) = 4 P_a. -/
theorem gedruckte_lapse (κ a Pa Pb Pc t : ℝ) (hPa : Pa ≠ 0) (ht : 0 < t) :
    (exp a / Pa * κ * exp (-a) * Pb / 4 + exp a / Pa * κ * exp (-a) * Pc / 4
        = κ * (Pb + Pc) / (4 * Pa))
      ∧ (exp a / Pa * κ * exp (-a) * Pb / 4 + exp a / Pa * κ * exp (-a) * Pc / 4 = 1 / t
          ↔ κ * t * (Pb + Pc) = 4 * Pa) := by
  have hE : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  have h1 : exp a / Pa * κ * exp (-a) * Pb / 4 + exp a / Pa * κ * exp (-a) * Pc / 4
      = κ * (Pb + Pc) / (4 * Pa) := by
    field_simp
    linear_combination κ * (Pb + Pc) * hE
  refine ⟨h1, ?_⟩
  rw [h1, div_eq_div_iff (by positivity) ht.ne']
  constructor <;> intro h <;> linarith

/-- Reduzierte Hamiltonfunktion einer Fourier-Mode. -/
def hMode (t k q p : ℝ) : ℝ := (p ^ 2 + t ^ 2 * k ^ 2 * q ^ 2) / (2 * t)

/-- Hamilton-Gleichungen der Mode: dH/dp = p/t, dH/dq = t k^2 q. -/
theorem hamilton_mode (t k q p : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun x => hMode t k q x) (p / t) p
      ∧ HasDerivAt (fun x => hMode t k x p) (t * k ^ 2 * q) q := by
  constructor
  · have h := ((hasDerivAt_id p).fun_pow 2).add_const (t ^ 2 * k ^ 2 * q ^ 2)
    have h2 := h.div_const (2 * t)
    convert h2 using 1
    simp only [id, Nat.cast_ofNat]
    field_simp
    ring
  · have h := (((hasDerivAt_id q).fun_pow 2).const_mul (t ^ 2 * k ^ 2)).const_add (p ^ 2)
    have h2 := h.div_const (2 * t)
    convert h2 using 1
    simp only [id, Nat.cast_ofNat]
    field_simp
    ring

/-- Aus q' = p/t und p' = -t k^2 q (auf t > 0) folgt die Bessel-Form
q'' + q'/t + k^2 q = 0 der Modengleichung. -/
theorem modengleichung (q p : ℝ → ℝ) (k t : ℝ) (ht : 0 < t)
    (hq : ∀ s, 0 < s → HasDerivAt q (p s / s) s)
    (hp : HasDerivAt p (-(t * k ^ 2 * q t)) t) :
    HasDerivAt (deriv q) (-(k ^ 2 * q t) - deriv q t / t) t := by
  have hev : deriv q =ᶠ[nhds t] fun s => p s / s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hq s hs).deriv
  have hdiv := hp.fun_div (hasDerivAt_id t) ht.ne'
  have hd : deriv q t = p t / t := (hq t ht).deriv
  rw [hd]
  convert hdiv.congr_of_eventuallyEq hev using 1
  simp only [id]
  field_simp

/-- Eine Lösung Z der Bessel-Gleichung nullter Ordnung, z^2 Z'' + z Z' + z^2 Z = 0
(für Z = A J_0 + B Y_0 auf z > 0), liefert mit q(t) = Z(k t) eine Lösung von
q'' + q'/t + k^2 q = 0. -/
theorem bessel_loesung (Z Z1 Z2 : ℝ → ℝ) (k t : ℝ) (ht : 0 < t)
    (h1 : HasDerivAt Z (Z1 (k * t)) (k * t)) (h2 : HasDerivAt Z1 (Z2 (k * t)) (k * t))
    (hB : (k * t) ^ 2 * Z2 (k * t) + (k * t) * Z1 (k * t) + (k * t) ^ 2 * Z (k * t) = 0) :
    HasDerivAt (fun s => Z (k * s)) (k * Z1 (k * t)) t
      ∧ HasDerivAt (fun s => k * Z1 (k * s)) (k ^ 2 * Z2 (k * t)) t
      ∧ k ^ 2 * Z2 (k * t) + k * Z1 (k * t) / t + k ^ 2 * Z (k * t) = 0 := by
  have hl : HasDerivAt (fun s => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  refine ⟨?_, ?_, ?_⟩
  · have := h1.comp t hl
    convert this using 1; ring
  · have := (h2.comp t hl).const_mul k
    convert this using 1; ring
  · have ht2 : t ^ 2 ≠ 0 := by positivity
    have : (k ^ 2 * Z2 (k * t) + k * Z1 (k * t) / t + k ^ 2 * Z (k * t)) * t ^ 2 = 0 := by
      rw [← hB]; field_simp
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht2

/-- Die gedruckte Gleichung q'' + q'/t + k^2 q/t^2 = 0 ist eine Euler-Gleichung:
q(t) = cos(k ln t) löst sie (mit q' = -k sin(k ln t)/t). -/
theorem euler_loesung (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => cos (k * log s)) (-k * sin (k * log t) / t) t
      ∧ HasDerivAt (fun s => -k * sin (k * log s) / s)
          ((-k ^ 2 * cos (k * log t) + k * sin (k * log t)) / t ^ 2) t
      ∧ (-k ^ 2 * cos (k * log t) + k * sin (k * log t)) / t ^ 2
          + (-k * sin (k * log t) / t) / t + k ^ 2 * cos (k * log t) / t ^ 2 = 0 := by
  have hL : HasDerivAt (fun s => k * log s) (k * t⁻¹) t :=
    (hasDerivAt_log ht.ne').const_mul k
  refine ⟨?_, ?_, ?_⟩
  · convert hL.cos using 1; field_simp
  · have hs := (hL.sin.const_mul (-k)).fun_div (hasDerivAt_id t) ht.ne'
    convert hs using 1
    simp only [id]
    field_simp
    ring
  · field_simp; ring

/-- Erfüllt ein Jet (q, q', q'') bei t > 0, t ungleich 1, k ungleich 0 sowohl die
richtige Gleichung q'' + q'/t + k^2 q = 0 als auch die gedruckte
q'' + q'/t + k^2 q/t^2 = 0, so ist q = 0. Die Besselfunktionen lösen die gedruckte
Gleichung daher nicht. -/
theorem gleichungen_unvertraeglich (q0 q1 q2 k t : ℝ) (ht : 0 < t) (ht1 : t ≠ 1)
    (hk : k ≠ 0) (hr : q2 + q1 / t + k ^ 2 * q0 = 0)
    (hg : q2 + q1 / t + k ^ 2 * q0 / t ^ 2 = 0) : q0 = 0 := by
  have h : k ^ 2 * q0 * (t ^ 2 - 1) = 0 := by
    have : k ^ 2 * q0 - k ^ 2 * q0 / t ^ 2 = 0 := by linarith
    field_simp at this
    linarith
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    intro h0
    have : (t - 1) * (t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact ht1 (by linarith)
    · linarith
  rcases mul_eq_zero.mp h with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hk2
    · exact h4
  · exact absurd h3 ht2

/-- Drehung eines reellen Modenpaars (Kosinus- und Sinuskoeffizient) um k xi. -/
def drehX (k ξ x y : ℝ) : ℝ := x * cos (k * ξ) + y * sin (k * ξ)

/-- Zweite Komponente der Drehung. -/
def drehY (k ξ x y : ℝ) : ℝ := y * cos (k * ξ) - x * sin (k * ξ)

/-- Fourier-Koeffizientenidentität einer Mode: die Translation theta -> theta + xi
ist die Drehung des Koeffizientenpaars um k xi. -/
theorem mode_translation (k ξ θ x y : ℝ) :
    x * cos (k * (θ + ξ)) + y * sin (k * (θ + ξ))
      = drehX k ξ x y * cos (k * θ) + drehY k ξ x y * sin (k * θ) := by
  unfold drehX drehY
  rw [mul_add, cos_add, sin_add]; ring

/-- Abgeschnittenes Feld mit den Moden 0 bis K. -/
def feldK (K : ℕ) (x y : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (x k * cos (k * θ) + y k * sin (k * θ))

/-- Translation des abgeschnittenen Feldes: sie bleibt in der abgeschnittenen Klasse
und dreht nur die Koeffizienten. -/
theorem feldK_translation (K : ℕ) (x y : ℕ → ℝ) (θ ξ : ℝ) :
    feldK K x y (θ + ξ)
      = feldK K (fun (k : ℕ) => drehX k ξ (x k) (y k)) (fun (k : ℕ) => drehY k ξ (x k) (y k)) θ := by
  unfold feldK
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact mode_translation k ξ θ (x k) (y k)

/-- Modenabschneidung: setzt alle Koeffizienten mit k > K auf 0. -/
def schnitt (K : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun k => if k ≤ K then x k else 0

/-- Die Abschneidung kommutiert mit der Translation (beide Komponenten). -/
theorem schnitt_kommutiert (K : ℕ) (x y : ℕ → ℝ) (ξ : ℝ) :
    schnitt K (fun (k : ℕ) => drehX k ξ (x k) (y k))
        = (fun (k : ℕ) => drehX k ξ (schnitt K x k) (schnitt K y k))
      ∧ schnitt K (fun (k : ℕ) => drehY k ξ (x k) (y k))
        = (fun (k : ℕ) => drehY k ξ (schnitt K x k) (schnitt K y k)) := by
  constructor <;> funext k <;> simp only [schnitt, drehX, drehY] <;> split_ifs <;> ring

/-- Die Drehung erhält das Quadrat x^2 + y^2 jedes Modenpaars. -/
theorem dreh_norm (k ξ x y : ℝ) : drehX k ξ x y ^ 2 + drehY k ξ x y ^ 2 = x ^ 2 + y ^ 2 := by
  unfold drehX drehY
  have h := sin_sq_add_cos_sq (k * ξ)
  linear_combination (x ^ 2 + y ^ 2) * h

/-- Gewichtete Modensumme bis K. -/
def quadK (K : ℕ) (w : ℕ → ℝ) (x y : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), w k * (x k ^ 2 + y k ^ 2)

/-- Jede gewichtete Modensumme (insbesondere die kinetische mit w = 1 und die
Gradientenenergie mit w = k^2) ist translationsinvariant. -/
theorem quadK_invariant (K : ℕ) (w : ℕ → ℝ) (x y : ℕ → ℝ) (ξ : ℝ) :
    quadK K w (fun (k : ℕ) => drehX k ξ (x k) (y k)) (fun (k : ℕ) => drehY k ξ (x k) (y k))
      = quadK K w x y := by
  unfold quadK
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [dreh_norm]

/-- Abgeschnittene DeWitt-Form bei homogenem a = a_0: e^{a_0}(-v_{a_0}^2 + Summe der
b-, c-Moden + kappa Summe der Phi-Moden). -/
def dewittK (K : ℕ) (κ a0 va : ℝ) (bC bS cC cS ΦC ΦS : ℕ → ℝ) : ℝ :=
  exp a0 * (-va ^ 2 + quadK K (fun _ => 1) bC bS + quadK K (fun _ => 1) cC cS
    + κ * quadK K (fun _ => 1) ΦC ΦS)

/-- Killing-Erhalt der Modenabschneidung: für jedes K und jede Verschiebung xi ist
die gleichzeitige Drehung aller Modenpaare eine Isometrie der abgeschnittenen
DeWitt-Form (a_0 und seine Geschwindigkeit sind translationsinvariant). -/
theorem killing_abschneidung (K : ℕ) (κ a0 va ξ : ℝ) (bC bS cC cS ΦC ΦS : ℕ → ℝ) :
    dewittK K κ a0 va (fun (k : ℕ) => drehX k ξ (bC k) (bS k)) (fun (k : ℕ) => drehY k ξ (bC k) (bS k))
        (fun (k : ℕ) => drehX k ξ (cC k) (cS k)) (fun (k : ℕ) => drehY k ξ (cC k) (cS k))
        (fun (k : ℕ) => drehX k ξ (ΦC k) (ΦS k)) (fun (k : ℕ) => drehY k ξ (ΦC k) (ΦS k))
      = dewittK K κ a0 va bC bS cC cS ΦC ΦS := by
  unfold dewittK
  rw [quadK_invariant, quadK_invariant, quadK_invariant]

/-- Allgemeiner Mechanismus: kommutiert eine Projektion P mit einer Isometrie T einer
Form G, so ist T auch Isometrie der zurückgezogenen Form G(P u, P v). -/
theorem projektion_isometrie {V : Type*} (T P : V → V) (G : V → V → ℝ)
    (hTP : ∀ v, P (T v) = T (P v)) (hG : ∀ u v, G (T u) (T v) = G u v) (u v : V) :
    G (P (T u)) (P (T v)) = G (P u) (P v) := by
  rw [hTP, hTP, hG]

/-- Der Randterm -P_a' der Impulsconstraint integriert für periodisches P_a zu 0. -/
theorem randterm_periodisch (P P1 : ℝ → ℝ) (hP : ∀ x, HasDerivAt P (P1 x) x)
    (hc : Continuous P1) (hper : P (2 * π) = P 0) :
    ∫ θ in (0 : ℝ)..(2 * π), P1 θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x)
    (hc.intervalIntegrable _ _), hper, sub_self]

/-- Der Term P_a a' trägt zum Integral der Impulsconstraint bei: für a = sin theta,
P_a = cos theta ist das Integral von P_a a' über den Kreis gleich pi. Die gedruckte
Modensumme ohne a-Sektor ist daher nur für verschwindendes Integral von P_a a'
(etwa homogenes a) vollständig. -/
theorem pa_a_beitrag : ∫ θ in (0 : ℝ)..(2 * π), cos θ * deriv sin θ = π := by
  simp only [Real.deriv_sin]
  have : (fun θ => cos θ * cos θ) = fun θ => cos θ ^ 2 := by funext θ; ring
  rw [this, integral_cos_sq]
  simp

end GowdyEichung

end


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
