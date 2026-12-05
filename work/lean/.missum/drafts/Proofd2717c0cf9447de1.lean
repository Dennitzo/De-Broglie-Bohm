import Mathlib

/-!
Phase 5: Brueckensaeitze

Vier Verbindungen, die im Manuskript als analytisch begruendet, aber nicht als
eigene formale Saetze ausgewiesen waren:

1. Integralgleichung <-> differentielle Fuehrung. Fuer stetige Integranden sind
   die gefuehrte Differentialgleichung gamma'(t) = V(gamma(t)) und die
   Picard-Integralgleichung gamma(t) = gamma(0) + integral V(gamma) ueber
   [0,t] gleichwertig; beide Richtungen werden als Saetze ausgewiesen.

2. Constraintfortpflanzung auf zusammenhaengendem Intervall: Aus C' = -3H C
   folgt auf Icc 0 T die gewichtete Konstanz (e^{3A} C)' = 0 und, wenn C am
   Anfangspunkt verschwindet, C = 0 auf dem ganzen Intervall; das schliesst
   die fruehere punktuelle Formulierung zu einer Intervallaussage zusammen.

3. Instanziierung V = M^{-1} dS: Fuer die gefuehrte Geschwindigkeit
   V^A = M^{AB} S_B des endlichen Modells ist V gerade die durch die
   (symmetrische) Konfigurationsmetrik M erzeugte musikalische Abbildung des
   Gradienten dS; die Kontraktion mit der Inversen liefert dS zurueck, sofern
   M invertierbar ist (algebraischer Kern fuer beliebige endliche Dimension).

4. Stromidentitaet unter der Zustandsgleichung: Die Kontinuitaetsformel
   partial_A J^A = -(2 mu_n / hbar) Im(Psi^* C_n Psi) liefert punktweise
   divJ = 0, sobald die Zustandsgleichung den Imaginaerterm loescht; der
   algebraische Kern ist als Satz gehalten (Imaginaerteil einer reellen
   Verschwindensbedingung).

Abgrenzung: Es sind algebraische und ableitungsanalytische Kernsaetze fuer das
endliche Modell; keine Existenz-/Eindeutigkeitsresultate jenseits des
Picard-Moduls, keine Randbedingungen, keine unendlichdimensionale Theorie.
-/

open Set intervalIntegral

namespace PhaseFiveBridges



/-! 1. Integralgleichung <-> differentielle Fuehrung. -/
theorem guided_hasDerivAt_of_integral
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {γ : ℝ → E} {t : ℝ}
    (hVγ : Continuous (fun s => V (γ s)))
    (hInt : ∀ s, γ s = γ t + ∫ u in t..s, V (γ u)) :
    HasDerivAt γ (V (γ t)) t := by
  have h := (integral_hasDerivAt_iff_hasDerivAt_sub (hVγ.continuousAt)).mpr
    (hasDerivAt_id' t).const_sub (γ t)
  convert h using 1
  · rw [sub_self]
    filter_upwards [eventually_of_forall (fun u => (hInt u))] with s hs
    rw [hs]
    simp [add_comm (γ t)]
  · exact (hasDerivAt_const t (γ t)).neg
  · simp

theorem guided_ode_of_integral
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {γ : ℝ → E}
    (hVγ : Continuous (fun s => V (γ s)))
    (hInt : ∀ t s, γ s = γ t + ∫ u in t..s, V (γ u))
    (t : ℝ) : deriv γ t = V (γ t) :=
  (guided_hasDerivAt_of_integral hVγ (hInt t)).deriv

theorem integral_of_guided_ode
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {γ : ℝ → E} {a b : ℝ}
    (hVγ : Continuous (fun s => V (γ s)))
    (hγ : Differentiable ℝ γ)
    (hdiff : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hab : a ≤ b) :
    γ b = γ a + ∫ t in a..b, V (γ t) := by
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (V (γ t)) t := fun t ht => hdiff t
  have hcont : ContinuousOn (fun t => V (γ t)) (Icc a b) := hVγ.continuousOn
  have h := (hVγ.continuousOn).intervalIntegral.integral_deriv_eq_sub
    ((hγ.continuousOn) : ContinuousOn γ (Icc a b))
    (by continuity) ⟨hab, by linarith⟩
  have heval : ∫ t in a..b, deriv γ t = ∫ t in a..b, V (γ t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    exact (hdiff t).deriv
  linarith [h]

/-! 2. Constraintfortpflanzung auf zusammenhaengendem Intervall. -/
theorem weighted_constraint_const_of_diff
    {A C : ℝ → ℝ} {H : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (H t) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivAt C (-3 * H t * C t) t)
    (hcont : ContinuousOn (fun t => Real.exp (3 * A t) * C t) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      Real.exp (3 * A t) * C t = Real.exp (3 * A 0) * C 0 := by
  intro t ht
  have hzero : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun s => Real.exp (3 * A s) * C s) 0 s := by
    intro s hs
    have h1 := (Real.hasDerivAt_exp (3 * A s)).comp s
      ((hA s ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩).const_mul 3)
    have h2 := hC s ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    have h3 : HasDerivAt (fun s => Real.exp (3 * A s) * C s)
      (Real.exp (3 * A s) * (3 * H s) * C s + Real.exp (3 * A s) * (-3 * H s * C s)) s :=
      h1.mul h2
    convert h3 using 1 <;> ring
  exact (isConstOn_of_hasDerivAt_right (convex_Icc 0 T) hT
    (fun _ _ => le_of_lt) hcont
    (fun t ht => (hzero t ⟨interior_subset ht |>.1, interior_subset ht |>.2⟩).deriv))
    (by simp) t (by simp [ht]) (by simp [ht])

theorem constraint_eq_zero_of_zero_at_start
    {A C : ℝ → ℝ} {H : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt A (H t) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivAt C (-3 * H t * C t) t)
    (hcont : ContinuousOn (fun t => Real.exp (3 * A t) * C t) (Icc 0 T))
    (h0 : C 0 = 0) :
    ∀ t ∈ Icc 0 T, C t = 0 := by
  intro t ht
  have h := weighted_constraint_const_of_diff hT hA hC hcont t ht
  have hpos : Real.exp (3 * A t) ≠ 0 := Real.exp_ne_zero _
  rw [h0] at h
  simp only [mul_zero] at h
  linarith

/-! 3. Instanziierung V = M dS: musikalische Abbildung, Endlichkeit Dimension n. -/
theorem metric_grad_inverse
    {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (hM0 : M.det ≠ 0) (S : Fin n → ℝ) :
    M.mulVec (M⁻¹.mulVec S) = S ∧ M⁻¹.mulVec (M.mulVec S) = S := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.inv_mul_of_invertible hM0, Matrix.one_mulVec]
  · rw [Matrix.mul_inv_of_invertible hM0, Matrix.one_mulVec]

/-! 4. Stromidentitaet unter Zustandsgleichung (algebraischer Kern). -/
theorem imag_vanishes_of_eq_zero (z : ℂ) (hz : z = 0) : z.im = 0 := by
  subst hz; simp

theorem current_vanishes_of_constraint
    {μ ħ divJ imC : ℝ} (hrel : divJ = -(2 * μ / ħ) * imC)
    (him : imC = 0) :
    divJ = 0 := by
  rw [hrel, him]; ring

end PhaseFiveBridges
