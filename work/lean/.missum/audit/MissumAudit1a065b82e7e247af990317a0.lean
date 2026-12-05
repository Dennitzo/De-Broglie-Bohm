import Lean
import Mathlib
/-
Beweis: Kovariante Bewegungsgleichung zweiter Ordnung, Energie- und Constraintbilanz (Sätze 4 und 5)
Kapitel: 22
Baut auf: GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung; Funktional/Synthese/KovarianteAequivarianz
Aussage: In endlicher Dimension n seien an einem Bahnpunkt G^{AB} symmetrisch, Gamma^C_{AB} in A, B symmetrisch und metrikverträglich (d_C G^{AB} = -Gamma^A_{CD} G^{DB} - Gamma^B_{CD} G^{AD}), d_A d_B S symmetrisch, P_A = d_A S - a_A, u^A = G^{AB} P_B, F_{AB} = d_A a_B - d_B a_A und h = d_s S + (1/2) G^{AB} P_A P_B + W; entlang der Führung dq/ds = u gilt dann D u_A/ds = -d_A W - d_s a_A + F_{AB} u^B + d_A h und d^2 q^A/ds^2 + Gamma^A_{BC} u^B u^C = G^{AB} D u_B/ds; für E = (1/2) G^{AB} P_A P_B + W gilt dE/ds = d_s W - u^A d_s a_A + u^A d_A h, auf Lösungen mit statischen Daten ist E erhalten und E = h - d_s S; für L = (1/2) g_{AB} q'^A q'^B - W mit symmetrischem g gilt entlang jeder Lösung der Euler-Lagrange-Gleichungen d C_mech/ds = d_s W für C_mech = (1/2) g_{AB} q'^A q'^B + W, also Erhaltung genau im autonomen Fall, und aus konstantem C_mech folgt für E = -2 beta e^{-3 alpha} C_mech die Gleichung dE/ds = -3 alpha' E.
-/



/-!
Punktweise Fassung der Sätze 4 und 5 in Kapitel 22. Alle Ableitungen an einem Bahnpunkt
werden als Jets übergeben; die Ableitung entlang der Bahn ist die Kettenregel
`d/ds X(q(s), s) = d_s X + u^B d_B X`. `kinetic_hasDerivAt` zeigt die Produktregel der
kinetischen Energie als wirkliche Ableitung. Die Metrikverträglichkeit des Levi-Civita-
Zusammenhangs ist als Hypothese eingesetzt, nicht aus G hergeleitet.
-/

namespace KovarianteBewegung

open Finset

noncomputable section

variable {n : ℕ}

/-- Zyklische Vertauschung dreifacher Summen. -/
theorem cyc3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

/-- Umkehrung der Reihenfolge dreifacher Summen. -/
theorem rev3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- Kontraktion der Metrikverträglichkeit:
`Sum_{B,C} d_A G^{BC} P_B P_C = -2 Sum_{X,D} Gamma^X_{AD} P_X u^D`. -/
theorem compat_contract (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (Γ dG : Fin n → Fin n → Fin n → ℝ)
    (hcomp : ∀ C A B, dG C A B = -∑ D, (Γ A C D * G D B + Γ B C D * G A D))
    (P u : Fin n → ℝ) (hu : ∀ D, u D = ∑ B, G D B * P B) (A : Fin n) :
    ∑ B, ∑ C, dG A B C * P B * P C = -2 * ∑ X, ∑ D, Γ X A D * P X * u D := by
  have t1 : ∑ B, ∑ C, (∑ D, Γ B A D * G D C) * P B * P C = ∑ X, ∑ D, Γ X A D * P X * u D := by
    refine Finset.sum_congr rfl (fun B _ => ?_)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [hu D, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  have t2 : ∑ B, ∑ C, (∑ D, Γ C A D * G B D) * P B * P C = ∑ X, ∑ D, Γ X A D * P X * u D := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [hu D, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hG D B]
    ring
  have e : ∑ B, ∑ C, dG A B C * P B * P C
      = -(∑ B, ∑ C, (∑ D, Γ B A D * G D C) * P B * P C
        + ∑ B, ∑ C, (∑ D, Γ C A D * G B D) * P B * P C) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [hcomp A B C, Finset.sum_add_distrib]
    ring
  rw [e, t1, t2]
  ring

/-- Antisymmetrische Feldstärke liefert keine Arbeit: `F_{AB} u^A u^B = 0`. -/
theorem lorentz_no_work (F : Fin n → Fin n → ℝ) (hF : ∀ A B, F A B = -F B A) (u : Fin n → ℝ) :
    ∑ A, u A * ∑ B, F A B * u B = 0 := by
  have h : ∑ A, u A * ∑ B, F A B * u B = ∑ A, ∑ B, F A B * u A * u B := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    ring
  have h2 : ∑ A, ∑ B, F A B * u A * u B = -∑ A, ∑ B, F A B * u A * u B := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hF B A]
    ring
  rw [h]
  linarith

/-- Ableitung von `P_A(q(s), s)` entlang der Bahn: `d_s P_A + u^B d_B P_A` mit
`d_s P_A = d_A d_s S - d_s a_A`, `d_B P_A = d_B d_A S - d_B a_A`. -/
def dPds (u dsS ast : Fin n → ℝ) (ddS da : Fin n → Fin n → ℝ) (A : Fin n) : ℝ :=
  dsS A - ast A + ∑ B, u B * (ddS B A - da B A)

/-- Kovariante Ableitung `D u_A/ds = dP_A/ds - Gamma^C_{BA} u^B P_C`. -/
def covDu (Γ : Fin n → Fin n → Fin n → ℝ) (P u dsS ast : Fin n → ℝ)
    (ddS da : Fin n → Fin n → ℝ) (A : Fin n) : ℝ :=
  dPds u dsS ast ddS da A - ∑ B, ∑ C, Γ C B A * u B * P C

/-- `d_A h` für `h = d_s S + (1/2) G^{BC} P_B P_C + W` nach der Produktregel. -/
def dh (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (P dsS dW : Fin n → ℝ)
    (ddS da : Fin n → Fin n → ℝ) (A : Fin n) : ℝ :=
  dsS A + (1 / 2) * ∑ B, ∑ C, (dG A B C * P B * P C
    + G B C * (ddS A B - da A B) * P C + G B C * P B * (ddS A C - da A C)) + dW A

/-- **Satz 4:** `D u_A/ds = -d_A W - d_s a_A + F_{AB} u^B + d_A h`. -/
theorem satz4 (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (Γ dG : Fin n → Fin n → Fin n → ℝ) (hΓ : ∀ C A B, Γ C A B = Γ C B A)
    (hcomp : ∀ C A B, dG C A B = -∑ D, (Γ A C D * G D B + Γ B C D * G A D))
    (dS a dsS ast dW : Fin n → ℝ) (ddS da : Fin n → Fin n → ℝ)
    (hS : ∀ A B, ddS A B = ddS B A) (A : Fin n) :
    covDu Γ (fun B => dS B - a B) (fun B => ∑ C, G B C * (dS C - a C)) dsS ast ddS da A
      = -dW A - ast A + ∑ B, (da A B - da B A) * (∑ C, G B C * (dS C - a C))
        + dh G dG (fun B => dS B - a B) dsS dW ddS da A := by
  set P : Fin n → ℝ := fun B => dS B - a B with hP
  set u : Fin n → ℝ := fun B => ∑ C, G B C * P C with hu
  have hc := compat_contract G hG Γ dG hcomp P u (fun D => rfl) A
  have hsplit : ∑ B, ∑ C, (dG A B C * P B * P C + G B C * (ddS A B - da A B) * P C
      + G B C * P B * (ddS A C - da A C))
      = ∑ B, ∑ C, dG A B C * P B * P C + 2 * ∑ B, (ddS A B - da A B) * u B := by
    have s1 : ∑ B, ∑ C, G B C * P B * (ddS A C - da A C)
        = ∑ B, ∑ C, G B C * (ddS A B - da A B) * P C := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
      rw [hG C B]
      ring
    have s2 : ∑ B, ∑ C, G B C * (ddS A B - da A B) * P C = ∑ B, (ddS A B - da A B) * u B := by
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [hu, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      ring
    have esp : ∑ B, ∑ C, (dG A B C * P B * P C + G B C * (ddS A B - da A B) * P C
        + G B C * P B * (ddS A C - da A C))
        = ∑ B, ∑ C, dG A B C * P B * P C + ∑ B, ∑ C, G B C * (ddS A B - da A B) * P C
          + ∑ B, ∑ C, G B C * P B * (ddS A C - da A C) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [esp, s1, s2]
    ring
  have hΓu : ∑ B, ∑ C, Γ C B A * u B * P C = ∑ X, ∑ D, Γ X A D * P X * u D := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun D _ => ?_))
    rw [hΓ X D A]
    ring
  unfold covDu dPds dh
  rw [hsplit, hc, hΓu]
  have e3 : ∑ B, u B * (ddS B A - da B A) = ∑ B, (ddS A B - da A B) * u B
      + ∑ B, (da A B - da B A) * u B := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hS B A]
    ring
  rw [e3]
  have e4 : ∑ B, (da A B - da B A) * u B = ∑ B, (da A B - da B A) * (∑ C, G B C * (dS C - a C)) := rfl
  rw [e4]
  ring

/-- Ableitung von `u^A = G^{AB} P_B` entlang der Bahn bei statischer Metrik. -/
def duds (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (P u dP : Fin n → ℝ)
    (A : Fin n) : ℝ :=
  ∑ B, (∑ C, u C * dG C A B) * P B + ∑ B, G A B * dP B

/-- **Satz 4, zweite Form:** `d^2 q^A/ds^2 + Gamma^A_{BC} u^B u^C = G^{AB} D u_B/ds`, mit
`D u_B/ds = dP_B/ds - Gamma^C_{DB} u^D P_C`. -/
theorem satz4_geodesic (G : Fin n → Fin n → ℝ) (Γ dG : Fin n → Fin n → Fin n → ℝ)
    (hcomp : ∀ C A B, dG C A B = -∑ D, (Γ A C D * G D B + Γ B C D * G A D))
    (P dP : Fin n → ℝ) (A : Fin n) :
    duds G dG P (fun B => ∑ C, G B C * P C) dP A
        + ∑ B, ∑ C, Γ A B C * (∑ D, G B D * P D) * (∑ D, G C D * P D)
      = ∑ B, G A B * (dP B - ∑ D, ∑ C, Γ C D B * (∑ E, G D E * P E) * P C) := by
  set u : Fin n → ℝ := fun B => ∑ C, G B C * P C with hu
  unfold duds
  simp_rw [hcomp]
  have a1 : ∑ B, (∑ C, u C * ∑ D, Γ A C D * G D B) * P B = ∑ C, ∑ D, Γ A C D * u C * u D := by
    have l : ∑ B, (∑ C, u C * ∑ D, Γ A C D * G D B) * P B
        = ∑ B, ∑ C, ∑ D, Γ A C D * u C * (G D B * P B) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ =>
        Finset.sum_congr rfl (fun D _ => by ring)))
    rw [l, cyc3]
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun D _ => ?_))
    rw [← Finset.mul_sum]
  have a2 : ∑ B, (∑ C, u C * ∑ D, Γ B C D * G A D) * P B
      = ∑ B, G A B * ∑ D, ∑ C, Γ C D B * u D * P C := by
    have l : ∑ B, (∑ C, u C * ∑ D, Γ B C D * G A D) * P B
        = ∑ B, ∑ C, ∑ D, G A D * (Γ B C D * u C * P B) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ =>
        Finset.sum_congr rfl (fun D _ => by ring)))
    rw [l, rev3]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [Finset.mul_sum]
  have t1 : ∑ B, (∑ C, u C * -∑ D, (Γ A C D * G D B + Γ B C D * G A D)) * P B
      = -∑ C, ∑ D, Γ A C D * u C * u D - ∑ B, G A B * ∑ D, ∑ C, Γ C D B * u D * P C := by
    rw [← a1, ← a2, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    simp only [Finset.sum_add_distrib, mul_neg, mul_add, Finset.sum_neg_distrib]
    ring
  have t2 : ∑ B, ∑ C, Γ A B C * u B * u C = ∑ C, ∑ D, Γ A C D * u C * u D := rfl
  rw [t1, t2]
  have t3 : ∑ B, G A B * (dP B - ∑ D, ∑ C, Γ C D B * u D * P C)
      = ∑ B, G A B * dP B - ∑ B, G A B * ∑ D, ∑ C, Γ C D B * u D * P C := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    ring
  rw [t3]
  ring

/-- Ableitung von `E = (1/2) G^{AB} P_A P_B + W` entlang der Bahn (Produkt- und Kettenregel). -/
def dEds (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (P u dP dW : Fin n → ℝ)
    (Ws : ℝ) : ℝ :=
  (1 / 2) * ∑ B, ∑ C, ((∑ D, u D * dG D B C) * P B * P C + G B C * dP B * P C
    + G B C * P B * dP C) + Ws + ∑ A, u A * dW A

/-- **Satz 5:** `dE/ds = d_s W - u^A d_s a_A + u^A d_A h`. -/
theorem satz5 (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (Γ dG : Fin n → Fin n → Fin n → ℝ) (hΓ : ∀ C A B, Γ C A B = Γ C B A)
    (hcomp : ∀ C A B, dG C A B = -∑ D, (Γ A C D * G D B + Γ B C D * G A D))
    (dS a dsS ast dW : Fin n → ℝ) (ddS da : Fin n → Fin n → ℝ)
    (hS : ∀ A B, ddS A B = ddS B A) (Ws : ℝ) :
    dEds G dG (fun B => dS B - a B) (fun B => ∑ C, G B C * (dS C - a C))
        (dPds (fun B => ∑ C, G B C * (dS C - a C)) dsS ast ddS da) dW Ws
      = Ws - ∑ A, (∑ C, G A C * (dS C - a C)) * ast A
        + ∑ A, (∑ C, G A C * (dS C - a C)) * dh G dG (fun B => dS B - a B) dsS dW ddS da A := by
  set P : Fin n → ℝ := fun B => dS B - a B with hP
  set u : Fin n → ℝ := fun B => ∑ C, G B C * P C with hu
  set dP := dPds u dsS ast ddS da with hdP
  have h4 : ∀ A, dP A = -dW A - ast A + ∑ B, (da A B - da B A) * u B
      + dh G dG P dsS dW ddS da A + ∑ B, ∑ C, Γ C B A * u B * P C := by
    intro A
    have := satz4 G hG Γ dG hΓ hcomp dS a dsS ast dW ddS da hS A
    unfold covDu at this
    linarith
  -- kinetischer Teil
  have k1 : ∑ B, ∑ C, (G B C * dP B * P C + G B C * P B * dP C) = 2 * ∑ A, u A * dP A := by
    have s1 : ∑ B, ∑ C, G B C * P B * dP C = ∑ B, ∑ C, G B C * dP B * P C := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
      rw [hG C B]
      ring
    have s2 : ∑ B, ∑ C, G B C * dP B * P C = ∑ A, u A * dP A := by
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [hu]
      simp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      ring
    rw [show (∑ B, ∑ C, (G B C * dP B * P C + G B C * P B * dP C))
        = ∑ B, ∑ C, G B C * dP B * P C + ∑ B, ∑ C, G B C * P B * dP C by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun B _ => Finset.sum_add_distrib), s1, s2]
    ring
  have k2 : ∑ B, ∑ C, (∑ D, u D * dG D B C) * P B * P C
      = -2 * ∑ D, u D * ∑ B, ∑ C, Γ C B D * u B * P C := by
    have e : ∑ B, ∑ C, (∑ D, u D * dG D B C) * P B * P C
        = ∑ D, u D * ∑ B, ∑ C, dG D B C * P B * P C := by
      have l : ∑ B, ∑ C, (∑ D, u D * dG D B C) * P B * P C
          = ∑ B, ∑ C, ∑ D, u D * (dG D B C * P B * P C) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ =>
          Finset.sum_congr rfl (fun D _ => by ring)))
      rw [l, cyc3, cyc3]
      simp_rw [Finset.mul_sum]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [compat_contract G hG Γ dG hcomp P u (fun D => rfl) D]
    have : ∑ X, ∑ E, Γ X D E * P X * u E = ∑ B, ∑ C, Γ C B D * u B * P C := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
      rw [hΓ C D B]
      ring
    rw [this]
    ring
  have hF : ∑ A, u A * ∑ B, (da A B - da B A) * u B = 0 :=
    lorentz_no_work (fun A B => da A B - da B A) (fun A B => by ring) u
  unfold dEds
  have esplit : ∑ B, ∑ C, ((∑ D, u D * dG D B C) * P B * P C + G B C * dP B * P C
      + G B C * P B * dP C)
      = ∑ B, ∑ C, (∑ D, u D * dG D B C) * P B * P C
        + ∑ B, ∑ C, (G B C * dP B * P C + G B C * P B * dP C) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  rw [esplit, k1, k2]
  have e5 : ∑ A, u A * dP A = ∑ A, u A * (-dW A) - ∑ A, u A * ast A
      + ∑ A, u A * ∑ B, (da A B - da B A) * u B + ∑ A, u A * dh G dG P dsS dW ddS da A
      + ∑ A, u A * ∑ B, ∑ C, Γ C B A * u B * P C := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [h4 A]
    ring
  rw [e5, hF]
  have e6 : ∑ A, u A * (-dW A) = -∑ A, u A * dW A := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring
  rw [e6]
  have e7 : ∑ A, u A * ast A = ∑ A, (∑ C, G A C * (dS C - a C)) * ast A := rfl
  have e8 : ∑ A, u A * dh G dG P dsS dW ddS da A
      = ∑ A, (∑ C, G A C * (dS C - a C)) * dh G dG (fun B => dS B - a B) dsS dW ddS da A := rfl
  rw [e7, e8]
  ring

/-- Erhaltung von `E` bei statischem Potential, statischem Eichfeld und `d_A h = 0`. -/
theorem satz5_conserved (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (Γ dG : Fin n → Fin n → Fin n → ℝ) (hΓ : ∀ C A B, Γ C A B = Γ C B A)
    (hcomp : ∀ C A B, dG C A B = -∑ D, (Γ A C D * G D B + Γ B C D * G A D))
    (dS a dsS dW : Fin n → ℝ) (ddS da : Fin n → Fin n → ℝ)
    (hS : ∀ A B, ddS A B = ddS B A)
    (hh : ∀ A, dh G dG (fun B => dS B - a B) dsS dW ddS da A = 0) :
    dEds G dG (fun B => dS B - a B) (fun B => ∑ C, G B C * (dS C - a C))
        (dPds (fun B => ∑ C, G B C * (dS C - a C)) dsS (fun _ => 0) ddS da) dW 0 = 0 := by
  rw [satz5 G hG Γ dG hΓ hcomp dS a dsS (fun _ => 0) dW ddS da hS 0]
  simp [hh]

/-- Constraintform: `E = h - d_s S`; bei `d_s S = 0` und `h = 0` ist `E = 0`. -/
theorem energy_eq_residual (Ss kinE W : ℝ) :
    kinE + W = (Ss + kinE + W) - Ss := by ring

/-- Lagrange-Energie entlang der Bahn: `d/ds [(1/2) g q' q' + W]` nach Produkt- und Kettenregel. -/
def dCmech (g : Fin n → Fin n → ℝ) (dg : Fin n → Fin n → Fin n → ℝ) (v acc dW : Fin n → ℝ)
    (Ws : ℝ) : ℝ :=
  (1 / 2) * ∑ B, ∑ C, ((∑ D, v D * dg D B C) * v B * v C + g B C * acc B * v C
    + g B C * v B * acc C) + Ws + ∑ A, v A * dW A

/-- **Satz 5, mechanisches erstes Integral:** Erfüllt die Bahn die Euler-Lagrange-Gleichungen
`d/ds(g_{AB} q'^B) = (1/2) d_A g_{BC} q'^B q'^C - d_A W`, so gilt `d C_mech/ds = d_s W`;
`C_mech` ist genau dann erhalten, wenn `W` nicht explizit von `s` abhängt. -/
theorem cmech_balance (g : Fin n → Fin n → ℝ) (hg : ∀ A B, g A B = g B A)
    (dg : Fin n → Fin n → Fin n → ℝ) (v acc dW : Fin n → ℝ) (Ws : ℝ)
    (hEL : ∀ A, ∑ B, (∑ C, v C * dg C A B) * v B + ∑ B, g A B * acc B
      = (1 / 2) * ∑ B, ∑ C, dg A B C * v B * v C - dW A) :
    dCmech g dg v acc dW Ws = Ws := by
  have s1 : ∑ B, ∑ C, g B C * v B * acc C = ∑ B, ∑ C, g B C * acc B * v C := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
    rw [hg C B]
    ring
  have s2 : ∑ B, ∑ C, g B C * acc B * v C = ∑ A, v A * ∑ B, g A B * acc B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hg B C]
    ring
  have s3 : ∑ A, v A * ∑ B, g A B * acc B
      = ∑ A, v A * ((1 / 2) * ∑ B, ∑ C, dg A B C * v B * v C - dW A)
        - ∑ A, v A * ∑ B, (∑ C, v C * dg C A B) * v B := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← hEL A]
    ring
  set X := ∑ D, ∑ B, ∑ C, v D * dg D B C * v B * v C with hX
  have x1 : ∑ B, ∑ C, (∑ D, v D * dg D B C) * v B * v C = X := by
    have l : ∑ B, ∑ C, (∑ D, v D * dg D B C) * v B * v C
        = ∑ B, ∑ C, ∑ D, v D * dg D B C * v B * v C := by
      simp_rw [Finset.sum_mul]
    rw [l, cyc3, cyc3]
  have x2 : ∑ A, v A * ((1 / 2) * ∑ B, ∑ C, dg A B C * v B * v C - dW A)
      = (1 / 2) * X - ∑ A, v A * dW A := by
    have l : ∑ A, v A * ((1 / 2) * ∑ B, ∑ C, dg A B C * v B * v C - dW A)
        = (1 / 2) * ∑ A, ∑ B, ∑ C, v A * dg A B C * v B * v C - ∑ A, v A * dW A := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      ring
    rw [l]
  have x3 : ∑ A, v A * ∑ B, (∑ C, v C * dg C A B) * v B = X := by
    have l : ∑ A, v A * ∑ B, (∑ C, v C * dg C A B) * v B
        = ∑ A, ∑ B, ∑ C, v C * dg C A B * v A * v B := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ =>
        Finset.sum_congr rfl (fun C _ => by ring)))
    rw [l, cyc3, cyc3]
  unfold dCmech
  have esplit : ∑ B, ∑ C, ((∑ D, v D * dg D B C) * v B * v C + g B C * acc B * v C
      + g B C * v B * acc C)
      = ∑ B, ∑ C, (∑ D, v D * dg D B C) * v B * v C + ∑ B, ∑ C, g B C * acc B * v C
        + ∑ B, ∑ C, g B C * v B * acc C := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [esplit, s1, s2, s3, x1, x2, x3]
  ring

/-- Anschluss an §8.4: Ist `C_mech` konstant und `E = -2 beta e^{-3 alpha} C_mech`, so gilt
`dE/ds = -3 alpha' E`. -/
theorem weighted_balance (β : ℝ) (α Cm : ℝ → ℝ) (s H : ℝ) (hα : HasDerivAt α H s)
    (hC : HasDerivAt Cm 0 s) :
    HasDerivAt (fun y => -2 * β * Real.exp (-3 * α y) * Cm y)
      (-3 * H * (-2 * β * Real.exp (-3 * α s) * Cm s)) s := by
  have he : HasDerivAt (fun y => Real.exp (-3 * α y)) (Real.exp (-3 * α s) * (-3 * H)) s :=
    (hα.const_mul (-3)).exp
  have h := (he.const_mul (-2 * β)).mul hC
  convert h using 1
  ring

/-- Brücke: Produktregel der kinetischen Energie `(1/2) Sum G^{BC}(s) P_B(s) P_C(s)`. -/
theorem kinetic_hasDerivAt (G : Fin n → Fin n → ℝ → ℝ) (P : Fin n → ℝ → ℝ) (s : ℝ)
    (dG : Fin n → Fin n → ℝ) (dP : Fin n → ℝ)
    (hG : ∀ B C, HasDerivAt (G B C) (dG B C) s) (hP : ∀ B, HasDerivAt (P B) (dP B) s) :
    HasDerivAt (fun y => (1 / 2) * ∑ B, ∑ C, G B C y * P B y * P C y)
      ((1 / 2) * ∑ B, ∑ C, (dG B C * P B s * P C s + G B C s * dP B * P C s
        + G B C s * P B s * dP C)) s := by
  have h : HasDerivAt (fun y => ∑ B, ∑ C, G B C y * P B y * P C y)
      (∑ B, ∑ C, (dG B C * P B s * P C s + G B C s * dP B * P C s
        + G B C s * P B s * dP C)) s := by
    refine HasDerivAt.fun_sum (fun B _ => HasDerivAt.fun_sum (fun C _ => ?_))
    convert ((hG B C).mul (hP B)).mul (hP C) using 1
    simp only [Pi.mul_apply]
    ring
  exact h.const_mul (1 / 2)

end

end KovarianteBewegung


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
