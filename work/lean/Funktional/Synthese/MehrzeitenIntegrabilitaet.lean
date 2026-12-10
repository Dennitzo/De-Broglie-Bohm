/-
Beweis: Mehrzeiten-Integrabilität zweier quadratischer Constraints: Klammer auf dem Graphen und Kommutator der Führungsfelder (Satz 8)
Kapitel: 22
Baut auf: Funktional/Synthese/QuadratischeConstraintsBlaetterung
Aussage: In endlicher Dimension n seien an einem Punkt q die inversen Metriken G_x, G_y und die Hesse-Matrix H = d d S symmetrisch, dG_x, dG_y die q-Ableitungen der inversen Metriken, S_A = d_A S, und dU_x, dU_y die Gradienten der Potentiale (Quantenpotential eingeschlossen) von W_x = (1/2) G_x^{AB} p_A p_B + U_x und W_y = (1/2) G_y^{AB} p_A p_B + U_y; es gelten die nach q differenzierten Hamilton-Jacobi-Identitäten d_C U_x = -(1/2) d_C G_x^{AB} S_A S_B - G_x^{AB} S_A H_{BC} und ebenso für y. Mit v_x^A = G_x^{AB} S_B, d_C v_x^A = d_C G_x^{AB} S_B + G_x^{AB} H_{BC}, d_{q^C} W_x = (1/2) d_C G_x^{AB} S_A S_B + d_C U_x und d_{p_A} d_{q^C} W_x = d_C G_x^{AB} S_B auf dem Graphen p = dS (und ebenso für y) gilt: die Poisson-Klammer {W_x, W_y} = Sum_C (d_{q^C} W_x v_y^C - v_x^C d_{q^C} W_y) verschwindet auf dem Graphen; der Kommutator [v_x, v_y]^A = Sum_C (v_x^C d_C v_y^A - v_y^C d_C v_x^A) ist gleich minus der p_A-Ableitung Sum_C (d_{p_A} d_{q^C} W_x v_y^C + d_{q^C} W_x G_y^{CA} - G_x^{CA} d_{q^C} W_y - v_x^C d_{p_A} d_{q^C} W_y) der Klammer auf dem Graphen; ist diese p_A-Ableitung eine Kombination Sum_z c_z w_z^A einer endlichen Familie, so ist der Kommutator -Sum_z c_z w_z^A; für n = 2 mit konstanten G_x = diag(1,0), G_y = diag(0,1) und H_{10} = H_{01} ist der Kommutator H_{01} (-S_1, S_0) und verschwindet für (S_0, S_1) ungleich (0, 0) genau dann, wenn H_{01} = 0; für konstante G_x = diag(-1,1), G_y = diag(-1,4/3) ist er (S_1 H_{01}/3, -S_0 H_{01}/3).
-/

import Mathlib

/-!
Punktweise Fassung der Mehrzeiten-Integrabilität (Kapitel 22, Satz 8). Alle Größen sind
Jets an einem Punkt q des Konfigurationsraums: `dGx C A B` ist d_C G_x^{AB}, `H B C` ist
d_B d_C S, `dUx C` ist d_C U_x. Die Hamilton-Jacobi-Identität W_x(q, dS(q)) = 0 geht nur
in ihrer nach q^C differenzierten Form als Hypothese ein. Die Ausdrücke `qW`, `pqW` und
`dpKlammer` sind die auf dem Graphen p = dS ausgewerteten Ableitungen der in p
quadratischen Funktion W_x; ihre Herleitung durch Differenzieren nach p ist nicht
formal geprüft, sie gehen als Definitionen ein. Die Symmetrie von d_C G^{AB} in A, B
wird nicht benötigt.
-/

noncomputable section

namespace MehrzeitenIntegrabilitaet

variable {n : ℕ}

/-- Führungsfeld auf dem Graphen: v^A = G^{AB} S_B (= d_{p_A} W). -/
def v (G : Fin n → Fin n → ℝ) (S : Fin n → ℝ) (A : Fin n) : ℝ := ∑ B, G A B * S B

/-- d_{p_A} d_{q^C} W auf dem Graphen: d_C G^{AB} S_B. -/
def pqW (dG : Fin n → Fin n → Fin n → ℝ) (S : Fin n → ℝ) (C A : Fin n) : ℝ :=
  ∑ B, dG C A B * S B

/-- Ableitung des Führungsfeldes längs q^C: d_C v^A = d_C G^{AB} S_B + G^{AB} H_{BC}. -/
def dv (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (S : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (C A : Fin n) : ℝ :=
  ∑ B, dG C A B * S B + ∑ B, G A B * H B C

/-- d_{q^C} W bei festem p, ausgewertet auf dem Graphen. -/
def qW (dG : Fin n → Fin n → Fin n → ℝ) (dU S : Fin n → ℝ) (C : Fin n) : ℝ :=
  (1 / 2) * ∑ A, ∑ B, dG C A B * S A * S B + dU C

/-- Kommutator der Führungsfelder: [v_x, v_y]^A = Sum_C (v_x^C d_C v_y^A - v_y^C d_C v_x^A). -/
def komm (Gx : Fin n → Fin n → ℝ) (dGx : Fin n → Fin n → Fin n → ℝ)
    (Gy : Fin n → Fin n → ℝ) (dGy : Fin n → Fin n → Fin n → ℝ) (S : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (A : Fin n) : ℝ :=
  ∑ C, (v Gx S C * dv Gy dGy S H C A - v Gy S C * dv Gx dGx S H C A)

/-- p_A-Ableitung der Poisson-Klammer {W_x, W_y}, ausgewertet auf dem Graphen. -/
def dpKlammer (Gx : Fin n → Fin n → ℝ) (dGx : Fin n → Fin n → Fin n → ℝ) (dUx : Fin n → ℝ)
    (Gy : Fin n → Fin n → ℝ) (dGy : Fin n → Fin n → Fin n → ℝ) (dUy : Fin n → ℝ)
    (S : Fin n → ℝ) (A : Fin n) : ℝ :=
  ∑ C, (pqW dGx S C A * v Gy S C + qW dGx dUx S C * Gy C A - Gx C A * qW dGy dUy S C
    - v Gx S C * pqW dGy S C A)

/-- Die Ableitung des Führungsfeldes zerfällt in d_{p_A} d_{q^C} W und G^{AB} H_{BC}. -/
theorem dv_eq (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (S : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (C A : Fin n) :
    dv G dG S H C A = pqW dG S C A + ∑ B, G A B * H B C := rfl

/-- Unter der differenzierten Hamilton-Jacobi-Identität und symmetrischem G ist
d_{q^C} W auf dem Graphen gleich -v^B H_{BC}. -/
theorem qW_graph (G : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ) (dU S : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (hU : ∀ C, dU C = -(1 / 2) * ∑ A, ∑ B, dG C A B * S A * S B
      - ∑ A, ∑ B, G A B * S A * H B C) (C : Fin n) :
    qW dG dU S C = -∑ B, v G S B * H B C := by
  unfold qW v
  rw [hU C]
  have h : ∑ A, ∑ B, G A B * S A * H B C = ∑ B, (∑ A, G B A * S A) * H B C := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [hG A B]
  rw [h]
  ring

/-- Vertauschung der Doppelsumme für symmetrische G und H. -/
theorem tausch (u : Fin n → ℝ) (G H : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (hH : ∀ A B, H A B = H B A) (A : Fin n) :
    ∑ C, u C * ∑ B, G A B * H B C = ∑ C, (∑ B, u B * H B C) * G C A := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
  rw [hG A X, hH X Y]
  ring

/-- **Die volle Klammer verschwindet auf dem Graphen.** -/
theorem klammer_graph_null (Gx Gy H : Fin n → Fin n → ℝ) (dGx dGy : Fin n → Fin n → Fin n → ℝ)
    (dUx dUy S : Fin n → ℝ) (hGx : ∀ A B, Gx A B = Gx B A) (hGy : ∀ A B, Gy A B = Gy B A)
    (hH : ∀ A B, H A B = H B A)
    (hx : ∀ C, dUx C = -(1 / 2) * ∑ A, ∑ B, dGx C A B * S A * S B
      - ∑ A, ∑ B, Gx A B * S A * H B C)
    (hy : ∀ C, dUy C = -(1 / 2) * ∑ A, ∑ B, dGy C A B * S A * S B
      - ∑ A, ∑ B, Gy A B * S A * H B C) :
    ∑ C, (qW dGx dUx S C * v Gy S C - v Gx S C * qW dGy dUy S C) = 0 := by
  have e1 : ∑ C, qW dGx dUx S C * v Gy S C = -∑ C, ∑ B, v Gx S B * H B C * v Gy S C := by
    simp only [qW_graph Gx dGx dUx S H hGx hx, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  have e2 : ∑ C, v Gx S C * qW dGy dUy S C = -∑ C, ∑ B, v Gx S C * (v Gy S B * H B C) := by
    simp only [qW_graph Gy dGy dUy S H hGy hy, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  have key : ∑ C, ∑ B, v Gx S B * H B C * v Gy S C
      = ∑ C, ∑ B, v Gx S C * (v Gy S B * H B C) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
    rw [hH X Y]
    ring
  rw [Finset.sum_sub_distrib, e1, e2, key]
  ring

/-- **Kommutator und Klammer.** Der Kommutator der Führungsfelder ist minus die
p_A-Ableitung der Klammer {W_x, W_y} auf dem Graphen. -/
theorem kommutator_klammer (Gx Gy H : Fin n → Fin n → ℝ) (dGx dGy : Fin n → Fin n → Fin n → ℝ)
    (dUx dUy S : Fin n → ℝ) (hGx : ∀ A B, Gx A B = Gx B A) (hGy : ∀ A B, Gy A B = Gy B A)
    (hH : ∀ A B, H A B = H B A)
    (hx : ∀ C, dUx C = -(1 / 2) * ∑ A, ∑ B, dGx C A B * S A * S B
      - ∑ A, ∑ B, Gx A B * S A * H B C)
    (hy : ∀ C, dUy C = -(1 / 2) * ∑ A, ∑ B, dGy C A B * S A * S B
      - ∑ A, ∑ B, Gy A B * S A * H B C) (A : Fin n) :
    komm Gx dGx Gy dGy S H A = -dpKlammer Gx dGx dUx Gy dGy dUy S A := by
  have h1 : ∑ C, qW dGx dUx S C * Gy C A = -∑ C, v Gx S C * ∑ B, Gy A B * H B C := by
    rw [tausch (v Gx S) Gy H hGy hH A, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [qW_graph Gx dGx dUx S H hGx hx]
    ring
  have h2 : ∑ C, Gx C A * qW dGy dUy S C = -∑ C, v Gy S C * ∑ B, Gx A B * H B C := by
    rw [tausch (v Gy S) Gx H hGx hH A, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [qW_graph Gy dGy dUy S H hGy hy]
    ring
  have h3 : ∑ C, pqW dGx S C A * v Gy S C = ∑ C, v Gy S C * pqW dGx S C A := by
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  unfold komm dpKlammer
  simp only [dv_eq, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

/-- **Spann.** Ist die p_A-Ableitung der Klammer eine Kombination Sum_z c_z w_z^A,
so ist der Kommutator -Sum_z c_z w_z^A. -/
theorem kommutator_spann {ι : Type*} [Fintype ι] (c : ι → ℝ) (w : ι → Fin n → ℝ)
    (Gx Gy H : Fin n → Fin n → ℝ) (dGx dGy : Fin n → Fin n → Fin n → ℝ)
    (dUx dUy S : Fin n → ℝ) (hGx : ∀ A B, Gx A B = Gx B A) (hGy : ∀ A B, Gy A B = Gy B A)
    (hH : ∀ A B, H A B = H B A)
    (hx : ∀ C, dUx C = -(1 / 2) * ∑ A, ∑ B, dGx C A B * S A * S B
      - ∑ A, ∑ B, Gx A B * S A * H B C)
    (hy : ∀ C, dUy C = -(1 / 2) * ∑ A, ∑ B, dGy C A B * S A * S B
      - ∑ A, ∑ B, Gy A B * S A * H B C) (A : Fin n)
    (hspan : dpKlammer Gx dGx dUx Gy dGy dUy S A = ∑ z, c z * w z A) :
    komm Gx dGx Gy dGy S H A = -∑ z, c z * w z A := by
  rw [kommutator_klammer Gx Gy H dGx dGy dUx dUy S hGx hGy hH hx hy A, hspan]

/-- G_x = diag(1, 0). -/
def G2x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]

/-- G_y = diag(0, 1). -/
def G2y : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 1]]

/-- **Zweipunktbeispiel.** Für konstante G_x = diag(1,0), G_y = diag(0,1) ist der
Kommutator H_{01} (-S_1, S_0). -/
theorem zweipunkt (S : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ) (hH : H 1 0 = H 0 1) :
    komm G2x (fun _ _ _ => 0) G2y (fun _ _ _ => 0) S H 0 = H 0 1 * (-S 1)
      ∧ komm G2x (fun _ _ _ => 0) G2y (fun _ _ _ => 0) S H 1 = H 0 1 * S 0 := by
  constructor <;> simp [komm, dv, v, G2x, G2y, Fin.sum_univ_two, hH] <;> ring

/-- Im Zweipunktbeispiel verschwindet der Kommutator für (S_0, S_1) ungleich (0, 0)
genau dann, wenn H_{01} = 0. -/
theorem zweipunkt_null (S : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ) (hH : H 1 0 = H 0 1)
    (hS : S 0 ≠ 0 ∨ S 1 ≠ 0) :
    (∀ A, komm G2x (fun _ _ _ => 0) G2y (fun _ _ _ => 0) S H A = 0) ↔ H 0 1 = 0 := by
  obtain ⟨h0, h1⟩ := zweipunkt S H hH
  rw [Fin.forall_fin_two, h0, h1]
  constructor
  · rintro ⟨a, b⟩
    rcases hS with hs | hs
    · exact (mul_eq_zero.mp b).resolve_right hs
    · exact (mul_eq_zero.mp a).resolve_right (neg_ne_zero.mpr hs)
  · intro h
    rw [h]
    simp

/-- G_x = diag(-1, 1). -/
def G7x : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![0, 1]]

/-- G_y = diag(-1, 4/3). -/
def G7y : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![0, 4 / 3]]

/-- **Beispiel zu Befund 7.** Für konstante G_x = diag(-1,1), G_y = diag(-1,4/3) ist der
Kommutator (S_1 H_{01}/3, -S_0 H_{01}/3). -/
theorem beispiel_befund7 (S : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ) (hH : H 1 0 = H 0 1) :
    komm G7x (fun _ _ _ => 0) G7y (fun _ _ _ => 0) S H 0 = S 1 * H 0 1 / 3
      ∧ komm G7x (fun _ _ _ => 0) G7y (fun _ _ _ => 0) S H 1 = -(S 0 * H 0 1 / 3) := by
  constructor <;> simp [komm, dv, v, G7x, G7y, Fin.sum_univ_two, hH] <;> ring

end MehrzeitenIntegrabilitaet

end
