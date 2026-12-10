/-
Beweis: Signal im Hybrid aus Bohmscher Zweizeitkorrelation und Bornscher Gleichzeitstatistik: Taylor-Jets zweier verschränkter Oszillatoren nach einem lokalen Phasenstoß
Kapitel: 23
Baut auf: keine
Aussage: Für reelle a, b, c, κ, ω und Folgen X, Y, L : ℕ → Matrix (Fin 2) (Fin 2) ℝ, die als Jets (n-te Ableitungen bei t = 0) der Breite A = X + iY und der Flussmatrix die Hypothesen X 0 = !![a, c; c, b], Y 0 = !![κ, 0; 0, 0], L 0 = 1 und die Leibniz-Rekursion von X' = XY + YX, Y' = Omega - X^2 + Y^2 mit Omega = diag(ω^2, ω^2) und L' = -Y L bis X 3, Y 4, L 5 erfüllen (solche Folgen existieren), ist (L 5 * !![b, -c; -c, a]) 1 1 = -20 c^2 κ (a + b)(a b - c^2), während (L n * !![b, -c; -c, a]) 1 1 für n = 0, ..., 4 die κ-freien Werte a, 0, a b^2 - a ω^2 - b c^2, 0 und -3 a^2 b c^2 - 3 a b^4 - 6 a b^2 c^2 + 2 a b^2 ω^2 + 3 a c^4 + a ω^4 + 3 b^3 c^2 + 6 b c^4 - 2 b c^2 ω^2 hat; für a b - c^2 ≠ 0 und C0 = (1/(2(a b - c^2))) !![b, -c; -c, a] gilt C0 (2 X 0) = 1 und (L 5 * C0) 1 1 = -10 c^2 κ (a + b), für a + b ≠ 0 ist -10 c^2 κ1 (a + b) = -10 c^2 κ2 (a + b) genau dann, wenn c = 0 oder κ1 = κ2, so dass die fünften Jets (L 5 * C0) 1 1 zweier Lösungen mit Stoßwerten κ1, κ2 genau dann übereinstimmen, wenn c = 0 oder κ1 = κ2, und es gilt C0 1 1 = a/(2(a b - c^2)) sowie (!![κ, 0; 0, 0] * C0) 1 1 = 0; nicht formalisiert sind die Herleitung der Rekursion aus der Riccati-Gleichung i A' = A^2 - Omega und dem Bohmschen Fluss x' = -Y x, Existenz und Analytizität der Lösung, die Konvergenz der Taylorreihe sowie die Gaußintegrale, die C0 als Bornsche Kovarianz von x und (L(t) * C0) 1 1 als Zweizeitkorrelation E[x_B(0) x_B(t)] ausweisen.
-/

import Mathlib

/-!
Signal im Hybrid aus Bohmscher Bahn und Bornscher Statistik (Kapitel 23). Zwei Oszillatoren,
Alice mit Index 0 und Bob mit Index 1, im Gaußzustand psi = exp(-x^T A x/2) mit A = X + iY.
Die Riccati-Gleichung i A' = A^2 - Omega ergibt X' = XY + YX und Y' = Omega - X^2 + Y^2, der
Bohmsche Fluss x' = -Y x ergibt für die Flussmatrix L' = -Y L. `X n`, `Y n` und `L n` sind die
n-ten Ableitungen bei t = 0; sie gehen über die Struktur `Rekursion` als Hypothesen ein
(Anfangswerte und Leibniz-Regel bis zur benötigten Ordnung). Ganzzahlige Vielfache in der
Rekursion sind als `(2 : ℝ) • M` geschrieben; das ist dasselbe wie das Produkt mit der
Skalarmatrix 2. Der Stoß Y 0 = !![κ, 0; 0, 0] ist eine lokale Phase bei Alice, c ist die
Verschränkung. Bobs Zweizeitkorrelation E[x_B(0) x_B(t)] = (L(t) * C0) 1 1 mit der Bornschen
Kovarianz C0 = (2 X 0)^{-1} hat die Jets (L n * C0) 1 1. Nicht Gegenstand dieser Datei sind die
Herleitung der Rekursion aus den Differentialgleichungen, Existenz und Konvergenz der
Taylorreihe und die Gaußintegrale, die C0 und die Korrelation liefern.
-/

noncomputable section

namespace SignalHybrid

/-- Frequenzmatrix Omega = diag(ω^2, ω^2) beider Oszillatoren. -/
def Om (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ω ^ 2, 0; 0, ω ^ 2]

/-- Anfangswerte und Leibniz-Rekursion der Jets (n-te Ableitungen bei t = 0) von
X' = XY + YX, Y' = Omega - X^2 + Y^2 und L' = -Y L, bis X 3, Y 4 und L 5. -/
structure Rekursion (a b c κ ω : ℝ) (X Y L : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  x0 : X 0 = !![a, c; c, b]
  y0 : Y 0 = !![κ, 0; 0, 0]
  l0 : L 0 = 1
  x1 : X 1 = X 0 * Y 0 + Y 0 * X 0
  x2 : X 2 = (X 0 * Y 1 + Y 0 * X 1) + (X 1 * Y 0 + Y 1 * X 0)
  x3 : X 3 = (X 0 * Y 2 + Y 0 * X 2) + (2 : ℝ) • (X 1 * Y 1 + Y 1 * X 1)
    + (X 2 * Y 0 + Y 2 * X 0)
  y1 : Y 1 = Om ω - (X 0 * X 0 - Y 0 * Y 0)
  y2 : Y 2 = -((X 0 * X 1 - Y 0 * Y 1) + (X 1 * X 0 - Y 1 * Y 0))
  y3 : Y 3 = -((X 0 * X 2 - Y 0 * Y 2) + (2 : ℝ) • (X 1 * X 1 - Y 1 * Y 1)
    + (X 2 * X 0 - Y 2 * Y 0))
  y4 : Y 4 = -((X 0 * X 3 - Y 0 * Y 3) + (3 : ℝ) • (X 1 * X 2 - Y 1 * Y 2)
    + (3 : ℝ) • (X 2 * X 1 - Y 2 * Y 1) + (X 3 * X 0 - Y 3 * Y 0))
  l1 : L 1 = -(Y 0 * L 0)
  l2 : L 2 = -((Y 0 * L 1) + (Y 1 * L 0))
  l3 : L 3 = -((Y 0 * L 2) + (2 : ℝ) • (Y 1 * L 1) + (Y 2 * L 0))
  l4 : L 4 = -((Y 0 * L 3) + (3 : ℝ) • (Y 1 * L 2) + (3 : ℝ) • (Y 2 * L 1) + (Y 3 * L 0))
  l5 : L 5 = -((Y 0 * L 4) + (4 : ℝ) • (Y 1 * L 3) + (6 : ℝ) • (Y 2 * L 2)
    + (4 : ℝ) • (Y 3 * L 1) + (Y 4 * L 0))

/-- Die Hypothesen sind erfüllbar: Folgen, deren Glieder durch die Rekursion selbst definiert
sind, erfüllen sie. -/
theorem rekursion_erfuellbar (a b c κ ω : ℝ) :
    ∃ X Y L : ℕ → Matrix (Fin 2) (Fin 2) ℝ, Rekursion a b c κ ω X Y L := by
  let X0 : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]
  let Y0 : Matrix (Fin 2) (Fin 2) ℝ := !![κ, 0; 0, 0]
  let L0 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X1 := X0 * Y0 + Y0 * X0
  let Y1 := Om ω - (X0 * X0 - Y0 * Y0)
  let L1 := -(Y0 * L0)
  let X2 := (X0 * Y1 + Y0 * X1) + (X1 * Y0 + Y1 * X0)
  let Y2 := -((X0 * X1 - Y0 * Y1) + (X1 * X0 - Y1 * Y0))
  let L2 := -((Y0 * L1) + (Y1 * L0))
  let X3 := (X0 * Y2 + Y0 * X2) + (2 : ℝ) • (X1 * Y1 + Y1 * X1) + (X2 * Y0 + Y2 * X0)
  let Y3 := -((X0 * X2 - Y0 * Y2) + (2 : ℝ) • (X1 * X1 - Y1 * Y1) + (X2 * X0 - Y2 * Y0))
  let L3 := -((Y0 * L2) + (2 : ℝ) • (Y1 * L1) + (Y2 * L0))
  let Y4 := -((X0 * X3 - Y0 * Y3) + (3 : ℝ) • (X1 * X2 - Y1 * Y2)
    + (3 : ℝ) • (X2 * X1 - Y2 * Y1) + (X3 * X0 - Y3 * Y0))
  let L4 := -((Y0 * L3) + (3 : ℝ) • (Y1 * L2) + (3 : ℝ) • (Y2 * L1) + (Y3 * L0))
  let L5 := -((Y0 * L4) + (4 : ℝ) • (Y1 * L3) + (6 : ℝ) • (Y2 * L2)
    + (4 : ℝ) • (Y3 * L1) + (Y4 * L0))
  exact ⟨fun n => match n with | 0 => X0 | 1 => X1 | 2 => X2 | _ => X3,
    fun n => match n with | 0 => Y0 | 1 => Y1 | 2 => Y2 | 3 => Y3 | _ => Y4,
    fun n => match n with | 0 => L0 | 1 => L1 | 2 => L2 | 3 => L3 | 4 => L4 | _ => L5,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

variable {a b c κ ω : ℝ} {X Y L : ℕ → Matrix (Fin 2) (Fin 2) ℝ}

/-- Erster Jet von X. -/
theorem x1_explizit (h : Rekursion a b c κ ω X Y L) :
    X 1 = !![2 * a * κ, c * κ; c * κ, 0] := by
  rw [h.x1, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Erster Jet von Y. -/
theorem y1_explizit (h : Rekursion a b c κ ω X Y L) :
    Y 1 = !![-a ^ 2 - c ^ 2 + κ ^ 2 + ω ^ 2, -a * c - b * c;
      -a * c - b * c, -b ^ 2 - c ^ 2 + ω ^ 2] := by
  rw [h.y1, h.x0, h.y0, Om]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Zweiter Jet von X. -/
theorem x2_explizit (h : Rekursion a b c κ ω X Y L) :
    X 2 = !![-2*a^3 - 4*a*c^2 + 6*a*κ^2 + 2*a*ω^2 - 2*b*c^2,
      -2*a^2*c - 2*a*b*c - 2*b^2*c - 2*c^3 + 2*c*κ^2 + 2*c*ω^2;
      -2*a^2*c - 2*a*b*c - 2*b^2*c - 2*c^3 + 2*c*κ^2 + 2*c*ω^2,
      -2*a*c^2 - 2*b^3 - 4*b*c^2 + 2*b*ω^2] := by
  rw [h.x2, x1_explizit h, y1_explizit h, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Zweiter Jet von Y. -/
theorem y2_explizit (h : Rekursion a b c κ ω X Y L) :
    Y 2 = !![-6*a^2*κ - 4*c^2*κ + 2*κ^3 + 2*κ*ω^2, -4*a*c*κ - 2*b*c*κ;
      -4*a*c*κ - 2*b*c*κ, -2*c^2*κ] := by
  rw [h.y2, x1_explizit h, y1_explizit h, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Dritter Jet von X. -/
theorem x3_explizit (h : Rekursion a b c κ ω X Y L) :
    X 3 = !![-24*a^3*κ - 36*a*c^2*κ + 24*a*κ^3 + 16*a*κ*ω^2 - 12*b*c^2*κ,
      -18*a^2*c*κ - 12*a*b*c*κ - 6*b^2*c*κ - 12*c^3*κ + 6*c*κ^3 + 8*c*κ*ω^2;
      -18*a^2*c*κ - 12*a*b*c*κ - 6*b^2*c*κ - 12*c^3*κ + 6*c*κ^3 + 8*c*κ*ω^2,
      -12*a*c^2*κ - 12*b*c^2*κ] := by
  rw [h.x3, x2_explizit h, y2_explizit h, x1_explizit h, y1_explizit h, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Dritter Jet von Y. -/
theorem y3_explizit (h : Rekursion a b c κ ω X Y L) :
    Y 3 = !![6*a^4 + 18*a^2*c^2 - 36*a^2*κ^2 - 8*a^2*ω^2 + 12*a*b*c^2 + 6*b^2*c^2 + 6*c^4
        - 18*c^2*κ^2 - 8*c^2*ω^2 + 6*κ^4 + 8*κ^2*ω^2 + 2*ω^4,
      6*a^3*c + 6*a^2*b*c + 6*a*b^2*c + 12*a*c^3 - 18*a*c*κ^2 - 8*a*c*ω^2 + 6*b^3*c
        + 12*b*c^3 - 6*b*c*κ^2 - 8*b*c*ω^2;
      6*a^3*c + 6*a^2*b*c + 6*a*b^2*c + 12*a*c^3 - 18*a*c*κ^2 - 8*a*c*ω^2 + 6*b^3*c
        + 12*b*c^3 - 6*b*c*κ^2 - 8*b*c*ω^2,
      6*a^2*c^2 + 12*a*b*c^2 + 6*b^4 + 18*b^2*c^2 - 8*b^2*ω^2 + 6*c^4 - 6*c^2*κ^2
        - 8*c^2*ω^2 + 2*ω^4] := by
  rw [h.y3, x2_explizit h, y2_explizit h, x1_explizit h, y1_explizit h, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Vierter Jet von Y. -/
theorem y4_explizit (h : Rekursion a b c κ ω X Y L) :
    Y 4 = !![120*a^4*κ + 288*a^2*c^2*κ - 240*a^2*κ^3 - 120*a^2*κ*ω^2 + 144*a*b*c^2*κ
        + 48*b^2*c^2*κ + 72*c^4*κ - 96*c^2*κ^3 - 80*c^2*κ*ω^2 + 24*κ^5 + 40*κ^3*ω^2
        + 16*κ*ω^4,
      96*a^3*c*κ + 72*a^2*b*c*κ + 48*a*b^2*c*κ + 144*a*c^3*κ - 96*a*c*κ^3 - 80*a*c*κ*ω^2
        + 24*b^3*c*κ + 96*b*c^3*κ - 24*b*c*κ^3 - 40*b*c*κ*ω^2;
      96*a^3*c*κ + 72*a^2*b*c*κ + 48*a*b^2*c*κ + 144*a*c^3*κ - 96*a*c*κ^3 - 80*a*c*κ*ω^2
        + 24*b^3*c*κ + 96*b*c^3*κ - 24*b*c*κ^3 - 40*b*c*κ*ω^2,
      72*a^2*c^2*κ + 96*a*b*c^2*κ + 72*b^2*c^2*κ + 48*c^4*κ - 24*c^2*κ^3
        - 40*c^2*κ*ω^2] := by
  rw [h.y4, x3_explizit h, y3_explizit h, x2_explizit h, y2_explizit h, x1_explizit h,
    y1_explizit h, h.x0, h.y0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Erster Jet der Flussmatrix. -/
theorem l1_explizit (h : Rekursion a b c κ ω X Y L) : L 1 = !![-κ, 0; 0, 0] := by
  rw [h.l1, h.y0, h.l0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Zweiter Jet der Flussmatrix. -/
theorem l2_explizit (h : Rekursion a b c κ ω X Y L) :
    L 2 = !![a^2 + c^2 - ω^2, a*c + b*c; a*c + b*c, b^2 + c^2 - ω^2] := by
  rw [h.l2, l1_explizit h, y1_explizit h, h.y0, h.l0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Dritter Jet der Flussmatrix. -/
theorem l3_explizit (h : Rekursion a b c κ ω X Y L) :
    L 3 = !![3*a^2*κ + c^2*κ + κ*ω^2, 3*a*c*κ + b*c*κ; 2*a*c*κ, 2*c^2*κ] := by
  rw [h.l3, l2_explizit h, l1_explizit h, y2_explizit h, y1_explizit h, h.y0, h.l0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Vierter Jet der Flussmatrix. -/
theorem l4_explizit (h : Rekursion a b c κ ω X Y L) :
    L 4 = !![-3*a^4 - 9*a^2*c^2 + 12*a^2*κ^2 + 2*a^2*ω^2 - 6*a*b*c^2 - 3*b^2*c^2 - 3*c^4
        + 2*c^2*κ^2 + 2*c^2*ω^2 + ω^4,
      -3*a^3*c - 3*a^2*b*c - 3*a*b^2*c - 6*a*c^3 + 12*a*c*κ^2 + 2*a*c*ω^2 - 3*b^3*c
        - 6*b*c^3 + 2*b*c*κ^2 + 2*b*c*ω^2;
      -3*a^3*c - 3*a^2*b*c - 3*a*b^2*c - 6*a*c^3 + 6*a*c*κ^2 + 2*a*c*ω^2 - 3*b^3*c
        - 6*b*c^3 + 2*b*c*ω^2,
      -3*a^2*c^2 - 6*a*b*c^2 - 3*b^4 - 9*b^2*c^2 + 2*b^2*ω^2 - 3*c^4 + 6*c^2*κ^2
        + 2*c^2*ω^2 + ω^4] := by
  rw [h.l4, l3_explizit h, l2_explizit h, l1_explizit h, y3_explizit h, y2_explizit h,
    y1_explizit h, h.y0, h.l0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Bobs Zeile (Index 1) des fünften Jets der Flussmatrix. -/
theorem l5_zeile_bob (h : Rekursion a b c κ ω X Y L) :
    L 5 1 0 = -36*a^3*c*κ - 24*a^2*b*c*κ - 16*a*b^2*c*κ - 48*a*c^3*κ + 24*a*c*κ^3
        + 20*a*c*κ*ω^2 - 20*b*c^3*κ
      ∧ L 5 1 1 = -36*a^2*c^2*κ - 44*a*b*c^2*κ - 36*b^2*c^2*κ - 28*c^4*κ + 24*c^2*κ^3
        + 20*c^2*κ*ω^2 := by
  rw [h.l5, l4_explizit h, l3_explizit h, l2_explizit h, l1_explizit h, y4_explizit h,
    y3_explizit h, y2_explizit h, y1_explizit h, h.y0, h.l0]
  constructor <;> simp <;> ring

/-- **Fünfter Koeffizient.** (L 5 * !![b, -c; -c, a]) 1 1 = -20 c^2 κ (a + b)(a b - c^2):
der Stoß κ bei Alice erscheint in Bobs Zeile nur zusammen mit der Verschränkung c. -/
theorem koeffizient_fuenf (h : Rekursion a b c κ ω X Y L) :
    (L 5 * !![b, -c; -c, a]) 1 1 = -20 * c ^ 2 * κ * (a + b) * (a * b - c ^ 2) := by
  obtain ⟨h10, h11⟩ := l5_zeile_bob h
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
  ring

/-- **Ordnungen 0 bis 4 sind κ-frei.** Die Einträge (L n * !![b, -c; -c, a]) 1 1 für
n = 0, ..., 4 hängen nicht vom Stoß κ ab. -/
theorem koeffizienten_kappafrei (h : Rekursion a b c κ ω X Y L) :
    (L 0 * !![b, -c; -c, a]) 1 1 = a
      ∧ (L 1 * !![b, -c; -c, a]) 1 1 = 0
      ∧ (L 2 * !![b, -c; -c, a]) 1 1 = a * b ^ 2 - a * ω ^ 2 - b * c ^ 2
      ∧ (L 3 * !![b, -c; -c, a]) 1 1 = 0
      ∧ (L 4 * !![b, -c; -c, a]) 1 1 = -3*a^2*b*c^2 - 3*a*b^4 - 6*a*b^2*c^2 + 2*a*b^2*ω^2
          + 3*a*c^4 + a*ω^4 + 3*b^3*c^2 + 6*b*c^4 - 2*b*c^2*ω^2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.l0]
    simp
  · rw [l1_explizit h]
    simp
  · rw [l2_explizit h]
    simp
    ring
  · rw [l3_explizit h]
    simp
    ring
  · rw [l4_explizit h]
    simp
    ring

/-- Bornsche Kovarianz C0 = (1/(2(a b - c^2))) !![b, -c; -c, a] der Dichte exp(-x^T X 0 x). -/
def C0 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * (a * b - c ^ 2))) • !![b, -c; -c, a]

/-- C0 ist die Inverse von 2 X 0 (für a b - c^2 ≠ 0). -/
theorem kovarianz_invers (hdet : a * b - c ^ 2 ≠ 0) :
    C0 a b c * ((2 : ℝ) • !![a, c; c, b]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C0] <;> field_simp <;> ring

/-- **Fünfter Jet der Zweizeitkorrelation.** (L 5 * C0) 1 1 = -10 c^2 κ (a + b). -/
theorem korrelation_fuenf (h : Rekursion a b c κ ω X Y L) (hdet : a * b - c ^ 2 ≠ 0) :
    (L 5 * C0 a b c) 1 1 = -10 * c ^ 2 * κ * (a + b) := by
  rw [C0, Matrix.mul_smul, Matrix.smul_apply, koeffizient_fuenf h, smul_eq_mul]
  field_simp
  ring

/-- **Signal genau bei Verschränkung.** Für a + b ≠ 0 stimmen die Werte -10 c^2 κ (a + b)
zweier Stoßwerte genau dann überein, wenn c = 0 oder κ1 = κ2. -/
theorem signal_genau_bei_verschraenkung (a b c κ1 κ2 : ℝ) (hab : a + b ≠ 0) :
    -10 * c ^ 2 * κ1 * (a + b) = -10 * c ^ 2 * κ2 * (a + b) ↔ c = 0 ∨ κ1 = κ2 := by
  constructor
  · intro he
    have h0 : c ^ 2 * (κ1 - κ2) * (a + b) = 0 := by linear_combination (-1 / 10 : ℝ) * he
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h2)
      · exact Or.inr (sub_eq_zero.mp h2)
    · exact absurd h1 hab
  · rintro (h | h)
    · rw [h]
      ring
    · rw [h]

/-- **Signal in Bobs Korrelation.** Für zwei Lösungen mit gleichen a, b, c, ω und Stoßwerten
κ1, κ2 stimmen die fünften Jets von Bobs Zweizeitkorrelation genau dann überein, wenn c = 0
oder κ1 = κ2. -/
theorem signal_korrelation {κ1 κ2 : ℝ} {X' Y' L' : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : Rekursion a b c κ1 ω X Y L) (h2 : Rekursion a b c κ2 ω X' Y' L')
    (hdet : a * b - c ^ 2 ≠ 0) (hab : a + b ≠ 0) :
    (L 5 * C0 a b c) 1 1 = (L' 5 * C0 a b c) 1 1 ↔ c = 0 ∨ κ1 = κ2 := by
  rw [korrelation_fuenf h1 hdet, korrelation_fuenf h2 hdet]
  exact signal_genau_bei_verschraenkung a b c κ1 κ2 hab

/-- **Bobs Gleichzeitmomente sind κ-frei.** C0 1 1 = a/(2(a b - c^2)) ist der Born-Wert von
x_B^2, und (!![κ, 0; 0, 0] * C0) 1 1 verschwindet; der Realteil von E[x_B p_B] ist -ħ mal
dem Eintrag (Y 0 * C0) 1 1 (nicht formalisiert). -/
theorem bob_momente_qm (a b c κ : ℝ) :
    C0 a b c 1 1 = a / (2 * (a * b - c ^ 2)) ∧ (!![κ, 0; 0, 0] * C0 a b c) 1 1 = 0 := by
  constructor
  · rw [C0, Matrix.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    simp
  · simp [C0]

end SignalHybrid

end
