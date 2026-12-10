/-
Beweis: Zeitabhaengige Konfigurationsmetrik (Gewichtsumrechnung) und mehrere quadratische Constraints (Satz 8)
Kapitel: 22
Baut auf: Funktional/Synthese/KovarianteStromidentitaet; Funktional/Synthese/KovarianteAequivarianz; Funktional/Synthese/KonformeOperatorordnung
Aussage: Fuer mu(tau,q), N q-unabhaengig gilt die Punktidentitaet d_tau(mu R^2) + div(mu N J) = mu d_tau R^2 + N div(mu J) + mu R^2 d_tau ln mu; auf der Kontinuitaetsflaeche ist damit d_tau(mu R^2) + div(mu N J) = mu R^2 d_tau ln mu; in zwei Dimensionen gilt fuer det G = g11 g22 - g12^2 ungleich 0 die Jacobi-Formel det G (g22 d11 + g11 d22 - 2 g12 d12)/det G = g22 d11 + g11 d22 - 2 g12 d12. Fuer zwei quadratische Constraints C_x = (1/2) G_x^{AB} p_A p_B + V_x und C_y = (1/2) G_y^{AB} p_A p_B + V_y mit q-unabhaengigen inversen Metriken G_x, G_y in zwei Dimensionen und Quantenpotentialen Q_x, Q_y gilt auf dem Graphen p = dS unter den beiden nach q differenzierten Hamilton-Jacobi-Identitaeten von C_x + Q_x und C_y + Q_y fuer die Klammer der klassischen Constraints {C_x, C_y} = -G_y^{AB} dS_B d_A Q_x + G_x^{AB} dS_B d_A Q_y (die volle Klammer {C_x + Q_x, C_y + Q_y} ist hier nicht Gegenstand); bei gleicher Metrik G_x = G_y erzwingen die beiden Hamilton-Jacobi-Identitaeten fuer die Gesamtpotentiale U = V + Q an einem Punkt U_x = -(1/2) G^{AB} dS_A dS_B = U_y und fuer q-unabhaengige Metriken in ihrer nach q differenzierten Form dU_x = dU_y; fuer N_y ungleich 0 ist N_x (a b) = (N_x/N_y)(N_y (a b)).
-/

import Mathlib

namespace QuadratischeConstraintsBlaetterung

noncomputable section

/-!
Die Ableitungen werden als Jets uebergeben: `mutau` ist d_tau mu, `mu0`, `mu1` sind die
raeumlichen Ableitungen von mu, `R2t` ist d_tau R^2, `J00`, `J11` die raeumlichen
Ableitungen des Stroms. Alle Saetze sind punktweise Polynomidentitaeten; Glattheit und
Existenz sind nicht Gegenstand dieser Datei. Der Bezeichner `mut` ist reserviert;
die Zeitableitung von mu wird deshalb als `mutau` gefuehrt.
-/

/-- **Gewichtsumrechnung.** Mit den Jets von mu, N und R^2 gilt die Punktidentitaet
der Dichtegleichung: die Gewichtsquelle mu R^2 d_tau ln mu ist genau der Unterschied
zwischen der Kovariant- und der Koordinatendichte. -/
theorem dichte_gewicht (mu mutau mu0 mu1 N R2 R2t J0 J1 J00 J11 : ℝ) :
    (mutau * R2 + mu * R2t + N * (mu0 * J0 + mu * J00) + N * (mu1 * J1 + mu * J11))
      - R2 * mutau
      = mu * R2t + N * (mu0 * J0 + mu * J00 + mu1 * J1 + mu * J11) := by
  ring

/-- **Normbilanz.** Auf der Kontinuitaetsflaeche mu d_tau R^2 + N div(mu J) = 0 ist
damit d_tau(mu R^2) + div(mu N J) = mu R^2 d_tau ln mu, also ist die Koordinatendichte
R^2 transportiert, die Massendichte mu R^2 wird mit der Gewichtsquelle erzeugt. -/
theorem normbilanz (mu mutau R2 R2t N divmuJ : ℝ)
    (hkont : mu * R2t + N * divmuJ = 0) :
    mutau * R2 + (mu * R2t + N * divmuJ) = mutau * R2 := by
  rw [hkont]
  ring

/-- **Jacobi-Formel in zwei Dimensionen.** Fuer det G = g11 g22 - g12^2 ungleich null ist
G^{AB} d_tau G_{AB} = det G^{-1} (g22 d11 + g11 d22 - 2 g12 d12); mit
d_tau det G = g22 d11 + g11 d22 - 2 g12 d12 folgt d_tau ln det G = G^{AB} d_tau G_{AB}. -/
theorem jacobi_zwei_dim (g11 g12 g22 d11 d12 d22 : ℝ)
    (h : g11 * g22 - g12 ^ 2 ≠ 0) :
    (g11 * g22 - g12 ^ 2) *
      ((g22 * d11 + g11 * d22 - 2 * g12 * d12) / (g11 * g22 - g12 ^ 2))
      = g22 * d11 + g11 * d22 - 2 * g12 * d12 := by
  field_simp [h]

/-- **Satz 8: Klammer der klassischen Constraints auf dem Graphen.**
C_x = (1/2) G_x^{AB} p_A p_B + V_x mit q-unabhaengiger inverser Metrik G_x (Eintraege
`gx00`, `gx01`, `gx11`), ebenso C_y; `gS0`, `gS1` ist dS, `H00`, `H01`, `H11` die
Hesse-Matrix von S, `u0x`, `u1x` ist d_p C_x = G_x dS auf dem Graphen. `dWx0`, `dWx1`
sind die partiellen q-Ableitungen d_A C_x = d_A V_x bei festem p, auf dem Graphen
p = dS ausgedrueckt durch die nach q differenzierte Hamilton-Jacobi-Identitaet
C_x + Q_x = 0 (G_x^{AB} dS_A H_{BC} + d_C V_x + d_C Q_x = 0); `dWy0`, `dWy1` ebenso fuer
C_y + Q_y. Die linke Seite ist die Poisson-Klammer
{C_x, C_y} = d_A C_x d_{p_A} C_y - d_{p_A} C_x d_A C_y der klassischen Constraints auf
dem Graphen. Die volle Klammer {C_x + Q_x, C_y + Q_y} verschwindet auf dem Graphen
identisch (bewiesen in Funktional/Synthese/MehrzeitenIntegrabilitaet,
`klammer_graph_null`) und ist nicht Gegenstand dieses Satzes. -/
theorem klammer_quadratisch
    (gx00 gx01 gx11 gy00 gy01 gy11 gS0 gS1 H00 H01 H11
     dQx0 dQx1 dQy0 dQy1 : ℝ) :
    let u0x := gx00 * gS0 + gx01 * gS1
    let u1x := gx01 * gS0 + gx11 * gS1
    let u0y := gy00 * gS0 + gy01 * gS1
    let u1y := gy01 * gS0 + gy11 * gS1
    let dWx0 := -dQx0 - u0x * H00 - u1x * H01
    let dWx1 := -dQx1 - u0x * H01 - u1x * H11
    let dWy0 := -dQy0 - u0y * H00 - u1y * H01
    let dWy1 := -dQy1 - u0y * H01 - u1y * H11
    (u0y * dWx0 + u1y * dWx1) - (u0x * dWy0 + u1x * dWy1)
      = -(u0y * dQx0 + u1y * dQx1) + (u0x * dQy0 + u1x * dQy1) := by
  intro u0x u1x u0y u1y dWx0 dWx1 dWy0 dWy1
  simp only [u0x, u1x, u0y, u1y, dWx0, dWx1, dWy0, dWy1]
  ring

/-- **Skalierung der Fuehrung mit der Lapse.** Fuer N_y ungleich 0 ist
N_x (a b) = (N_x/N_y)(N_y (a b)): zwei Fuehrungskomponenten N_x G^{AB} dS_B und
N_y G^{AB} dS_B mit derselben inversen Metrik unterscheiden sich an einem Punkt um den
Faktor N_x/N_y. Ein Kriterium fuer Blaetterungsunabhaengigkeit wird damit nicht
behauptet. -/
theorem fuehrung_proportional (Nx Ny a b : ℝ) (hNy : Ny ≠ 0) :
    Nx * (a * b) = (Nx / Ny) * (Ny * (a * b)) := by
  field_simp [hNy]

/-- **Gleiche Metrik, gleiches Potential.** Gilt G_x = G_y und an einem Punkt fuer die
Gesamtpotentiale U = V + Q beider Constraints die Hamilton-Jacobi-Identitaet
U_x = -(1/2) G_x^{AB} dS_A dS_B und U_y = -(1/2) G_y^{AB} dS_A dS_B, so ist U_x = U_y.
Haben die Gesamtpotentiale bei gleicher Metrik an einem Punkt verschiedene Werte, so
gibt es dort also keinen gemeinsamen Graphen p = dS. -/
theorem gleiche_metrik_gleiches_potential (gx00 gx01 gx11 gy00 gy01 gy11 gS0 gS1 Ux Uy : ℝ)
    (h00 : gx00 = gy00) (h01 : gx01 = gy01) (h11 : gx11 = gy11)
    (hx : Ux = -(1 / 2) * (gx00 * gS0 ^ 2 + 2 * gx01 * gS0 * gS1 + gx11 * gS1 ^ 2))
    (hy : Uy = -(1 / 2) * (gy00 * gS0 ^ 2 + 2 * gy01 * gS0 * gS1 + gy11 * gS1 ^ 2)) :
    Ux = Uy := by
  rw [hx, hy, h00, h01, h11]

/-- **Gleiche Metrik, gleicher Gradient.** Fuer q-unabhaengige G_x = G_y folgt aus den
nach q differenzierten Hamilton-Jacobi-Identitaeten
d_C U_x = -G_x^{AB} dS_A H_{BC} und d_C U_y = -G_y^{AB} dS_A H_{BC} (Hesse-Matrix
`H00`, `H01`, `H11`) dU_x = dU_y. -/
theorem gleiche_metrik_gleicher_gradient
    (gx00 gx01 gx11 gy00 gy01 gy11 gS0 gS1 H00 H01 H11 dUx0 dUx1 dUy0 dUy1 : ℝ)
    (h00 : gx00 = gy00) (h01 : gx01 = gy01) (h11 : gx11 = gy11)
    (hx0 : dUx0 = -(gx00 * gS0 + gx01 * gS1) * H00 - (gx01 * gS0 + gx11 * gS1) * H01)
    (hx1 : dUx1 = -(gx00 * gS0 + gx01 * gS1) * H01 - (gx01 * gS0 + gx11 * gS1) * H11)
    (hy0 : dUy0 = -(gy00 * gS0 + gy01 * gS1) * H00 - (gy01 * gS0 + gy11 * gS1) * H01)
    (hy1 : dUy1 = -(gy00 * gS0 + gy01 * gS1) * H01 - (gy01 * gS0 + gy11 * gS1) * H11) :
    dUx0 = dUy0 ∧ dUx1 = dUy1 := by
  constructor
  · rw [hx0, hy0, h00, h01, h11]
  · rw [hx1, hy1, h00, h01, h11]

end
end QuadratischeConstraintsBlaetterung