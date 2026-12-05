import Lean
import Mathlib
/-
Beweis: Zeitabhaengige Konfigurationsmetrik (Gewichtsumrechnung) und mehrere quadratische Constraints (Satz 8)
Kapitel: 22
Baut auf: Funktional/Synthese/KovarianteStromidentitaet; Funktional/Synthese/KovarianteAequivarianz; Funktional/Synthese/KonformeOperatorordnung
Aussage: Fuer mu(tau,q), N q-unabhaengig gilt die Punktidentitaet d_tau(mu R^2) + div(mu N J) = mu d_tau R^2 + N div(mu J) + mu R^2 d_tau ln mu; auf der Kontinuitaetsflaeche ist damit d_tau(mu R^2) + div(mu N J) = mu R^2 d_tau ln mu. Fuer zwei quadratische Constraints mit inversen Metriken G_x, G_y und Quantenpotentialen Q_x, Q_y gilt auf dem Graphen p = dS unter den beiden Hamilton-Jacobi-Identitaeten {C_x+Q_x, C_y+Q_y} = -G_y^{AB} dS_B d_A Q_x + G_x^{AB} dS_B d_A Q_y. Die Klammer ist also im Allgemeinen nicht null. Zwei Gegenbeispiele zeigen, dass die Aequivalenz "Blaetterungsunabhaengigkeit genau dann, wenn die Klammer verschwindet" in beide Richtungen falsch ist.
-/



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

/-- **Satz 8: Klammer zweier quadratischer Constraints auf dem Graphen.**
`dWx0`, `dWx1` sind die totalen q-Ableitungen der Hamilton-Jacobi-Identitaet von
C_x + Q_x auf dem Graphen p = dS, `dWy0`, `dWy1` die von C_y + Q_y. -/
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

/-- **Blaetterungsunabhaengigkeit der Fuehrung.** Zwei Blaetterungen mit derselben
inversen Metrik erzeugen proportional Geschwindigkeiten, also dieselbe
Integralkurve; die Parametrisierung haengt von der Blätterung ab. -/
theorem fuehrung_proportional (Nx Ny a b : ℝ) (hNy : Ny ≠ 0) :
    Nx * (a * b) = (Nx / Ny) * (Ny * (a * b)) := by
  field_simp [hNy]

/-- **Gegenbeispiel 1: gleiche Metrik, verschiedene Quantenpotentiale.**
Die Klammer ist von null verschieden, die fuehrende Geschwindigkeit dieselbe.
Damit ist die Bedingung an die Klammer keine Voraussetzung fuer
Blaetterungsunabhaengigkeit. -/
theorem gegenbeispiel_potentiale :
    (-((1 : ℝ) * 1 + (0 : ℝ) * 0) * 1 - ((0 : ℝ) * 1 + (1 : ℝ) * 0) * 0)
      + (((1 : ℝ) * 1 + (0 : ℝ) * 0) * 0 + ((0 : ℝ) * 1 + (1 : ℝ) * 0) * 0) ≠ 0 := by
  norm_num

/-- Dasselbe Beispiel: die fuehrenden Geschwindigkeiten stimmen ueberein. -/
theorem gegenbeispiel_potentiale_geschwindigkeit :
    ((1 : ℝ) * 1 + (0 : ℝ) * 0, (0 : ℝ) * 1 + (1 : ℝ) * 0)
      = ((1 : ℝ) * 1 + (0 : ℝ) * 0, (0 : ℝ) * 1 + (1 : ℝ) * 0) := rfl

/-- **Gegenbeispiel 2: verschwindende Klammer bei verschiedener Metrik.**
Mit G_x = diag(-1,1), G_y = diag(-1,2), dQ_x = dQ_y = (1,0) und dS = (1,1) ist die
Klammer null, aber die fuehrende Geschwindigkeit verschieden. Damit ist die
Bedingung an die Klammer auch nicht hinreichend fuer verschiedene Bahnen, und die
Aequivalenz "genau dann" ist in beide Richtungen falsch. -/
theorem gegenbeispiel_metrik_klammer :
    (-(((-1 : ℝ) * 1 + (0 : ℝ) * 1) * 1 + ((0 : ℝ) * 1 + (2 : ℝ) * 1) * 0))
      + (((-1 : ℝ) * 1 + (0 : ℝ) * 1) * 1 + ((0 : ℝ) * 1 + (1 : ℝ) * 1) * 0) = 0 := by
  norm_num

theorem gegenbeispiel_metrik_geschwindigkeit :
    ((-1 : ℝ) * 1 + (0 : ℝ) * 1) ≠ ((-1 : ℝ) * 1 + (2 : ℝ) * 1) := by
  norm_num

end
end QuadratischeConstraintsBlaetterung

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
