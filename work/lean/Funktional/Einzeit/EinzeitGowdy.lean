/-
Beweis: Einzeit-Gowdy: Integrabilität der Einzeit-Rekonstruktion von nu, lokaler Defekt und theta-Bilanz der Gesamtspannung in konformer Flächenzeit
Kapitel: 23
Baut auf: Funktional/Gowdy/GowdyIntegrabilitaet; Funktional/Gowdy/GowdyBianchiBilanz; Funktional/Synthese/BianchiVertraeglichkeit
Aussage: Für reelle Jets an einem Punkt (t, theta), nämlich Pt, Pth, Ptt, Ptth, Pthth von P, Ft, Fth, Ftt, Ftth, Fthth von Phi, die Quantenkräfte FP, fPhi und Zth = d_theta Z, sind dth_nut = (t/4)(2 Pt Ptth + 2 Pth Pthth) + (kappa t/2)(2 Ft Ftth + 2 Fth Fthth) + Zth und dt_nuth = (1/2) Pt Pth + (t/2)(Ptt Pth + Pt Ptth) + kappa Ft Fth + kappa t (Ftt Fth + Ft Ftth) die wirklichen Ableitungen der Einzeit-Rekonstruktion nu_t = -1/(4t) + (t/4)(Pt^2 + Pth^2) + (kappa t/2)(Ft^2 + Fth^2) + Z längs einer theta-Linie und nu_theta = (t/2) Pt Pth + kappa t Ft Fth längs einer t-Linie (die Gleichheit der gemischten Ableitungen geht als gemeinsamer Jet Ptth bzw. Ftth ein), es gilt dt_nuth - dth_nut = (Pth/2)(t Ptt + Pt - t Pthth) + kappa Fth (t Ftt + Ft - t Fthth) - Zth, unter den geführten Gleichungen t Ptt + Pt - t Pthth = -FP und t Ftt + Ft - t Fthth = -fPhi mit Zth = -(FP Pth/2 + kappa fPhi Fth) also dt_nuth = dth_nut und mit einer lokalen Dichte Zth = kappa Qth der Defekt dt_nuth - dth_nut = -(FP Pth/2 + kappa (fPhi Fth + Qth)); hat nu längs theta die Ableitung nu_theta und Z die Ableitung Zth, so hat e^{-2 nu} Z/(kappa t) die Ableitung (Eth Z + E Zth)/(kappa t) mit E = e^{-2 nu}, Eth = -2 nu_theta E; für t, kappa ungleich 0, E als Variable mit Eth = -2 nu_theta E, rho = p_theta = E Z/(kappa t) mit theta-Jet (Eth Z + E Zth)/(kappa t), p_x - p_y = -FP E/(kappa t), m = m_t = 0, R = t, R_t = 1, R_theta = 0 und beliebigem p_perp ist die theta-Bilanz (wie B1) plus dem klassischen Kraftterm E fPhi Fth/t gleich E/(kappa t) (Zth + FP Pth/2 + kappa fPhi Fth), also 0 unter Zth = -(FP Pth/2 + kappa fPhi Fth), und für E, kappa, t ungleich 0 ist -FP E/(kappa t) = 0 genau dann, wenn FP = 0; nicht formalisiert sind die Herkunft von FP, fPhi und Z aus einem Zustand, die Existenz von Lösungen und die Quadratur von nu selbst.
-/

import Mathlib

/-!
Einzeit-Formulierung des polarisierten Gowdy-Modells mit Skalarfeld Phi (Kapitel 23). Die
Bezeichner sind Jets an einem Punkt (t, theta): `Pt` = P-Punkt, `Pth` = P', `Ptt`, `Ptth`
(gemischt), `Pthth`, ebenso `Ft`, `Fth`, `Ftt`, `Ftth`, `Fthth` für Phi. `FP` und `fΦ` sind
die Quantenkräfte auf P und Phi, `Zth` ist die theta-Ableitung der Quantenenergie Z. Die
Symmetrie der gemischten Ableitungen geht dadurch ein, dass derselbe Jet `Ptth` (bzw. `Ftth`)
in beiden Ableitungen steht. Quantenkräfte und Z gehen als Zahlen ein; ihre Herkunft aus
einem Zustand ist nicht Gegenstand dieser Datei. Die Bilanzfunktion `bilanzTheta` ist die
theta-Bilanz B1 aus GowdyBianchiBilanz, hier wiederholt.
-/

noncomputable section

namespace EinzeitGowdy

/-- Einzeit-Rekonstruktion nu_t = -1/(4t) + (t/4)(Pt^2 + Pth^2) + (kappa t/2)(Ft^2 + Fth^2) + Z. -/
def nut (t κ Pt Pth Ft Fth Z : ℝ) : ℝ :=
  -1 / (4 * t) + t / 4 * (Pt ^ 2 + Pth ^ 2) + κ * t / 2 * (Ft ^ 2 + Fth ^ 2) + Z

/-- Einzeit-Rekonstruktion nu_theta = (t/2) Pt Pth + kappa t Ft Fth. -/
def nuth (t κ Pt Pth Ft Fth : ℝ) : ℝ := t / 2 * Pt * Pth + κ * t * Ft * Fth

/-- theta-Ableitung von nu_t als Jet. -/
def dth_nut (t κ Pt Pth Ptth Pthth Ft Fth Ftth Fthth Zth : ℝ) : ℝ :=
  t / 4 * (2 * Pt * Ptth + 2 * Pth * Pthth) + κ * t / 2 * (2 * Ft * Ftth + 2 * Fth * Fthth) + Zth

/-- t-Ableitung von nu_theta als Jet. -/
def dt_nuth (t κ Pt Pth Ptt Ptth Ft Fth Ftt Ftth : ℝ) : ℝ :=
  1 / 2 * Pt * Pth + t / 2 * (Ptt * Pth + Pt * Ptth) + κ * Ft * Fth
    + κ * t * (Ftt * Fth + Ft * Ftth)

/-- **dth_nut ist eine wirkliche Ableitung.** Haben theta -> Pt, Pth, Ft, Fth, Z bei theta0
die Ableitungen Ptth, Pthth, Ftth, Fthth, Zth, so hat theta -> nu_t bei theta0 die
Ableitung dth_nut. -/
theorem nut_ableitung (t κ θ0 Ptth Pthth Ftth Fthth Zth : ℝ) (PtG PthG FtG FthG Zf : ℝ → ℝ)
    (hPt : HasDerivAt PtG Ptth θ0) (hPth : HasDerivAt PthG Pthth θ0)
    (hFt : HasDerivAt FtG Ftth θ0) (hFth : HasDerivAt FthG Fthth θ0)
    (hZ : HasDerivAt Zf Zth θ0) :
    HasDerivAt (fun θ => nut t κ (PtG θ) (PthG θ) (FtG θ) (FthG θ) (Zf θ))
      (dth_nut t κ (PtG θ0) (PthG θ0) Ptth Pthth (FtG θ0) (FthG θ0) Ftth Fthth Zth) θ0 := by
  unfold nut dth_nut
  convert (((hasDerivAt_const θ0 (-1 / (4 * t))).add
    (((hPt.fun_pow 2).add (hPth.fun_pow 2)).const_mul (t / 4))).add
    (((hFt.fun_pow 2).add (hFth.fun_pow 2)).const_mul (κ * t / 2))).add hZ using 1
  ring

/-- **dt_nuth ist eine wirkliche Ableitung.** Haben s -> Pt, Pth, Ft, Fth bei t die
Ableitungen Ptt, Ptth, Ftt, Ftth, so hat s -> nu_theta bei t die Ableitung dt_nuth. -/
theorem nuth_ableitung (t κ Ptt Ptth Ftt Ftth : ℝ) (PtF PthF FtF FthF : ℝ → ℝ)
    (hPt : HasDerivAt PtF Ptt t) (hPth : HasDerivAt PthF Ptth t)
    (hFt : HasDerivAt FtF Ftt t) (hFth : HasDerivAt FthF Ftth t) :
    HasDerivAt (fun s => nuth s κ (PtF s) (PthF s) (FtF s) (FthF s))
      (dt_nuth t κ (PtF t) (PthF t) Ptt Ptth (FtF t) (FthF t) Ftt Ftth) t := by
  unfold nuth dt_nuth
  convert ((((hasDerivAt_id' t).div_const 2).fun_mul hPt).fun_mul hPth).add
    ((((hasDerivAt_id' t).const_mul κ).fun_mul hFt).fun_mul hFth) using 1
  ring

/-- **Bilanz der Einzeit-Rekonstruktion.** dt_nuth - dth_nut
= (Pth/2)(t Ptt + Pt - t Pthth) + kappa Fth (t Ftt + Ft - t Fthth) - Zth. -/
theorem einzeit_bilanz (t κ Pt Pth Ptt Ptth Pthth Ft Fth Ftt Ftth Fthth Zth : ℝ) :
    dt_nuth t κ Pt Pth Ptt Ptth Ft Fth Ftt Ftth - dth_nut t κ Pt Pth Ptth Pthth Ft Fth Ftth Fthth Zth
      = Pth / 2 * (t * Ptt + Pt - t * Pthth) + κ * Fth * (t * Ftt + Ft - t * Fthth) - Zth := by
  unfold dt_nuth dth_nut
  ring

/-- **Integrabilität der Einzeit-Rekonstruktion.** Unter den geführten Gleichungen für P und
Phi und Zth = -(FP Pth/2 + kappa fPhi Fth) ist dt_nuth = dth_nut. -/
theorem integrabel_einzeit (t κ Pt Pth Ptt Ptth Pthth Ft Fth Ftt Ftth Fthth FP fΦ Zth : ℝ)
    (hP : t * Ptt + Pt - t * Pthth = -FP) (hF : t * Ftt + Ft - t * Fthth = -fΦ)
    (hZ : Zth = -(FP * Pth / 2 + κ * fΦ * Fth)) :
    dt_nuth t κ Pt Pth Ptt Ptth Ft Fth Ftt Ftth
      = dth_nut t κ Pt Pth Ptth Pthth Ft Fth Ftth Fthth Zth := by
  linear_combination einzeit_bilanz t κ Pt Pth Ptt Ptth Pthth Ft Fth Ftt Ftth Fthth Zth
    + (Pth / 2) * hP + (κ * Fth) * hF - hZ

/-- **Defekt bei lokaler Dichte.** Mit Zth = kappa Qth ist
dt_nuth - dth_nut = -(FP Pth/2 + kappa (fPhi Fth + Qth)). -/
theorem defekt_lokal (t κ Pt Pth Ptt Ptth Pthth Ft Fth Ftt Ftth Fthth FP fΦ Zth Qth : ℝ)
    (hP : t * Ptt + Pt - t * Pthth = -FP) (hF : t * Ftt + Ft - t * Fthth = -fΦ)
    (hZ : Zth = κ * Qth) :
    dt_nuth t κ Pt Pth Ptt Ptth Ft Fth Ftt Ftth - dth_nut t κ Pt Pth Ptth Pthth Ft Fth Ftth Fthth Zth
      = -(FP * Pth / 2 + κ * (fΦ * Fth + Qth)) := by
  linear_combination einzeit_bilanz t κ Pt Pth Ptt Ptth Pthth Ft Fth Ftt Ftth Fthth Zth
    + (Pth / 2) * hP + (κ * Fth) * hF - hZ

/-- **Quantenspannung als wirkliche Ableitung.** Hat theta -> nu bei theta0 die Ableitung
nu_theta und theta -> Z die Ableitung Zth, so hat theta -> e^{-2 nu} Z/(kappa t) die
Ableitung (Eth Z + E Zth)/(kappa t) mit E = e^{-2 nu(theta0)}, Eth = -2 nu_theta E. -/
theorem spannung_ableitung (κ t θ0 νth Zth : ℝ) (ν Z : ℝ → ℝ)
    (hν : HasDerivAt ν νth θ0) (hZ : HasDerivAt Z Zth θ0) :
    HasDerivAt (fun θ => Real.exp (-2 * ν θ) * Z θ / (κ * t))
      ((-2 * νth * Real.exp (-2 * ν θ0) * Z θ0 + Real.exp (-2 * ν θ0) * Zth) / (κ * t)) θ0 := by
  convert ((hν.const_mul (-2)).exp.fun_mul hZ).div_const (κ * t) using 1
  ring

/-- theta-Bilanz B1 (wie in GowdyBianchiBilanz). -/
def bilanzTheta (p_theta_th nu_th rho p_theta R_th R p_perp P_th p_x p_y m_t m R_t nu_t : ℝ) : ℝ :=
  p_theta_th + nu_th * (rho + p_theta) + R_th / R * (p_theta - p_perp) - P_th / 2 * (p_x - p_y)
    + m_t + m * (R_t / R + 2 * nu_t)

/-- **theta-Bilanz in konformer Flächenzeit.** Mit R = t, R_t = 1, R_theta = 0, m = m_t = 0,
rho = p_theta = E Z/(kappa t), deren theta-Jet (Eth Z + E Zth)/(kappa t), Eth = -2 nu_theta E
und p_x - p_y = -FP E/(kappa t) ist die theta-Bilanz plus dem klassischen Kraftterm
E fPhi Fth/t gleich E/(kappa t) (Zth + FP Pth/2 + kappa fPhi Fth); p_perp fällt heraus. Unter
Zth = -(FP Pth/2 + kappa fPhi Fth) verschwindet sie. -/
theorem bilanz_theta_einzeit (t κ E Eth Z Zth νth νt Pth FP fΦ Fth pperp px py : ℝ)
    (ht : t ≠ 0) (hκ : κ ≠ 0) (hEth : Eth = -2 * νth * E)
    (hxy : px - py = -FP * E / (κ * t)) :
    (bilanzTheta ((Eth * Z + E * Zth) / (κ * t)) νth (E * Z / (κ * t)) (E * Z / (κ * t)) 0 t
        pperp Pth px py 0 0 1 νt + E * fΦ * Fth / t
      = E / (κ * t) * (Zth + FP * Pth / 2 + κ * fΦ * Fth))
    ∧ (Zth = -(FP * Pth / 2 + κ * fΦ * Fth) →
      bilanzTheta ((Eth * Z + E * Zth) / (κ * t)) νth (E * Z / (κ * t)) (E * Z / (κ * t)) 0 t
        pperp Pth px py 0 0 1 νt + E * fΦ * Fth / t = 0) := by
  have key : bilanzTheta ((Eth * Z + E * Zth) / (κ * t)) νth (E * Z / (κ * t)) (E * Z / (κ * t))
      0 t pperp Pth px py 0 0 1 νt + E * fΦ * Fth / t
      = E / (κ * t) * (Zth + FP * Pth / 2 + κ * fΦ * Fth) := by
    unfold bilanzTheta
    rw [hxy, hEth]
    field_simp
    ring
  refine ⟨key, fun hZ => ?_⟩
  rw [key, hZ]
  ring

/-- **Klassische Anisotropie.** Für E, kappa, t ungleich 0 ist -FP E/(kappa t) = 0 genau dann,
wenn FP = 0. -/
theorem anisotropie_klassisch (t κ E FP : ℝ) (ht : t ≠ 0) (hκ : κ ≠ 0) (hE : E ≠ 0) :
    -FP * E / (κ * t) = 0 ↔ FP = 0 := by
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact neg_eq_zero.mp h2
      · exact absurd h2 hE
    · exact absurd h1 (mul_ne_zero hκ ht)
  · intro h
    rw [h, neg_zero, zero_mul, zero_div]

end EinzeitGowdy

end
