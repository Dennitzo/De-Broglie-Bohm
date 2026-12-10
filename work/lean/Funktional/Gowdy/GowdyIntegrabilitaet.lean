/-
Beweis: Gowdy-Modell: Impulsbilanz, Integrabilität der Quadratur für nu und Defekt durch die Quantenkraft
Kapitel: 19
Baut auf: keine
Aussage: Für reelle Jets t, q', q'', q-Punkt, q-Punkt-Punkt und q-Punkt-Strich einer Lösung an einem Punkt (t, theta) sei P = t q-Punkt q' die Impulsdichte, dP = (q-Punkt + t q-Punkt-Punkt) q' + t q-Punkt q-Punkt-Strich ihre t-Ableitung und dH = t (q-Punkt q-Punkt-Strich + q' q'') die theta-Ableitung der Energiedichte t (q-Punkt^2 + q'^2)/2; dann gilt die Impulsbilanz dP - dH = q' (t q-Punkt-Punkt + q-Punkt - t q''), also dP = dH unter der klassischen Gleichung t q-Punkt-Punkt + q-Punkt - t q'' = 0; unter der geführten Gleichung t q-Punkt-Punkt + q-Punkt - t q'' = -f mit f = delta Q/delta q(theta) und Q_theta = d_theta Q gilt dP - dH - Q_theta = -(q' f + Q_theta), im ultralokalen Fall f = g1, Q_theta = g1 q' also -2 g1 q', im Einmodenfall mit F = a q, G = a^2 q, F_theta = a q' ist q' G + F F_theta = 2 a^2 q q'; für nu_{t theta} = kappa dP und nu_{theta t} = kappa (dH + Q_theta) ist nu_{t theta} - nu_{theta t} = kappa (dP - dH - Q_theta), unter der geführten Gleichung also -kappa (q' f + Q_theta), so dass für kappa ungleich 0 nu_{t theta} = nu_{theta t} genau dann gilt, wenn q' f + Q_theta = 0; als wirkliche Ableitungen: hat s -> q-Punkt(s) bei t die Ableitung q-Punkt-Punkt und s -> q'(s) die Ableitung q-Punkt-Strich, so hat s -> s q-Punkt(s) q'(s) bei t die Ableitung dP, und hat theta -> q-Punkt(theta) die Ableitung q-Punkt-Strich und theta -> q'(theta) die Ableitung q'', so hat theta -> t (q-Punkt^2 + q'^2)/2 die Ableitung dH.
-/

import Mathlib

/-!
Polarisiertes Gowdy-Modell, Rekonstruktion der Metrikfunktion nu durch Quadratur
(Kapitel 19). Die Bezeichner sind Jets an einem Punkt (t, theta):
`qt` = q-Punkt, `qtt` = q-Punkt-Punkt, `qp` = q', `qpp` = q'', `qtp` = q-Punkt-Strich.
Die Symmetrie der gemischten Ableitung (d_t q' = d_theta q-Punkt) geht dadurch ein,
dass derselbe Jet `qtp` in dP und dH steht. Die Funktionalableitung des
Quantenpotentials und seine theta-Ableitung gehen als Zahlen `f` und `Qθ` ein; ihre
Herkunft aus einem Zustand ist nicht Gegenstand dieser Datei.
-/

noncomputable section

namespace GowdyIntegrabilitaet

/-- Impulsdichte P = t q-Punkt q'. -/
def P (t qt qp : ℝ) : ℝ := t * qt * qp

/-- t-Ableitung der Impulsdichte als Jet: (q-Punkt + t q-Punkt-Punkt) q' + t q-Punkt q-Punkt-Strich. -/
def dP (t qt qtt qp qtp : ℝ) : ℝ := (qt + t * qtt) * qp + t * qt * qtp

/-- theta-Ableitung der Energiedichte t (q-Punkt^2 + q'^2)/2 als Jet. -/
def dH (t qt qp qpp qtp : ℝ) : ℝ := t * (qt * qtp + qp * qpp)

/-- **Impulsbilanz.** dP - dH = q' (t q-Punkt-Punkt + q-Punkt - t q''). -/
theorem impulsbilanz (t qt qtt qp qpp qtp : ℝ) :
    dP t qt qtt qp qtp - dH t qt qp qpp qtp = qp * (t * qtt + qt - t * qpp) := by
  unfold dP dH
  ring

/-- **Klassische Integrabilität.** Unter der Gowdy-Wellengleichung
t q-Punkt-Punkt + q-Punkt - t q'' = 0 ist d_t P = d_theta H. -/
theorem integrabel_klassisch (t qt qtt qp qpp qtp : ℝ) (hw : t * qtt + qt - t * qpp = 0) :
    dP t qt qtt qp qtp = dH t qt qp qpp qtp := by
  have h := impulsbilanz t qt qtt qp qpp qtp
  rw [hw, mul_zero] at h
  linarith

/-- **Defekt der geführten Gleichung.** Unter t q-Punkt-Punkt + q-Punkt - t q'' = -f
(f = delta Q/delta q(theta)) ist dP - dH - Q_theta = -(q' f + Q_theta). -/
theorem defekt_bohm (t qt qtt qp qpp qtp f Qθ : ℝ) (hw : t * qtt + qt - t * qpp = -f) :
    dP t qt qtt qp qtp - dH t qt qp qpp qtp - Qθ = -(qp * f + Qθ) := by
  rw [impulsbilanz, hw]
  ring

/-- **Ultralokaler Defekt.** Für ein lokales Q = g(q(theta)) mit g1 = g'(q) ist
f = g1 und Q_theta = g1 q'; der Defekt ist dann -2 g1 q'. -/
theorem ultralokal_defekt (t qt qtt qp qpp qtp g1 : ℝ) (hw : t * qtt + qt - t * qpp = -g1) :
    dP t qt qtt qp qtp - dH t qt qp qpp qtp - g1 * qp = -2 * g1 * qp := by
  rw [defekt_bohm t qt qtt qp qpp qtp g1 (g1 * qp) hw]
  ring

/-- **Einmodenfall.** Für F = a q, G = a^2 q und F_theta = a q' ist
q' G + F F_theta = 2 a^2 q q'. -/
theorem einmoden_defekt (a q qp : ℝ) :
    qp * (a ^ 2 * q) + (a * q) * (a * qp) = 2 * a ^ 2 * q * qp := by
  ring

/-- **Integrabilität der Quadratur für nu.** Mit nu_{t theta} = kappa dP und
nu_{theta t} = kappa (dH + Q_theta) ist die Differenz kappa (dP - dH - Q_theta). -/
theorem nu_integrabilitaet (κ t qt qtt qp qpp qtp Qθ : ℝ) :
    κ * dP t qt qtt qp qtp - κ * (dH t qt qp qpp qtp + Qθ)
      = κ * (dP t qt qtt qp qtp - dH t qt qp qpp qtp - Qθ) := by
  ring

/-- Unter der geführten Gleichung ist die Integrabilitätsdifferenz der Quadratur für nu
gleich -kappa (q' f + Q_theta); sie verschwindet also genau dann, wenn q' f + Q_theta = 0
(für kappa ungleich 0). -/
theorem nu_defekt (κ t qt qtt qp qpp qtp f Qθ : ℝ) (hκ : κ ≠ 0)
    (hw : t * qtt + qt - t * qpp = -f) :
    (κ * dP t qt qtt qp qtp - κ * (dH t qt qp qpp qtp + Qθ) = -κ * (qp * f + Qθ))
      ∧ (κ * dP t qt qtt qp qtp = κ * (dH t qt qp qpp qtp + Qθ) ↔ qp * f + Qθ = 0) := by
  have h : κ * dP t qt qtt qp qtp - κ * (dH t qt qp qpp qtp + Qθ) = -κ * (qp * f + Qθ) := by
    rw [nu_integrabilitaet, defekt_bohm t qt qtt qp qpp qtp f Qθ hw]
    ring
  refine ⟨h, ?_⟩
  constructor
  · intro he
    have h0 : -κ * (qp * f + Qθ) = 0 := by rw [← h, he, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (neg_eq_zero.mp h1) hκ
    · exact h1
  · intro he
    rw [he, mul_zero] at h
    linarith

/-- **Impulsdichte als wirkliche Ableitung.** Hat s -> q-Punkt(s) bei t die Ableitung
q-Punkt-Punkt und s -> q'(s) die Ableitung q-Punkt-Strich, so hat s -> s q-Punkt(s) q'(s)
bei t die Ableitung dP. -/
theorem impuls_ableitung (qtF qpF : ℝ → ℝ) (t qtt qtp : ℝ)
    (hqt : HasDerivAt qtF qtt t) (hqp : HasDerivAt qpF qtp t) :
    HasDerivAt (fun s => P s (qtF s) (qpF s)) (dP t (qtF t) qtt (qpF t) qtp) t := by
  unfold P dP
  convert ((hasDerivAt_id' t).fun_mul hqt).fun_mul hqp using 1
  ring

/-- **Energiedichte als wirkliche Ableitung.** Hat theta -> q-Punkt(theta) bei theta0 die
Ableitung q-Punkt-Strich und theta -> q'(theta) die Ableitung q'', so hat
theta -> t (q-Punkt^2 + q'^2)/2 bei theta0 die Ableitung dH. -/
theorem energie_ableitung (qtF qpF : ℝ → ℝ) (t θ0 qpp qtp : ℝ)
    (hqt : HasDerivAt qtF qtp θ0) (hqp : HasDerivAt qpF qpp θ0) :
    HasDerivAt (fun θ => t * (qtF θ ^ 2 + qpF θ ^ 2) / 2) (dH t (qtF θ0) (qpF θ0) qpp qtp) θ0 := by
  unfold dH
  convert (((hqt.fun_pow 2).add (hqp.fun_pow 2)).const_mul t).div_const 2 using 1
  ring

/-- **Impulsbilanz entlang zweier Linien.** Längs der t-Linie (Funktionen qtF, qpF mit
Werten q-Punkt, q' bei t) und längs der theta-Linie (Funktionen qtG, qpG mit denselben
Werten bei theta0) haben P und die Energiedichte die Ableitungen dP und dH, und deren
Differenz ist q' (t q-Punkt-Punkt + q-Punkt - t q''). Die Gleichheit der gemischten
Ableitungen geht als gemeinsamer Wert q-Punkt-Strich beider Linien ein. -/
theorem impulsbilanz_ableitung (qtF qpF qtG qpG : ℝ → ℝ) (t θ0 qt qtt qp qpp qtp : ℝ)
    (hF1 : qtF t = qt) (hF2 : qpF t = qp) (hG1 : qtG θ0 = qt) (hG2 : qpG θ0 = qp)
    (hqtF : HasDerivAt qtF qtt t) (hqpF : HasDerivAt qpF qtp t)
    (hqtG : HasDerivAt qtG qtp θ0) (hqpG : HasDerivAt qpG qpp θ0) :
    HasDerivAt (fun s => P s (qtF s) (qpF s)) (dP t qt qtt qp qtp) t
      ∧ HasDerivAt (fun θ => t * (qtG θ ^ 2 + qpG θ ^ 2) / 2) (dH t qt qp qpp qtp) θ0
      ∧ dP t qt qtt qp qtp - dH t qt qp qpp qtp = qp * (t * qtt + qt - t * qpp) := by
  refine ⟨?_, ?_, impulsbilanz t qt qtt qp qpp qtp⟩
  · rw [← hF1, ← hF2]
    exact impuls_ableitung qtF qpF t qtt qtp hqtF hqpF
  · rw [← hG1, ← hG2]
    exact energie_ableitung qtG qpG t θ0 qpp qtp hqtG hqpG

end GowdyIntegrabilitaet

end
