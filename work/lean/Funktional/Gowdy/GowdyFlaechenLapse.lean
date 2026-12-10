/-
Beweis: Gowdy-Flaechenblaetterung mit dynamischem Lapse: Lapse-Gleichung, konforme Einschraenkung, Legendre-Transformation, Fuehrung, Impulsbilanz und theta-Reparametrisierung
Kapitel: 19
Baut auf: Funktional/Gowdy/GowdyIntegrabilitaet
Aussage: Aus -E*lam_t/(t*lam^3) = kappa*(rho - p_theta) folgt lam_t = -kappa*t*lam^3*(rho - p_theta)/E; bei lam_t = 0 und kappa ungleich 0 folgt rho = p_theta und mit rho - p_theta = 2*V auch V = 0; aus pi = t*q_t/lam folgt die Legendre-Identität pi*q_t - (t/2)*(q_t^2/lam - lam*q_theta^2) = lam*pi^2/(2*t) + lam*t*q_theta^2/2; die Führung lam*pi/t ist die Ableitung von p ↦ lam*p^2/(2*t) + lam*t*q_theta^2/2 bei p = pi; die Impulsbilanz pi_dot*q_theta + pi*q_theta_dot = (lam_theta*H + lam*H_theta) + lam_theta*H - F*q_theta gilt für H, H_theta, pi_dot, q_theta_dot wie angegeben; aus Ebar = E*h1^2 und lamT = lam/h1 folgt Ebar*lamT^2 = E*lam^2.
-/

import Mathlib

noncomputable section

namespace GowdyFlaechenLapse

/-- Lapse-Gleichung: nach lam_t aufgelöst. -/
theorem lapse_gleichung (E lamt t lam kap rho ptheta : ℝ)
    (hE : E ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0)
    (h : -E * lamt / (t * lam ^ 3) = kap * (rho - ptheta)) :
    lamt = -kap * t * lam ^ 3 * (rho - ptheta) / E := by
  have h1 : t * lam ^ 3 ≠ 0 := mul_ne_zero ht (pow_ne_zero 3 hlam)
  calc lamt = (-E * lamt / (t * lam ^ 3)) * (-(t * lam ^ 3) / E) := by field_simp
    _ = (kap * (rho - ptheta)) * (-(t * lam ^ 3) / E) := by rw [h]
    _ = -kap * t * lam ^ 3 * (rho - ptheta) / E := by field_simp

/-- Konforme Flächenzeit erzwingt V = 0. -/
theorem konform_erzwingt (E lamt t lam kap rho ptheta V : ℝ)
    (hkap : kap ≠ 0)
    (h : -E * lamt / (t * lam ^ 3) = kap * (rho - ptheta))
    (hlamt : lamt = 0) (hV : rho - ptheta = 2 * V) :
    rho = ptheta ∧ V = 0 := by
  have h0 : -E * lamt / (t * lam ^ 3) = 0 := by rw [hlamt]; ring
  have hz : kap * (rho - ptheta) = 0 := by linarith
  have hr : rho - ptheta = 0 := (mul_eq_zero.mp hz).resolve_left hkap
  exact ⟨by linarith, by linarith⟩

/-- Legendre-Transformation mit Lapse. -/
theorem legendre_lapse (pi qt lam t qtheta : ℝ) (hlam : lam ≠ 0) (ht : t ≠ 0)
    (hpi : pi = t * qt / lam) :
    pi * qt - (t / 2) * (qt ^ 2 / lam - lam * qtheta ^ 2)
      = lam * pi ^ 2 / (2 * t) + lam * t * qtheta ^ 2 / 2 := by
  rw [hpi]
  field_simp
  ring

/-- Führung: lam*pi/t ist die Ableitung der Hamiltondichte nach dem Impuls. -/
theorem fuehrung_lapse (lam t pi qtheta : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun p => lam * p ^ 2 / (2 * t) + lam * t * qtheta ^ 2 / 2)
      (lam * pi / t) pi := by
  have hfun : (fun p : ℝ => lam * p ^ 2 / (2 * t) + lam * t * qtheta ^ 2 / 2)
      = (fun p : ℝ => (lam / (2 * t)) * p ^ 2 + lam * t * qtheta ^ 2 / 2) := by
    funext p
    ring
  rw [hfun]
  have hsq : HasDerivAt (fun p : ℝ => p ^ 2) (2 * pi) pi := by
    simpa using hasDerivAt_pow 2 pi
  have h1 : HasDerivAt (fun p : ℝ => (lam / (2 * t)) * p ^ 2) ((lam / (2 * t)) * (2 * pi)) pi :=
    hsq.const_mul (lam / (2 * t))
  have h2 : HasDerivAt (fun p : ℝ => lam * t * qtheta ^ 2 / 2) 0 pi :=
    hasDerivAt_const pi (lam * t * qtheta ^ 2 / 2)
  have h3 := h1.add h2
  have hder : (lam / (2 * t)) * (2 * pi) + 0 = lam * pi / t := by
    field_simp
    ring
  rw [← hder]
  exact h3

/-- Impulsbilanz mit Lapse. -/
theorem impulsbilanz_lapse (pi pitheta qtheta qthetatheta lam lamtheta t F : ℝ) (ht : t ≠ 0) :
    let H := pi ^ 2 / (2 * t) + t * qtheta ^ 2 / 2
    let Htheta := pi * pitheta / t + t * qtheta * qthetatheta
    let pidot := lamtheta * t * qtheta + lam * t * qthetatheta - F
    let qthetadot := (lamtheta * pi + lam * pitheta) / t
    pidot * qtheta + pi * qthetadot
      = (lamtheta * H + lam * Htheta) + lamtheta * H - F * qtheta := by
  dsimp only
  field_simp
  ring

/-- theta-Reparametrisierung: Ebar*lamT^2 ist invariant. -/
theorem reparametrisierung (Ebar E h1 lamT lam : ℝ) (hh1 : h1 ≠ 0)
    (hEbar : Ebar = E * h1 ^ 2) (hlamT : lamT = lam / h1) :
    Ebar * lamT ^ 2 = E * lam ^ 2 := by
  rw [hEbar, hlamT]
  field_simp

end GowdyFlaechenLapse

end
