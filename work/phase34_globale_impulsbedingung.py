# -*- coding: utf-8 -*-
"""Phase 34: Globale Impulsbedingung bei O(kappa^2) (Entscheidungstor 2).

Leitfrage: Bleibt die globale Impulsbedingung K = oint lambda*pi*q' dtheta bei
O(kappa^2) erhalten oder liegt eine Obstruktion vor?

Die globale Impulsbedingung ist der Null-Fourier-Anteil des Impulsconstraints
(nu_theta = kappa*sum_f pi_f q_f'); mit dem dynamischen Lapse-Verhaeltnis lambda
aus Teil C wird sie zu K = oint lambda*pi*q' dtheta. Die K-dot-Identitaet
    Kdot = oint lam_t*pi*q' dtheta - oint lam*F*q' dtheta
folgt aus der Impulsbilanz mit Lapse (GowdyFlaechenLapse.impulsbilanz_lapse) und
der partiellen Integration oint lam^2*H' = -2 oint lam*lam'*H. Der Bohm-Kraft-Term
verschwindet translationsinvariant (oint q'*f = 0, phase28 D4.1); die Obstruktion
ist der Lapse-Rueckwirkungsterm oint lam_t*pi*q' mit lam_t = -kappa e^{2nu} t lam^3
(rho - p_theta). Beschreibungen in ASCII (Konsolen-Encoding).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase34_globale_impulsbedingung")

t, th = sp.symbols("t theta", real=True)
kap, hb = sp.symbols("kappa hbar", positive=True)

# =============================================================== E1 K-dot-Identitaet
# Impulsbilanz mit Lapse (wie GowdyFlaechenLapse.impulsbilanz_lapse, Jet-Form).
pi_, pith, qth, qthth = sp.symbols("pi pi_theta q_theta q_thetatheta")
lam, lamt, lamth = sp.symbols("lam lam_t lam_theta")
F_ = sp.symbols("F")
Hexpr = pi_ ** 2 / (2 * t) + t * qth ** 2 / 2
Hthexpr = pi_ * pith / t + t * qth * qthth
pidot = lamth * t * qth + lam * t * qthth - F_          # Bohm-Gleichung mit Lapse
qthdot = (lamth * pi_ + lam * pith) / t                 # d_theta(q_t) = d_theta(lam*pi/t)
lhs = pidot * qth + pi_ * qthdot
rhs = (lamth * Hexpr + lam * Hthexpr) + lamth * Hexpr - F_ * qth
pr.check("E1.0", "Impulsbilanz mit Lapse: pi_dot*q' + pi*(q')_t = (lam'*H + lam*H') + lam'*H - F*q'",
         is_zero(lhs - rhs), sp.simplify(lhs - rhs))

# Partielle Integration: oint lam^2 * H' dtheta = -2 oint lam*lam'*H dtheta (Periode).
# Aquivalent: oint [lam^2 H' + 2 lam lam' H] dtheta = oint (lam^2 H)' dtheta = 0 (Totalableitung).
a1, a2, b1, b2, b3 = sp.symbols("a1 a2 b1 b2 b3")
lam_f = 1 + a1 * sp.cos(th) + a2 * sp.sin(2 * th)
H_f = b1 + b2 * sp.cos(2 * th) + b3 * sp.sin(th)
diff_int = sp.integrate(sp.expand(lam_f ** 2 * sp.diff(H_f, th)
                                  + 2 * lam_f * sp.diff(lam_f, th) * H_f), (th, 0, 2 * sp.pi))
pr.check("E1.1", "Partielle Integration: oint lam^2 H' dtheta = -2 oint lam lam' H dtheta",
         is_zero(sp.simplify(diff_int)), sp.simplify(diff_int))
pr.mutation("E1.1m", "falsches Vorzeichen: oint lam^2 H' dtheta = +2 oint lam lam' H dtheta ist nicht erfuellt",
            is_zero(sp.simplify(sp.integrate(sp.expand(lam_f ** 2 * sp.diff(H_f, th)
                                                       - 2 * lam_f * sp.diff(lam_f, th) * H_f),
                                             (th, 0, 2 * sp.pi)))))

# K-dot-Identitaet, algebraischer Kern: oint lam*(2 lam' H + lam H') dtheta = 0.
# Damit gilt oint lam*(Impulsbilanz) = - oint lam*F*q', also Kdot = oint lam_t*pi*q' - oint lam*F*q'.
# Geprueft an einem zweiten, unabhaengigen Fouriertest (andere Moden als E1.1).
c1, c2, c3, d1, d2 = sp.symbols("c1 c2 c3 d1 d2")
lam_g = 1 + c1 * sp.cos(2 * th) + c2 * sp.sin(th) + c3 * sp.cos(3 * th)
H_g = d1 + d2 * sp.cos(th - 0.7) + c1 * sp.sin(2 * th)
kern = sp.integrate(sp.expand(lam_g * (2 * sp.diff(lam_g, th) * H_g + lam_g * sp.diff(H_g, th))),
                    (th, 0, 2 * sp.pi))
pr.check("E1.2", "K-dot-Kern: oint lam*(2 lam' H + lam H') dtheta = 0 (Totalableitung, zweiter Fouriertest)",
         is_zero(sp.simplify(kern)), sp.simplify(kern))
pr.mutation("E1.2m", "falsches Vorzeichen im Kern: oint lam*(2 lam' H - lam H') dtheta ist nicht null",
            is_zero(sp.simplify(sp.integrate(sp.expand(lam_g * (2 * sp.diff(lam_g, th) * H_g - lam_g * sp.diff(H_g, th))),
                                             (th, 0, 2 * sp.pi)))))

# =============================================================== E2 Translationsinvarianz und Ordnung
# Der Bohm-Kraft-Term oint lam*F*q' verschwindet fuer lam == 1 translationsinvariant.
x1, y1 = sp.symbols("x1 y1", real=True)
aa = sp.symbols("a", positive=True)
e_c = sp.cos(th) / sp.sqrt(sp.pi)
e_s = sp.sin(th) / sp.sqrt(sp.pi)
q1 = x1 * e_c + y1 * e_s
Qges = hb ** 2 * aa / (2 * t) - hb ** 2 * aa ** 2 * (x1 ** 2 + y1 ** 2) / (2 * t)
f1 = sp.diff(Qges, x1) * e_c + sp.diff(Qges, y1) * e_s     # Bohm-Kraft f = delta Q / delta q
term_trans = sp.integrate(sp.expand(sp.diff(q1, th) * f1), (th, 0, 2 * sp.pi))
pr.check("E2.0", "Translationsinvarianz: oint q'*f dtheta = 0 (der Bohm-Kraft-Term faellt fuer lam=1 weg)",
         is_zero(term_trans), term_trans)
pr.mutation("E2.0m", "falsch: oint q'*f dtheta ist nicht null", is_zero(term_trans + 1))

# Ordnung: der Obstruktionsterm oint lam_t*pi*q' ist O(kappa*hbar^2); die Bohm-Kraft ist O(hbar^2).
rho, ptheta = sp.symbols("rho p_theta")
nu_s = sp.symbols("nu")
lam_t_ord = -kap * sp.exp(2 * nu_s) * t * lam ** 3 * (rho - ptheta)
pr.check("E2.1", "Lapse-Rueckwirkung: lam_t = -kappa e^{2nu} t lam^3 (rho - p_theta) ist O(kappa)",
         not is_zero(sp.diff(lam_t_ord, kap)), sp.diff(lam_t_ord, kap))
pr.check("E2.2", "Gegenprobe: rho = p_theta (V = 0, Q = 0) erzwingt lam_t = 0 (keine Obstruktion)",
         is_zero(lam_t_ord.subs(rho, ptheta)), lam_t_ord.subs(rho, ptheta))

# =============================================================== E3 Hybrides Minimalmodell (eine Mode)
# Kinematik: K = oint pi*q' dtheta fuer q = x(t)cos(k theta) + y(t)sin(k theta), lam = 1.
# Ergebnis (Unabhaengigkeit von der Feldgleichung): K = -pi*k*t*(x*y_t - y*x_t) = -pi*k*t*L.
kk = sp.symbols("k", integer=True, positive=True)
xt = sp.Function("x")(t)
yt = sp.Function("y")(t)
q_mode = xt * sp.cos(kk * th) + yt * sp.sin(kk * th)
pi_mode = t * sp.diff(q_mode, t)
K_mode = sp.simplify(sp.integrate(sp.expand(pi_mode * sp.diff(q_mode, th)), (th, 0, 2 * sp.pi)))
L_mode = xt * sp.diff(yt, t) - yt * sp.diff(xt, t)
pr.check("E3.0", "Minimalmodell eine Mode: K = oint pi*q' dtheta = -pi*k*t*(x*y_t - y*x_t) (Drehimpuls)",
         is_zero(K_mode + sp.pi * kk * t * L_mode), K_mode)
# Kontrollfall k = 1 mit expliziten Funktionen x = cos t, y = sin t: L = 1, also K = -pi*t.
K_k1 = sp.simplify(K_mode.subs(kk, 1).subs({xt: sp.cos(t), yt: sp.sin(t)}))
pr.check("E3.1", "Kontrollfall k=1, x=cos t, y=sin t: K = -pi*t (Drehimpuls L=1)",
         is_zero(K_k1 + sp.pi * t), K_k1)
pr.mutation("E3.1m", "falsches Vorzeichen: K = +pi*t waere", is_zero(K_k1 - sp.pi * t))

# =============================================================== E4 Pseudospektrale Numerik N >= 3K
# K(t) = oint lam*pi*q' dtheta pseudospektral (Fourier-Kollokation, N >= 3K Stuetzstellen).
# Vakuumkonfiguration (x_k, y_k proportional zur Ermakov-Breite rho_k) hat L_k = 0, also K = 0;
# eine rotierende Konfiguration (Phasenversatz cos/sin) liefert L_k != 0.
import numpy as np

K_CUT = 8
N_GRID = 3 * K_CUT          # N >= 3K fuer pseudospektrale Aufloesung
theta_grid = 2 * np.pi * np.arange(N_GRID) / N_GRID


def feld_gitter(K_max, xk, yk):
    """q(theta) auf dem Gitter aus den Modenamplituden xk[k], yk[k] (k=1..K_max)."""
    q = np.zeros_like(theta_grid)
    for k in range(1, K_max + 1):
        q += (xk[k] * np.cos(k * theta_grid) + yk[k] * np.sin(k * theta_grid)) / np.sqrt(np.pi)
    return q


def spektral_dtheta(f):
    """Spektrale 1. Ableitung d/dtheta via FFT (periodisch)."""
    fhat = np.fft.fft(f)
    n = np.fft.fftfreq(len(f), d=1.0 / len(f))
    return np.real(np.fft.ifft(1j * n * fhat))


def K_pseudospektral(K_max, xk, yk, xdk, ydk, t_val):
    """K = oint pi*q' dtheta; pi = t*q_t, q' spektral, Integral Trapz (spektral genau)."""
    assert len(theta_grid) >= 3 * K_max, "N muss >= 3K sein"
    q = feld_gitter(K_max, xk, yk)
    qt = feld_gitter(K_max, xdk, ydk)
    qp = spektral_dtheta(q)
    pi = t_val * qt
    return (2 * np.pi / len(theta_grid)) * np.sum(pi * qp)


def ermakov_breite(k, tt, h=1.0):
    """rho_k(t) = |H_0^{(1)}(kt)| = sqrt(J_0^2 + Y_0^2); Amplitude der Bohm-Bahn."""
    from mpmath import besselj, bessely, mpf
    return np.sqrt(float(besselj(0, k * tt)) ** 2 + float(bessely(0, k * tt)) ** 2)


# (a) Vakuumkonfiguration: x_k = y_k = k^-4 * rho_k(t)/rho_k(1) -> L_k = 0 -> K = 0.
tt = 2.0
xk_vac = {k: k ** -4 * ermakov_breite(k, tt) / ermakov_breite(k, 1.0) for k in range(1, K_CUT + 1)}
yk_vac = dict(xk_vac)
# Zeitableitung entlang der Bahn: dx_k/dt = k^-4 * rhodot_k/rho_k(1); rhodot numerisch.
eps = 1e-6
xdk_vac = {k: k ** -4 * (ermakov_breite(k, tt + eps) - ermakov_breite(k, tt - eps)) / (2 * eps)
           / ermakov_breite(k, 1.0) for k in range(1, K_CUT + 1)}
ydk_vac = dict(xdk_vac)
K_vac = K_pseudospektral(K_CUT, xk_vac, yk_vac, xdk_vac, ydk_vac, tt)
pr.check("E4.0", "Pseudospektral N>=3K: Vakuumkonfiguration (x_k=y_k proportional rho_k) gibt K = 0",
         abs(K_vac) < 1e-10, K_vac)

# (b) Rotierende Konfiguration: x_k = A_k cos(w_k t), y_k = A_k sin(w_k t) -> L_k = A_k^2 w_k != 0.
w_k = {k: 0.5 * k for k in range(1, K_CUT + 1)}
A_k = {k: k ** -2 for k in range(1, K_CUT + 1)}
xk_rot = {k: A_k[k] * np.cos(w_k[k] * tt) for k in range(1, K_CUT + 1)}
yk_rot = {k: A_k[k] * np.sin(w_k[k] * tt) for k in range(1, K_CUT + 1)}
xdk_rot = {k: -A_k[k] * w_k[k] * np.sin(w_k[k] * tt) for k in range(1, K_CUT + 1)}
ydk_rot = {k: A_k[k] * w_k[k] * np.cos(w_k[k] * tt) for k in range(1, K_CUT + 1)}
K_rot = K_pseudospektral(K_CUT, xk_rot, yk_rot, xdk_rot, ydk_rot, tt)
# Analytisch: K = oint pi*q' dtheta = -t*sum_k k*L_k mit L_k = x_k*ydot_k - y_k*xdot_k.
K_rot_analyt = -tt * sum(k * (xk_rot[k] * ydk_rot[k] - yk_rot[k] * xdk_rot[k]) for k in range(1, K_CUT + 1))
pr.check("E4.1", "Rotierende Konfiguration: L_k != 0, also K != 0 (der Drehimpuls ist die Obstruktion)",
         abs(K_rot) > 1e-6, K_rot)
pr.check("E4.2", "Pseudospektrales K stimmt mit der Modensumme K = -t*sum_k k*L_k ueberein",
         abs(K_rot - K_rot_analyt) < 1e-9, (K_rot, K_rot_analyt))
pr.mutation("E4.2m", "falsch: das pseudospektrale K waere nicht die Modensumme (Vorzeichen gedreht)",
            abs(K_rot + K_rot_analyt) < 1e-9)

pr.finish()