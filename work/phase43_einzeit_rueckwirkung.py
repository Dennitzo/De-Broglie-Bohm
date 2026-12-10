# -*- coding: utf-8 -*-
"""Phase 43 (Kapitel 23.7): Rueckwirkung der Gowdy-Wellen auf den homogenen Hintergrund.

Nullmode der Einzeit-Rekonstruktion:  nu0_t = -1/(4t) + (kappa/2pi) sum_f E_f(t),
E_f = int (H_B + Q) dtheta = totale Bohmsche Energie des Feldes f (int Qtilde = int Q).
Geprueft: Mittelwertsatz E_Born[E] = <H>, Zerlegung E = sum_i D_i z_i^2 + const,
Asymptotik D_kk ~ 1/(8 k^2 t^3), <H_k> = (hbar/2) sqrt(k^2 + 1/(4t^2)) - 1/(32 k^3 t^4) + ...,
endliche Fluktuation der Rueckwirkung, renormierter Mittelwert.
"""
from pathlib import Path
import sys
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)

# ------------------------------------------------------------------ R1 Mittelwertsatz
x = sp.symbols("x", real=True)
a, b, h, t, k = sp.symbols("a b hbar t k", positive=True)
psi = sp.exp(-(a + sp.I * b) * x**2 / 2)
rho = sp.exp(-a * x**2)
norm = sp.integrate(rho, (x, -sp.oo, sp.oo))
p2 = sp.integrate(sp.conjugate(psi) * (-h**2) * sp.diff(psi, x, 2), (x, -sp.oo, sp.oo)) / norm
x2 = sp.integrate(x**2 * rho, (x, -sp.oo, sp.oo)) / norm
H_qm = sp.simplify(p2 / (2 * t) + t * k**2 * x2 / 2)
S = -h * b * x**2 / 2
Q = (h**2 / (2 * t)) * (a - a**2 * x**2)
E_B = sp.diff(S, x)**2 / (2 * t) + t * k**2 * x**2 / 2 + Q
E_mittel = sp.simplify(sp.integrate(E_B * rho, (x, -sp.oo, sp.oo)) / norm)
pr.check("R1.1", "Mittelwertsatz: E_Born[p_B^2/2t + t k^2 x^2/2 + Q] = <H_k> (Gauss-Mode)", is_zero(E_mittel - H_qm), str(H_qm))
pr.check("R1.2", "<H_k> = hbar^2 (a^2+b^2)/(4 a t) + t k^2/(4a)", is_zero(H_qm - (h**2 * (a**2 + b**2) / (4 * a * t) + t * k**2 / (4 * a))))
E_ohneQ = sp.simplify(sp.integrate((E_B - Q) * rho, (x, -sp.oo, sp.oo)) / norm)
pr.mutation("R1.1m", "Gegenprobe: ohne Quantenpotential stimmt der Mittelwert nicht", is_zero(E_ohneQ - H_qm))

# nicht-gaussischer Zustand numerisch (Gitter): Superposition zweier Gauss-Pakete, t = 1.3, k = 2
xs = np.linspace(-12, 12, 6001)
dx = xs[1] - xs[0]
tt, kk, hh = 1.3, 2.0, 1.0
ps = np.exp(-(xs - 1.5)**2 / 1.2 + 0.7j * xs) + 0.8 * np.exp(-(xs + 1.0)**2 / 0.8 - 0.4j * xs**2)
ps = ps / np.sqrt(np.sum(np.abs(ps)**2) * dx)
amp = np.abs(ps)
dps = np.gradient(ps, dx)
d2amp = np.gradient(np.gradient(amp, dx), dx)
Sx = np.imag(dps / ps) * hh
Qx = -(hh**2 / (2 * tt)) * d2amp / amp
E_num = np.sum(amp**2 * (Sx**2 / (2 * tt) + tt * kk**2 * xs**2 / 2 + Qx)) * dx
d2ps = np.gradient(dps, dx)
H_num = np.real(np.sum(np.conj(ps) * (-(hh**2) / (2 * tt) * d2ps + tt * kk**2 * xs**2 / 2 * ps)) * dx)
pr.check("R1.3", "Mittelwertsatz auch fuer einen nicht-gaussischen Zustand (Gitter, rel. < 1e-4)",
         abs(E_num - H_num) < 1e-4 * abs(H_num), f"{E_num:.8f} vs {H_num:.8f}")

# ------------------------------------------------------------------ R2 Zerlegung der totalen Bohmschen Energie
hb = 1.0


def breiten(ks, t_):
    w = hankel1(0, ks * t_)
    wd = -ks * hankel1(1, ks * t_)
    A = -(1j * t_ / hb) * wd / w
    return A.real, A.imag, np.abs(w)


K, NT, t1 = 10, 1024, 1.0
ks = np.arange(1, K + 1)
ar, br, _ = breiten(ks, t1)
rng = np.random.default_rng(7)
xk, yk = rng.normal(0, np.sqrt(1 / (2 * ar))), rng.normal(0, np.sqrt(1 / (2 * ar)))
th = np.linspace(0, 2 * np.pi, NT, endpoint=False)
C = np.cos(np.outer(th, ks)) / np.sqrt(np.pi)
Sn = np.sin(np.outer(th, ks)) / np.sqrt(np.pi)
qp = (-Sn * ks) @ xk + (C * ks) @ yk
pi_ = C @ (-hb * br * xk) + Sn @ (-hb * br * yk)
F = C @ (ar * xk) + Sn @ (ar * yk)
Qfull = (hb**2 / (2 * t1)) * ((C**2) @ ar + (Sn**2) @ ar - F**2)
E_quad = np.sum(pi_**2 / (2 * t1) + t1 * qp**2 / 2 + Qfull) * (2 * np.pi / NT)
Dkk = hb**2 / (2 * t1) * (br**2 - ar**2) + t1 * ks**2 / 2
E_form = np.sum(Dkk * (xk**2 + yk**2)) + np.sum(2 * hb**2 * ar / (2 * t1))
pr.check("R2.1", "int (H_B + Q) dtheta = sum_k D_kk (x_k^2+y_k^2) + sum_k hbar^2 a_k/t (Quadratur)",
         abs(E_quad - E_form) < 1e-9 * abs(E_form), f"{E_quad:.12f} vs {E_form:.12f}")

# ------------------------------------------------------------------ R3 Asymptotik (mpmath, 40 Stellen)
mp.mp.dps = 40


def mode(kv, tv):
    z = kv * tv
    w = mp.hankel1(0, z)
    wd = -kv * mp.hankel1(1, z)
    A = -(1j * tv) * wd / w
    a_, b_ = mp.re(A), mp.im(A)
    D = (b_**2 - a_**2) / (2 * tv) + tv * kv**2 / 2
    H = (a_**2 + b_**2) / (4 * a_ * tv) + tv * kv**2 / (4 * a_)
    return a_, b_, D, H


r_D, r_H1, r_H2 = [], [], []
for tv in (mp.mpf(1), mp.mpf(2)):
    for kv in (200, 800, 3200):
        a_, b_, D, H = mode(mp.mpf(kv), tv)
        r_D.append(float(D * kv**2 * tv**3))
        r_H1.append(float((H - kv / 2) * kv * tv**2))
        r_H2.append(float((H - mp.sqrt(kv**2 + 1 / (4 * tv**2)) / 2) * kv**3 * tv**4))
pr.check("R3.1", "Energiefluktuation je Mode: D_kk k^2 t^3 -> 1/8", max(abs(v - 0.125) for v in r_D[2::3]) < 1e-3, f"{r_D}")
pr.check("R3.2", "Mittel je Mode: (<H_k> - hbar k/2) k t^2 -> 1/16", max(abs(v - 0.0625) for v in r_H1[2::3]) < 1e-4, f"{r_H1}")
pr.check("R3.3", "nach Abzug von (hbar/2) sqrt(k^2+1/(4t^2)): Rest k^3 t^4 -> -1/32", max(abs(v + 1 / 32) for v in r_H2[2::3]) < 1e-3, f"{r_H2}")
pr.mutation("R3.1m", "Gegenprobe: D_kk k^2 t^3 -> 1/4", max(abs(v - 0.25) for v in r_D[2::3]) < 1e-3)

# ------------------------------------------------------------------ R4 endliche Fluktuation, renormierter Mittelwert
def summen(Kmax, tv):
    kv = np.arange(1, Kmax + 1, dtype=float)
    a_, b_, _ = breiten(kv, tv)
    D = hb**2 / (2 * tv) * (b_**2 - a_**2) + tv * kv**2 / 2
    H = hb**2 * (a_**2 + b_**2) / (4 * a_ * tv) + tv * kv**2 / (4 * a_)
    var = np.sum(D**2 / a_**2)                       # Var(int E) = sum_k D_kk^2 / a_k^2
    ren = np.sum(2 * (H - hb / 2 * np.sqrt(kv**2 + 1 / (4 * tv**2))))
    D0 = hb**2 / (2 * tv) * b_**2 + tv * kv**2 / 2   # ohne Quantenpotential
    var0 = np.sum(D0**2 / a_**2)
    return var, ren, var0


s1, s2, s3 = summen(100, 1.0), summen(200, 1.0), summen(400, 1.0)
pr.check("R4.1", "Fluktuation der totalen Bohmschen Energie konvergiert (K = 100, 200, 400)",
         abs(s3[0] - s2[0]) < 1e-8 and abs(s2[0] - s1[0]) < 1e-6, f"{s1[0]:.12f}, {s2[0]:.12f}, {s3[0]:.12f}")
pr.check("R4.2", "renormierter Mittelwert sum 2(<H_k> - (hbar/2) omega_eff) konvergiert",
         abs(s3[1] - s2[1]) < 1e-6 and abs(s2[1] - s1[1]) < 1e-5, f"{s1[1]:.10f}, {s2[1]:.10f}, {s3[1]:.10f}")
pr.mutation("R4.1m", "Gegenprobe: ohne Quantenpotential sei die Energiefluktuation konvergent",
            abs(s3[2] - s2[2]) < 1e-3 * s3[2])

# ------------------------------------------------------------------ R5 zeitintegrierte Rueckwirkung auf nu0 (Fluktuation)
def var_nu0(Kmax, t0=1.0, tend=3.0, n=801, kap=1.0):
    kv = np.arange(1, Kmax + 1, dtype=float)
    a0, _, r0 = breiten(kv, t0)
    ts = np.linspace(t0, tend, n)
    integ = np.zeros(Kmax)
    for i, tv in enumerate(ts):
        a_, b_, r_ = breiten(kv, tv)
        D = hb**2 / (2 * tv) * (b_**2 - a_**2) + tv * kv**2 / 2
        wgt = (tend - t0) / (n - 1) * (0.5 if i in (0, n - 1) else 1.0)
        integ += wgt * D * (r_ / r0)**2                 # z_k(t) = z_k(t0) |w_k(t)|/|w_k(t0)|
    # Var[(kap/2pi) sum_i integ_i (z_i0^2 - s_i0^2)] mit zwei Moden je k, Var(z^2) = 2 s^4, s^2 = 1/(2 a0)
    return (kap / (2 * np.pi))**2 * np.sum(2 * integ**2 * 2 / (2 * a0)**2)


v1, v2 = var_nu0(60), var_nu0(120)
pr.check("R5.1", "Fluktuation der Rueckwirkung auf nu0 ueber [1,3] konvergiert (K = 60, 120)",
         abs(v2 - v1) < 1e-6 * max(v2, 1e-12) + 1e-14, f"rms {np.sqrt(v1):.6e}, {np.sqrt(v2):.6e}")

ok = pr.finish()
