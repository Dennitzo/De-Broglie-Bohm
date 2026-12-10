# -*- coding: utf-8 -*-
"""Phase 31: UV-Tor — geglaettete Energiedichte, geglaetteter Defekt, Lapse-Quelle.

Varianzen als Doppelsummen ueber (k,l); Differenzfrequenz-Koeffizient t*k*l - hbar^2*a*b/t;
Hankel-Asymptotik; Schwellen; Numerik K=16..256 mit drei Testfunktionen (punktbweise und
gegl\u00e4ttet). Gegenproben: ohne Q, falsches Vorzeichen von Q, Breite t*k/(2*hbar).
Eine Definition des Zustands: zentriertes Hankel-Vakuum, Breiten a_k = Re A_k, b_k = Im A_k.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import sympy as sp
from scipy.special import hankel1
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase31_uv_glaettung")
t = 1.0
hb = 1.0
kap = 1.0

# ---------------------------------------------------------------- S1 Differenzfrequenz (symbolisch)
kk, ll, hhb, aa, bb, th = sp.symbols("k l hbar a b theta", real=True)
tt = sp.symbols("t", positive=True)
coef = tt * kk * ll - hhb ** 2 * aa * bb / tt
pr.check("S1.1", "Differenzfrequenz-Koeffizient t*k*l - hbar^2*a*b/t verschwindet fuer adiabaratische Breiten a=t*k/hbar, b=t*l/hbar",
         is_zero(coef.subs({aa: tt * kk / hhb, bb: tt * ll / hhb})))
lhs = tt * kk * ll * sp.sin(kk * th) * sp.sin(ll * th) - hhb ** 2 * aa * bb / tt * sp.cos(kk * th) * sp.cos(ll * th)
rhs = sp.Rational(1, 2) * ((tt * kk * ll - hhb ** 2 * aa * bb / tt) * sp.cos((kk - ll) * th)
                           - (tt * kk * ll + hhb ** 2 * aa * bb / tt) * sp.cos((kk + ll) * th))
pr.check("S1.2", "Produkt-Zerlegung des Mode-Kreuzterms in Differenz- und Summenfrequenz",
         is_zero(lhs - rhs))
pr.mutation("S1.2m", "Produkt-Zerlegung mit vertauschten Vorzeichen von Differenz- und Summenanteil",
            is_zero(lhs - sp.Rational(1, 2) * ((tt * kk * ll + hhb ** 2 * aa * bb / tt) * sp.cos((kk - ll) * th)
                                               - (tt * kk * ll - hhb ** 2 * aa * bb / tt) * sp.cos((kk + ll) * th))))
lhs_ad = lhs.subs({aa: tt * kk / hhb, bb: tt * ll / hhb})
pr.check("S1.3", "adiabaratisch faellt der Differenzanteil weg: bleibt -t*k*l*cos((k+l)*theta)",
         is_zero(lhs_ad + tt * kk * ll * sp.cos((kk + ll) * th)))


# ---------------------------------------------------------------- Zustandsdefinition (eine)
def widths(K, tt_=1.0, hb_=1.0, halbe_breite=False):
    ks = np.arange(1, K + 1)
    a = np.empty(K)
    b = np.empty(K)
    for j, k in enumerate(ks):
        z = k * tt_
        w = hankel1(0, z)
        wd = -k * hankel1(1, z)
        A = -(1j * tt_ / hb_) * wd / w
        a[j] = A.real
        b[j] = A.imag
    if halbe_breite:
        a = tt_ * ks / (2 * hb_)
    return ks, a, b


def mode_matrices(K, thetas, tt_=1.0, hb_=1.0, halbe_breite=False):
    """Liefert e, ep [n,2K], aa, bb [2K] fuer die Moden cos/sin bei thetas."""
    ks, a, b = widths(K, tt_, hb_, halbe_breite)
    c = np.cos(np.outer(thetas, ks)) / np.sqrt(np.pi)
    s = np.sin(np.outer(thetas, ks)) / np.sqrt(np.pi)
    e = np.concatenate([c, s], axis=1)
    ep = np.concatenate([-ks[None, :] * s, ks[None, :] * c], axis=1)
    aa = np.concatenate([a, a])
    bb = np.concatenate([b, b])
    return e, ep, aa, bb


def rms_quad(M, S):
    MS = M @ S
    val = 2.0 * np.trace(MS @ MS)
    return float(np.sqrt(val)) if val > 0 else 0.0


def gram_w(U, w):
    return (U * w[:, None]).T @ U


def gram2_w(U1, U2, w):
    return (U1 * w[:, None]).T @ U2


# ---------------------------------------------------------------- S2 Hankel-Asymptotik
ks_big, a_big, b_big = widths(400)
ratio = a_big * hb / (t * ks_big)
pr.check("S2.1", "Hankel-Asymptotik: hbar*a_k/(t*k) -> 1 fuer grosse k (adiabaratischer Grundzustand)",
         abs(ratio[-1] - 1) < 1e-4 and abs(ratio[-50] - 1) < 1e-3, (ratio[-50], ratio[-1]))
pr.check("S2.2", "Hankel-Asymptotik: b_k -> hbar/(2*t), also 2*hbar*b_k -> 1",
         abs(2 * hb * b_big[-1] - 1) < 1e-3 and abs(2 * hb * b_big[-50] - 1) < 1e-2,
         (2 * hb * b_big[-50], 2 * hb * b_big[-1]))
pr.check("S2.3", "Hankel-Asymptotik: a_k - t*k/hbar -> 0 (Differenz schwindet)",
         abs(a_big[-1] - t * ks_big[-1] / hb) < 1e-3 and abs(a_big[-50] - t * ks_big[-50] / hb) < 5e-3,
         (a_big[-50] - t * ks_big[-50] / hb, a_big[-1] - t * ks_big[-1] / hb))


# ---------------------------------------------------------------- S3 punktbweise B5 (theta = 0.3)
th0 = np.array([0.3])
pw = {}
for K in (16, 32, 64, 128):
    e, ep, aa, bb = mode_matrices(K, th0)
    upi = -hb * bb * e
    uqp = ep
    uF = aa * e
    uFp = aa * ep
    uG = (aa ** 2) * e
    S = np.diag(1.0 / (2 * aa))
    M_ohne = np.outer(upi[0], upi[0]) / (2 * t) + (t / 2) * np.outer(uqp[0], uqp[0])
    M_mit = M_ohne - (hb ** 2 / (2 * t)) * np.outer(uF[0], uF[0])
    MD = np.outer(uqp[0], uG[0]) + np.outer(uF[0], uFp[0])
    M_D = kap * hb ** 2 / t * (MD + MD.T) / 2
    pw[K] = dict(ohne=rms_quad(M_ohne, S), mit=rms_quad(M_mit, S), D=rms_quad(M_D, S))

pr.check("S3.1", "punktbweise RMS E_B ohne Q waechst wie K^2 (B5: 15.3, 59.4, 234, 929)",
         all(abs(pw[K]["ohne"] - v) / v < 0.02 for K, v in [(16, 15.3), (32, 59.4), (64, 234), (128, 929)]),
         [round(pw[K]["ohne"], 3) for K in (16, 32, 64, 128)])
pr.check("S3.2", "punktbweise RMS E_B mit Q waechst wie K^2 (B5: 21.6, 84, 331, 1314)",
         all(abs(pw[K]["mit"] - v) / v < 0.02 for K, v in [(16, 21.6), (32, 84), (64, 331), (128, 1314)]),
         [round(pw[K]["mit"], 3) for K in (16, 32, 64, 128)])
pr.check("S3.3", "punktbweise RMS Defekt D waechst wie K^3 (B5: 491, 3754, 29350, 232100)",
         all(abs(pw[K]["D"] - v) / v < 0.02 for K, v in [(16, 491), (32, 3754), (64, 29350), (128, 232100)]),
         [round(pw[K]["D"], 1) for K in (16, 32, 64, 128)])


# ---------------------------------------------------------------- geglaettete Testfunktionen
N = 2048
grid = np.linspace(0, 2 * np.pi, N, endpoint=False)
dth = 2 * np.pi / N


def norm_g(g):
    return g / (g.sum() * dth)


g_analyt = norm_g(np.exp(2 * np.cos(grid - 1.0)))
buckel2 = np.clip(1 - ((grid - np.pi) / 1.0) ** 2, 0, None) ** 2
buckel4 = np.clip(1 - ((grid - np.pi) / 1.0) ** 2, 0, None) ** 4
g_c1 = norm_g(buckel2)
g_c3 = norm_g(buckel4)


def smoothed_rms(K, g, tt_=1.0, hb_=1.0, halbe_breite=False, q_sign=-1.0):
    """RMS der geglaetteten Groessen int g E_ohneQ, int g E_mitQ, int g D."""
    e, ep, aa, bb = mode_matrices(K, grid, tt_, hb_, halbe_breite)
    upi = -hb_ * bb * e
    uqp = ep
    uF = aa * e
    uFp = aa * ep
    uG = (aa ** 2) * e
    S = np.diag(1.0 / (2 * aa))
    w = g * dth
    M_ohne = gram_w(upi, w) / (2 * tt_) + (tt_ / 2) * gram_w(uqp, w)
    M_mit = M_ohne + q_sign * (hb_ ** 2 / (2 * tt_)) * gram_w(uF, w)
    MD = gram2_w(uqp, uG, w) + gram2_w(uF, uFp, w)
    M_D = kap * hb_ ** 2 / tt_ * (MD + MD.T) / 2
    return rms_quad(M_ohne, S), rms_quad(M_mit, S), rms_quad(M_D, S)


def scan(g, **kw):
    out = {}
    for K in (16, 32, 64, 128, 256):
        out[K] = smoothed_rms(K, g, **kw)
    return out


c3 = scan(g_c3)
c1 = scan(g_c1)
an = scan(g_analyt)


def converged(vals, idx, tol=0.02):
    v = [vals[K][idx] for K in (128, 256)]
    return abs(v[1] - v[0]) <= tol * abs(v[1]) + 1e-12


def converged_scalar(vals, tol=0.02):
    v = [vals[K] for K in (128, 256)]
    return abs(v[1] - v[0]) <= tol * abs(v[1]) + 1e-12


def diverges(vals, idx):
    v = [vals[K][idx] for K in (16, 32, 64, 128, 256)]
    return v[-1] > 4 * v[0]


# ---------------------------------------------------------------- S4 geglaettet C3 (n^-5)
pr.check("S4.1", "C3-Buckel: int g E_B mit Q konvergiert gegen 0.40669 (B5)",
         converged(c3, 1) and abs(c3[256][1] - 0.40669) < 2e-3, c3[256][1])
pr.check("S4.2", "C3-Buckel: int g D konvergiert gegen 1.8618 (B5)",
         converged(c3, 2) and abs(c3[256][2] - 1.8618) < 2e-3, c3[256][2])
pr.check("S4.3", "C3-Buckel: int g E_B ohne Q divergiert (~K^{3/2}, B5: 6.76 -> 448)",
         diverges(c3, 0) and c3[16][0] < 8 and c3[256][0] > 300, (c3[16][0], c3[256][0]))

# ---------------------------------------------------------------- S5 geglaettet C1 (n^-3)
pr.check("S5.1", "C1-Buckel: int g E_B mit Q konvergiert gegen 0.2452 (B5)",
         converged(c1, 1) and abs(c1[256][1] - 0.2452) < 2e-3, c1[256][1])
pr.check("S5.2", "C1-Buckel: int g D divergiert logarithmisch (B5: 1.18 -> 1.64)",
         (not converged(c1, 2)) and c1[16][2] < 1.3 and c1[256][2] > 1.5 and c1[256][2] < 4 * c1[16][2],
         (c1[16][2], c1[256][2]))

# ---------------------------------------------------------------- S6 analytische Testfunktion
pr.check("S6.1", "analytische Testfunktion: int g E_B mit Q und int g D konvergieren",
         converged(an, 1) and converged(an, 2), (an[256][1], an[256][2]))


# ---------------------------------------------------------------- S7 Lapse-Quelle int g (Q - Qtilde)
def lapse_quelle_rms(K, g):
    """RMS von int g Q, int g Qtilde, int g (Q - Qtilde) (C3-Buckel)."""
    e, ep, aa, bb = mode_matrices(K, grid)
    uF = aa * e
    uG = (aa ** 2) * e
    uqp = ep
    S = np.diag(1.0 / (2 * aa))
    w = g * dth
    gbar = g.mean()
    # periodische Stammfunktion Gamma von g - gbar
    gh = np.fft.fft(g - gbar)
    kf = np.fft.fftfreq(N, d=1.0 / N)
    gh[1:] = gh[1:] / (1j * kf[1:])
    gh[0] = 0
    Gam = np.real(np.fft.ifft(gh))
    MQ = -(hb ** 2 / (2 * t)) * gram_w(uF, w)
    MQm = -(hb ** 2 / (2 * t)) * gbar * gram_w(uF, np.ones(N)) * dth
    Mqg = gram2_w(uqp, uG, Gam * dth)
    Mqg = (Mqg + Mqg.T) / 2
    M_Qt = MQm - (hb ** 2 / t) * Mqg
    return rms_quad(MQ, S), rms_quad(M_Qt, S), rms_quad(MQ - M_Qt, S)


lq = {K: lapse_quelle_rms(K, g_c3) for K in (16, 32, 64, 128, 256)}
pr.check("S7.1", "Lapse-Quelle: int g Q und int g Qtilde divergieren einzeln (B5)",
         lq[256][0] > 4 * lq[16][0] and lq[256][1] > 4 * lq[16][1], (lq[16][0], lq[256][0]))
pr.check("S7.2", "Lapse-Quelle: int g (Q - Qtilde) konvergiert gegen 0.4402 (B5, Quelle von ell)",
         converged({K: (0, 0, lq[K][2]) for K in lq}, 2) and abs(lq[256][2] - 0.4402) < 5e-3, lq[256][2])


# ---------------------------------------------------------------- Gegenproben (Divergenz)
ohneQ = {K: smoothed_rms(K, g_c3, q_sign=0.0)[0] for K in (16, 32, 64, 128, 256)}
falschQ = {K: smoothed_rms(K, g_c3, q_sign=+1.0)[1] for K in (16, 32, 64, 128, 256)}
halbe = {K: smoothed_rms(K, g_c3, halbe_breite=True)[1] for K in (16, 32, 64, 128, 256)}


pr.mutation("M1", "ohne Q: int g E_B ist nicht endlich (Divergenz)", converged_scalar(ohneQ))
pr.mutation("M2", "falsches Vorzeichen von Q: int g E_B ist nicht endlich (Divergenz)", converged_scalar(falschQ))
pr.mutation("M3", "Breite t*k/(2*hbar) statt adiabaratischer Breite: int g E_B mit Q ist nicht endlich", converged_scalar(halbe))

pr.finish()
