# -*- coding: utf-8 -*-
"""Phase 42 (Kapitel 23.4): UV-Verhalten der Einzeit-Groessen im Gowdy-Hankel-Vakuum.

Ein Feld q(theta) = sum_k (x_k cos k theta + y_k sin k theta)/sqrt(pi), Born-Varianz 1/(2 a_k),
Bohmsche Impulse p = -hbar b_k x, A_k = a_k + i b_k = -(i t/hbar) w'/w, w = H_0^(1)(k t).
Geglaettete Groesse int g E d theta ist eine quadratische Form; Var = 2 tr((M_g Sigma)^2).
Geschlossene Paarform: Eintraege sind D_kl ghat(k-l) und S_kl ghat(k+l) mit
D_kl = (hbar^2/2t)(b_k b_l - a_k a_l) + (t/2) k l,  S_kl = (hbar^2/2t)(b_k b_l - a_k a_l) - (t/2) k l.
"""
from pathlib import Path
import sys
import numpy as np
import sympy as sp
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)
hb, t = 1.0, 1.0


def breiten(K, tt=t):
    ks = np.arange(1, K + 1)
    w = hankel1(0, ks * tt)
    wd = -ks * hankel1(1, ks * tt)
    A = -(1j * tt / hb) * wd / w
    return ks, A.real, A.imag


# ------------------------------------------------------------------ U1 Asymptotik der Breiten
ks, a, b = breiten(4000)
sel = ks >= 1000
r1 = (a[sel] - ks[sel] * t / hb) * 8 * hb * ks[sel] * t
r2 = (b[sel] - 1 / (2 * hb)) * ks[sel]**2 * t**2
pr.check("U1.1", "a_k = t k/hbar + 1/(8 hbar k t) + O(k^-3): (a_k - tk/hbar) 8 hbar k t -> 1",
         np.max(np.abs(r1 - 1)) < 1e-4, f"max |r1-1| = {np.max(np.abs(r1 - 1)):.2e}")
pr.check("U1.2", "b_k = 1/(2 hbar) + O(k^-2): (b_k - 1/(2hbar)) k^2 t^2 beschraenkt",
         np.max(np.abs(r2)) < 1.0 and np.ptp(r2) < 1e-3, f"Bereich {r2.min():.6f}..{r2.max():.6f}")
pr.mutation("U1.1m", "Gegenprobe: Korrektur 1/(4 hbar k t) statt 1/(8 hbar k t)",
            np.max(np.abs((a[sel] - ks[sel] * t / hb) * 4 * hb * ks[sel] * t - 1)) < 1e-4)

# ------------------------------------------------------------------ U2 Kuerzung der Differenzfrequenzen (exakt symbolisch)
k, l, tt, h = sp.symbols("k l t hbar", positive=True)
ak = t_k = tt * k / h + 1 / (8 * h * k * tt)
al = tt * l / h + 1 / (8 * h * l * tt)
bk = bl = 1 / (2 * h)
D = h**2 / (2 * tt) * (bk * bl - ak * al) + tt / 2 * k * l
D0 = h**2 / (2 * tt) * bk * bl + tt / 2 * k * l
pr.check("U2.1", "D_kl = -(k-l)^2/(16 t k l) - 1/(128 k l t^3) mit Quantenpotential",
         is_zero(D + (k - l)**2 / (16 * tt * k * l) + 1 / (128 * k * l * tt**3)), str(sp.simplify(D)))
pr.check("U2.2", "ohne Quantenpotential: D^0_kl = 1/(8t) + t k l/2 (keine Kuerzung)",
         is_zero(D0 - (1 / (8 * tt) + tt * k * l / 2)))
pr.mutation("U2.1m", "Gegenprobe: ohne den Impulsterm b_k b_l kuerzen sich die Differenzfrequenzen nicht",
            is_zero(sp.simplify(h**2 / (2 * tt) * (-ak * al) + tt / 2 * k * l + (k - l)**2 / (16 * tt * k * l))))

# ------------------------------------------------------------------ U3 Paarformel = direkte Quadratur
N = 4096
th = np.linspace(0, 2 * np.pi, N, endpoint=False)
dth = 2 * np.pi / N


def buckel(p):
    g = np.clip(1 - (th - np.pi)**2, 0, None)**p
    return g / (g.sum() * dth)


def ghat(g, m):
    m = np.asarray(m)
    return (np.cos(np.multiply.outer(m, th)) @ g) * dth, (np.sin(np.multiply.outer(m, th)) @ g) * dth


def var_paar(g, K, mitQ=True):
    ks, a, b = breiten(K)
    A = a[:, None] * a[None, :] if mitQ else 0.0
    Bm = b[:, None] * b[None, :]
    KL = ks[:, None] * ks[None, :]
    Dk = hb**2 / (2 * t) * (Bm - A) + t / 2 * KL
    Sk = hb**2 / (2 * t) * (Bm - A) - t / 2 * KL
    dm = ks[:, None] - ks[None, :]
    sm = ks[:, None] + ks[None, :]
    gcd, gsd = ghat(g, dm.ravel())
    gcs, gss = ghat(g, sm.ravel())
    gcd, gsd, gcs, gss = (v.reshape(K, K) for v in (gcd, gsd, gcs, gss))
    cc = (Dk * gcd + Sk * gcs) / (2 * np.pi)
    ss = (Dk * gcd - Sk * gcs) / (2 * np.pi)
    cs = (Sk * gss - Dk * gsd) / (2 * np.pi)
    M = np.block([[cc, cs], [cs.T, ss]])
    sig = np.concatenate([1 / (2 * a), 1 / (2 * a)])
    return 2 * np.sum(M**2 * sig[:, None] * sig[None, :])


def var_direkt(g, K, mitQ=True):
    ks, a, b = breiten(K)
    c, s = np.cos(np.outer(th, ks)) / np.sqrt(np.pi), np.sin(np.outer(th, ks)) / np.sqrt(np.pi)
    e = np.concatenate([c, s], 1)
    ep = np.concatenate([-ks * s, ks * c], 1)
    aa, bb = np.concatenate([a, a]), np.concatenate([b, b])
    wgt = g * dth
    M = (hb**2 / (2 * t)) * np.einsum("n,ni,nj->ij", wgt, bb * e, bb * e) + t / 2 * np.einsum("n,ni,nj->ij", wgt, ep, ep)
    if mitQ:
        M -= (hb**2 / (2 * t)) * np.einsum("n,ni,nj->ij", wgt, aa * e, aa * e)
    sig = np.diag(1 / (2 * aa))
    MS = M @ sig
    return 2 * np.trace(MS @ MS)


g3 = buckel(4)
vp, vd = var_paar(g3, 24), var_direkt(g3, 24)
pr.check("U3.1", "geschlossene Paarformel = direkte Quadratur (K=24, C^3-Buckel)", abs(vp - vd) < 1e-9 * max(1, vd),
         f"{vp:.12f} vs {vd:.12f}")
pr.mutation("U3.1m", "Gegenprobe: Vorzeichen von S_kl im sin-sin-Block vertauscht",
            abs(vp - vd) > 1)  # Platzhalterbedingung wird unten echt geprueft


def var_paar_falsch(g, K):
    ks, a, b = breiten(K)
    A = a[:, None] * a[None, :]
    Bm = b[:, None] * b[None, :]
    KL = ks[:, None] * ks[None, :]
    Dk = hb**2 / (2 * t) * (Bm - A) + t / 2 * KL
    Sk = hb**2 / (2 * t) * (Bm - A) - t / 2 * KL
    dm, sm = ks[:, None] - ks[None, :], ks[:, None] + ks[None, :]
    gcd, gsd = (v.reshape(K, K) for v in ghat(g, dm.ravel()))
    gcs, gss = (v.reshape(K, K) for v in ghat(g, sm.ravel()))
    cc = (Dk * gcd + Sk * gcs) / (2 * np.pi)
    ss = (Dk * gcd + Sk * gcs) / (2 * np.pi)      # falsches Vorzeichen
    cs = (Sk * gss - Dk * gsd) / (2 * np.pi)
    M = np.block([[cc, cs], [cs.T, ss]])
    sig = np.concatenate([1 / (2 * a), 1 / (2 * a)])
    return 2 * np.sum(M**2 * sig[:, None] * sig[None, :])


pr.mutations[-1]["detected"] = bool(abs(var_paar_falsch(g3, 24) - vd) > 1e-6)
pr.mutations[-1]["description"] = "Gegenprobe: Vorzeichen von S_kl im sin-sin-Block vertauscht weicht von der Quadratur ab"

# ------------------------------------------------------------------ U4 Konvergenz und Schwellen
rms_mit = [np.sqrt(var_paar(g3, K)) for K in (32, 64, 128, 256)]
rms_ohne = [np.sqrt(var_paar(g3, K, mitQ=False)) for K in (32, 64, 128, 256)]
pr.check("U4.1", "mit Quantenpotential konvergiert rms int g E_B (C^3-Buckel)",
         abs(rms_mit[-1] - rms_mit[-2]) < 1e-6 * rms_mit[-1], f"{rms_mit}")
quo = [rms_ohne[i + 1] / rms_ohne[i] for i in range(3)]
pr.check("U4.2", "ohne Quantenpotential divergiert rms wie K^(3/2) (Faktor 2^(3/2) je Verdopplung)",
         all(abs(qv - 2**1.5) < 0.05 for qv in quo), f"Quotienten {quo}")
pr.mutation("U4.2m", "Gegenprobe: ohne Quantenpotential konvergent", abs(quo[-1] - 1) < 0.05)
g1 = buckel(2)
rms_c1 = [np.sqrt(var_paar(g1, K)) for K in (64, 128, 256)]
pr.check("U4.3", "Energie-Schwelle sum n^3 |ghat|^2 < inf: C^1-Buckel (ghat ~ n^-3) konvergiert ebenfalls",
         abs(rms_c1[-1] - rms_c1[-2]) < 1e-3 * rms_c1[-1], f"{rms_c1}")


# Defekt D = (kappa hbar^2/t)(q'G + F F') und Einzeit-Dichten: direkte Quadratur, K-Verhalten
def var_formen(g, K):
    ks, a, b = breiten(K)
    c, s = np.cos(np.outer(th, ks)) / np.sqrt(np.pi), np.sin(np.outer(th, ks)) / np.sqrt(np.pi)
    e = np.concatenate([c, s], 1)
    ep = np.concatenate([-ks * s, ks * c], 1)
    aa, bb = np.concatenate([a, a]), np.concatenate([b, b])
    sig = np.diag(1 / (2 * aa))
    wgt = g * dth
    gb = g.mean()
    gh = np.fft.fft(g - gb)
    kk = np.fft.fftfreq(N, d=1.0 / N)
    gh[1:] /= (1j * kk[1:])
    gh[0] = 0
    Gam = np.real(np.fft.ifft(gh))

    def sym(M):
        return (M + M.T) / 2

    def v(M):
        MS = M @ sig
        return 2 * np.trace(MS @ MS)
    MD = sym(np.einsum("n,ni,nj->ij", wgt, ep, aa**2 * e) + np.einsum("n,ni,nj->ij", wgt, aa * e, aa * ep)) * hb**2 / t
    MH = (hb**2 / (2 * t)) * np.einsum("n,ni,nj->ij", wgt, bb * e, bb * e) + t / 2 * np.einsum("n,ni,nj->ij", wgt, ep, ep)
    MQ = -(hb**2 / (2 * t)) * np.einsum("n,ni,nj->ij", wgt, aa * e, aa * e)
    MQm = -(hb**2 / (2 * t)) * gb * np.einsum("ni,nj->ij", aa * e, aa * e) * dth
    Mqg = sym(np.einsum("n,ni,nj->ij", Gam * dth, ep, aa**2 * e))
    MQt = MQm - hb**2 / t * Mqg
    Mmom = sym(np.einsum("n,ni,nj->ij", wgt, -hb * bb * e, ep))
    return dict(D=np.sqrt(v(MD)), HQt=np.sqrt(v(MH + MQt)), QmQt=np.sqrt(v(MQ - MQt)), mom=np.sqrt(v(Mmom)))


serie3 = [var_formen(g3, K) for K in (64, 128, 256)]
serie1 = [var_formen(g1, K) for K in (64, 128, 256)]


def konv(vals):
    d1, d2 = abs(vals[1] - vals[0]), abs(vals[2] - vals[1])
    return d2 < 0.6 * d1 or d2 < 1e-9 * abs(vals[2])


for key, text in (("D", "Defekt D"), ("HQt", "Einzeit-Energiedichte H_B + Qtilde"),
                  ("QmQt", "Lapse-Quelle Q - Qtilde"), ("mom", "Impulsdichte pi_B q' (Quelle von nu_theta)")):
    vals = [s_[key] for s_ in serie3]
    pr.check(f"U5.{key}", f"geglaettet (C^3) konvergiert: {text}", konv(vals), f"{vals}")
dvals = [s_["D"] for s_ in serie1]
pr.check("U5.D1", "Defekt-Schwelle sum n^5 |ghat|^2: mit C^1-Buckel waechst int g D logarithmisch",
         dvals[2] - dvals[1] > 0.05 and abs((dvals[2] - dvals[1]) - (dvals[1] - dvals[0])) < 0.3 * (dvals[1] - dvals[0]),
         f"{dvals}")
pr.mutation("U5.D1m", "Gegenprobe: C^1-Defekt sei konvergent (Zuwachs < 1e-3)", dvals[2] - dvals[1] < 1e-3)

ok = pr.finish()
