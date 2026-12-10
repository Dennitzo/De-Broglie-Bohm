# -*- coding: utf-8 -*-
"""Phase 44 (Kapitel 23.8): Naehe der Singularitaet t -> 0: das Quantenpotential wird ultralokal.

Breite Re A_k = (2/pi)/(hbar |H_0^(1)(k t)|^2) (Wronski), fuer k t -> 0
|H_0^(1)(z)|^2 = 1 + (4/pi^2)(ln(z/2) + gamma)^2 + O(z^2 ln z), also a_k ~ pi/(2 hbar L_k^2), L_k = ln(kt/2)+gamma.
Folgerung: a_K/a_1 - 1 ~ 2 ln K/|L_1|, der nichtlokale Anteil des Defekts faellt wie 1/|ln t|.
"""
from pathlib import Path
import sys
import numpy as np
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung  # noqa: E402

pr = Pruefung(Path(__file__).stem)
hb, EG = 1.0, 0.5772156649015329


def breiten(K, t):
    ks = np.arange(1, K + 1)
    w = hankel1(0, ks * t)
    wd = -ks * hankel1(1, ks * t)
    A = -(1j * t / hb) * wd / w
    return ks, A.real, w


# W1 Wronski-Darstellung der Breite
dev = []
for t in (1e-12, 1e-6, 1e-2, 1.0):
    ks, a, w = breiten(16, t)
    dev.append(np.max(np.abs(a * hb * np.abs(w)**2 / (2 / np.pi) - 1)))
pr.check("W1.1", "Re A_k = (2/pi)/(hbar |w_k|^2) (Wronski-Konstante 2/pi)", max(dev) < 1e-10, f"{dev}")

# W2 kleine Argumente
rel = []
for z in (1e-2, 1e-4, 1e-8):
    exakt = abs(hankel1(0, z))**2
    nah = 1 + (4 / np.pi**2) * (np.log(z / 2) + EG)**2
    rel.append(abs(exakt / nah - 1))
pr.check("W2.1", "|H_0(z)|^2 = 1 + (4/pi^2)(ln(z/2)+gamma)^2 + O(z^2 ln z) fuer z -> 0",
         rel[0] < 1e-3 and rel[2] < rel[1] < rel[0], f"{rel}")
pr.mutation("W2.1m", "Gegenprobe: Faktor 2/pi^2 statt 4/pi^2",
            abs(abs(hankel1(0, 1e-8))**2 / (1 + (2 / np.pi**2) * (np.log(5e-9) + EG)**2) - 1) < 1e-3)

# W3 Verhaeltnis der Breiten
K = 16
quo = []
for t in (1e-8, 1e-16, 1e-32, 1e-64):
    ks, a, _ = breiten(K, t)
    L1 = abs(np.log(t / 2) + EG)
    quo.append((a[-1] / a[0] - 1) * L1 / (2 * np.log(K)))
pr.check("W3.1", "(a_K/a_1 - 1) |L_1| / (2 ln K) -> 1 fuer t -> 0 (logarithmisch)",
         abs(quo[-1] - 1) < 0.1 and abs(quo[-1] - 1) < abs(quo[0] - 1), f"{quo}")


# W4 nichtlokaler Anteil des Defekts
def anteil(K, t):
    ks, a, _ = breiten(K, t)
    abar = K / np.sum(1 / a)
    th = np.array([0.3])
    c, s = np.cos(np.outer(th, ks)) / np.sqrt(np.pi), np.sin(np.outer(th, ks)) / np.sqrt(np.pi)
    e = np.concatenate([c, s], 1)[0]
    ep = np.concatenate([-ks * s, ks * c], 1)[0]
    aa = np.concatenate([a, a])
    S = np.diag(1 / (2 * aa))

    def Dform(av):
        M = np.outer(ep, av**2 * e) + np.outer(av * e, av * ep)
        return (M + M.T) / 2

    def var(M):
        return 2 * np.trace((M @ S) @ (M @ S))
    return np.sqrt(var(Dform(aa) - Dform(np.full_like(aa, abar))) / var(Dform(aa)))


reihe = [(t, anteil(16, t)) for t in (1e-8, 1e-16, 1e-32, 1e-64)]
prod = [v * abs(np.log(t)) for t, v in reihe]
pr.check("W4.1", "nichtlokaler Anteil des Defekts mal |ln t| ist annaehernd konstant (Abfall wie 1/|ln t|)",
         max(prod) / min(prod) < 1.1 and reihe[-1][1] < 0.02, f"Anteile {[round(v, 4) for _, v in reihe]}, Produkte {[round(p, 3) for p in prod]}")
pot = [np.log(reihe[i + 1][1] / reihe[i][1]) / np.log(reihe[i + 1][0] / reihe[i][0]) for i in range(3)]
pr.mutation("W4.1m", "Gegenprobe: Potenzgesetz t^alpha mit alpha > 0.05 (zu schneller Abfall)",
            min(pot) > 0.05)

ok = pr.finish()
