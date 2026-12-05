"""Eichtest fuer die Segmentstrom-Normierung (handgemachte antisymmetrische Uebertragung).

sigma(x,y) = a(x)b(y) - a(y)b(x)  =>  Int sigma(x,y) dy = a(x) B - b(x) A,
mit A = Int a, B = Int b. Gesucht ist die Normierung von
J(z) = c * Int Int sigma(x,y)(x-y) Int_0^1 delta(z-x-t(y-x)) dt dx dy,
die die schwache Kontinuitaet -Int J phi' = Int (a B - b A) phi erfuellt.

VERWORFEN (29.11.2026, zu 19.20). Die Delta-Verteilung der Segmentverteilung
wurde auf naechste Zellen mit Lineargewicht aufgestreut und dabei falsch
normiert; der Eichtest lieferte deshalb keine gueltige Normierung von J. Die
korrekte 1D-Reduktion Int_0^1 delta(z-x-t(y-x)) dt = 1/|y-x| fuer z zwischen
x und y fuehrt direkt auf die Schnittform; geprueft wird das in
work/phase3_strom_segment.py. Datei bleibt als Protokoll des Pruefwegs.
"""
import numpy as np

L = 9.0


def smp(t):
    t = np.asarray(t, float)
    o = np.zeros_like(t)
    m = (t > 0) & (t < 1)
    u = t[m]
    e = np.exp(-1 / u)
    f = np.exp(-1 / (1 - u))
    o[m] = e / (e + f)
    o[t >= 1] = 1
    return o


def deposit(x, sigma, factor, nt=32):
    N = len(x)
    dx = x[1] - x[0]
    J = np.zeros(N)
    dt = 1.0 / nt
    X = x[:, None]
    Y = x[None, :]
    wgt = 0.5 * sigma * (X - Y) * factor * dt
    for k in range(nt):
        t = (k + 0.5) * dt
        pos = X + t * (Y - X)
        idx = np.floor((pos + L) / dx).astype(np.int64)
        frac = (pos + L) / dx - idx
        m = (idx >= 0) & (idx < N - 1)
        ii, ff, vv = idx[m], frac[m], wgt[m]
        np.add.at(J, ii, vv * (1.0 - ff))
        np.add.at(J, ii + 1, vv * ff)
    return J


for N in (301, 601, 1201):
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    a = np.exp(-((x + 0.7) ** 2) / 0.5)
    b = np.exp(-((x - 0.9) ** 2) / 0.6)
    sigma = a[:, None] * b[None, :] - a[None, :] * b[:, None]
    A = np.sum(a) * dx
    B = np.sum(b) * dx
    drho = a * B - b * A
    phi = smp((2.6 - np.abs(x)) / 0.7)
    target = np.sum(drho * phi) * dx
    print(f"N={N} dx={dx:.5f} target Int drho phi = {target:.9f}")
    for factor, name in ((1.0, "1"), (dx, "dx"), (1.0 / dx, "1/dx")):
        J = deposit(x, sigma, factor)
        dphi = np.gradient(phi, dx)
        C = -np.sum(J * dphi) * dx
        strong = np.gradient(J, dx)
        err_s = np.max(np.abs(strong + drho)[np.abs(x) < 2.0])
        err_t = np.max(np.abs(J)[np.abs(x) < 2.0])
        print(f"   Faktor {name:>4}: -Int J phi' = {C:.9f}  rel Diff = {abs(C-target)/abs(target):.3e}"
              f"   max|J'+drho| inner = {err_s:.3e}   max|J| inner = {err_t:.3e}")
