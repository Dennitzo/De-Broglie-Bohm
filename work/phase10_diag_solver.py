"""Schnelle Float-Diagnose zur Zeitdiskretisierung der effektiven Gleichung.

Frage: woher stammt der nicht fallende Abstand zweier Crank-Nicolson-Loesungen,
und erhaelt das Schema mit konsistenter Randbehandlung (Dirichlet-Geistwert 0)
die erwartete zweite Ordnung? Ausgegeben werden Normdrift, Ort der groessten
Abweichung, Ordnungen getrennt fuer Paketbereich und Tragerbahn sowie die
Skalierung der Abweichung gefuehrte Bahn / klassische Bahn mit hbar.
"""
import math
import time

import sympy as sp

T0 = time.time()
B00 = -9.0 / 8.0
BE = 1.0


def A_f(x, hb):
    return hb * hb * BE / 2.0 * math.exp(-3.0 * x)


def V_f(x, hb, mm):
    return A_f(x, hb) * B00 + hb * mm / 2.0


def mu_f(x):
    return math.exp(3.0 * x) / BE


def thomas(lo, d, up, b):
    N = len(d)
    dd = d[:]
    bb = b[:]
    for i in range(1, N):
        m = lo[i] / dd[i - 1]
        dd[i] -= m * up[i - 1]
        bb[i] -= m * bb[i - 1]
    y = [0j] * N
    y[N - 1] = bb[N - 1] / dd[N - 1]
    for i in range(N - 2, -1, -1):
        y[i] = (bb[i] - up[i] * y[i + 1]) / dd[i]
    return y


def evolution(hb, mm, nmin, nmax, N, dt, schritte, n0, p0, sig, bahn=True):
    h = (nmax - nmin) / (N + 1)
    grid = [nmin + h * (i + 1) for i in range(N)]
    inv_h2 = 1.0 / (h * h)
    Af = [A_f(x, hb) for x in grid]
    Vf = [V_f(x, hb, mm) for x in grid]
    psi = [complex(math.cos(p0 * (x - n0)), math.sin(p0 * (x - n0)))
           * math.exp(-((x - n0) ** 2) / (2.0 * sig * sig)) for x in grid]

    def gnorm(v):
        return math.fsum([mu_f(x) * abs(z) ** 2 for x, z in zip(grid, v)])

    start = gnorm(psi)
    drift = 0.0
    x_akt = n0
    v_prev = None
    spur = [(0.0, n0)]
    d = [0.0] * N
    lo = [0j] * N
    up = [0j] * N
    for s in range(schritte):
        re = [0j] * N
        for i in range(N):
            lap = ((psi[i - 1] if i else 0.0) - 2.0 * psi[i]
                   + (psi[i + 1] if i < N - 1 else 0.0)) * inv_h2
            re[i] = psi[i] + 0.5j * dt * (Af[i] * lap + Vf[i] * psi[i])
        for i in range(N):
            d[i] = 1.0 - 0.5j * dt * (-2.0 * Af[i] * inv_h2 + Vf[i])
            if i:
                lo[i] = -0.5j * dt * Af[i] * inv_h2
            if i < N - 1:
                up[i] = -0.5j * dt * Af[i] * inv_h2
        psi = thomas(lo, d, up, re)
        drift = max(drift, abs(gnorm(psi) - start) / start)
        if bahn:
            i0 = min(max(int((x_akt - grid[0]) * inv_h2 * h) if False else
                         math.floor((x_akt - grid[0]) / h), 0), N - 1)
            v_now = feld(psi, grid, hb)[i0]
            x_akt = x_akt + (dt * v_now if v_prev is None else 0.5 * dt * (v_prev + v_now))
            v_prev = v_now
            spur.append(((s + 1) * dt, x_akt))
    return psi, grid, h, drift, spur


def feld(psi, grid, hb):
    """Fuehrungsgeschwindigkeit G^{nn} d_n S mit zentralen Differenzen."""
    N = len(grid)
    h = grid[1] - grid[0]
    out = [0.0] * N
    for i in range(1, N - 1):
        if abs(psi[i]) > 1e-300:
            q = (psi[i + 1] - psi[i - 1]) / (2.0 * h) / psi[i]
            out[i] = -BE * math.exp(-3.0 * grid[i]) * q.imag
    return out


def klassisch(hb, mm, n0, P0, dt, schritte, nmin, nmax):
    nn, PP = n0, P0
    out = [(0.0, nn)]
    for s in range(schritte):
        def f(nn, PP):
            e3 = math.exp(-3.0 * nn)
            dn = -BE * e3 * PP
            dP = -(1.5 * BE * e3 * PP * PP + (-3.0 * A_f(nn, hb) * B00))
            return dn, dP
        k1n, k1P = f(nn, PP)
        k2n, k2P = f(nn + 0.5 * dt * k1n, PP + 0.5 * dt * k1P)
        k3n, k3P = f(nn + 0.5 * dt * k2n, PP + 0.5 * dt * k2P)
        k4n, k4P = f(nn + dt * k3n, PP + dt * k3P)
        nn += dt / 6.0 * (k1n + 2 * k2n + 2 * k3n + k4n)
        PP += dt / 6.0 * (k1P + 2 * k2P + 2 * k3P + k4P)
        out.append(((s + 1) * dt, nn))
    return out


HB = 1.0
MM = 0.8
N0, P0, SIG = -0.5, -1.5, 0.25

print("=== (a) Normdrift und Ort der Abweichung, Domain [-1.2, 1.6], N=400 ===")
res = {}
for dt in (8e-4, 4e-4, 2e-4, 1e-4, 5e-5):
    psi, grid, h, dr, spur = evolution(HB, MM, -1.2, 1.6, 400, dt, int(0.16 / dt), N0, P0, SIG)
    res[dt] = (psi, spur)
    print("  dt=%.1e  Normdrift=%.3e  max|psi|=%.4e  Bahnende=%.6f"
          % (dt, dr, max(abs(z) for z in psi), spur[-1][1]))

print("\n=== (b) Abstaende, global und im Paketbereich |n-n0|<=0.8 ===")
for da, db in ((8e-4, 4e-4), (4e-4, 2e-4), (2e-4, 1e-4), (1e-4, 5e-5)):
    pa = res[da][0]
    pb = res[db][0]
    grid = None
    g = [-1.2 + (1.6 + 1.2) / 401 * (i + 1) for i in range(400)]
    dif = [abs(a - b) for a, b in zip(pa, pb)]
    iworst = max(range(400), key=lambda i: dif[i])
    paket = max(d if abs(x - N0) <= 0.8 else 0.0 for x, d in zip(g, dif))
    skala = max(abs(z) for z in pa)
    print("  %7.1e vs %7.1e : global %.3e (Ort n=%.4f, |psi|=%.3e), Paket %.3e, relativ %.3e"
          % (da, db, max(dif), g[iworst], abs(pa[iworst]), paket, paket / skala))

print("\n=== (c) Ordnung der Tragerbahn (gefuehrt) gegen dt ===")
for da, db in ((8e-4, 4e-4), (4e-4, 2e-4), (2e-4, 1e-4)):
    sa = res[da][1]
    sb = res[db][1]
    dmax = max(abs(a[1] - b[1]) for a, b in zip(sa, sb))
    print("  %7.1e vs %7.1e : max |Delta n(T)| = %.3e" % (da, db, dmax))

print("\n=== (d) Skalierung gefuehrt - klassisch mit hbar ===")
for hb in (0.8, 0.4, 0.2, 0.1):
    psi, grid, h, dr, spur = evolution(hb, MM, -1.2, 1.6, 400, 2e-4, int(0.16 / 2e-4),
                                       N0, P0, SIG)
    kl = klassisch(hb, MM, N0, P0, 2e-4, int(0.16 / 2e-4), -1.2, 1.6)
    dmax = max(abs(a[1] - b[1]) for a, b in zip(spur, kl))
    print("  hbar=%.2f : gefuehrtes Bahnende %.6f, klassisches %.6f, max Abweichung %.3e, "
          "Normdrift %.3e" % (hb, spur[-1][1], kl[-1][1], dmax, dr))

print("\n=== (e) Vergleiche Domain [-1.2,1.6] N=800 Referenz gegen N=400 ===")
pr, gr, hr, dr, sr = evolution(HB, MM, -1.2, 1.6, 800, 1e-4, int(0.16 / 1e-4), N0, P0, SIG)
pn, gn, hn, dn, sn = evolution(HB, MM, -1.2, 1.6, 400, 1e-4, int(0.16 / 1e-4), N0, P0, SIG)
dif = [abs(a - b) for a, b in zip(pr, pn)]
iworst = max(range(800), key=lambda i: dif[i])
print("  Rasterabstand global %.3e bei n=%.4f (|psi| dort %.3e); Paketbereich %.3e; "
      "Bahnende %.6f vs %.6f"
      % (max(dif), gr[iworst], abs(pr[iworst]),
         max(d if abs(x - N0) <= 0.8 else 0.0 for x, d in zip(gr, dif)),
         sr[-1][1], sn[-1][1]))
print("\nLaufzeit %.1f s" % (time.time() - T0))
