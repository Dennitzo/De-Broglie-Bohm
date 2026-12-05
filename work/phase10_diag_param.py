"""Auswahl des Produktionsparameters und Vorkontrolle des Klassengrenzkriteriums.

Strukturelle Uberlegung: fur ein Gauj-Profil der Breite sigma in n gilt am
Paketzenntre
   |d_n Q| = 3 A/sigma^2   (Q = A R''/R, A = -hbar^2 G^{nn}/2)
   |d_n V_eff| = 27 A/8    (V_eff = A B_00 + hbar m/2, B_00 = -9/8)
Verhaeltnis = 8/(9 sigma^2), unabhaengig von hbar, beta, m und n.

Geprueft werden:
  A) Referenzlauf mit breitem, langsam dispergierendem Paket: Normerhaltung,
     dt-Ordnung, gefuehrte Bahn gegen klassische Bahn,
  B) Skalierung der Abweichung mit hbar bei festgehaltenem physikalischem
     Impuls P0 = hbar * xi0 (Vorhersage: quadratisch in hbar),
  C) gemessenes Kraftverhaeltnis gegen 8/(9 sigma^2).
"""
import math
import time

T0 = time.time()
B00 = -9.0 / 8.0
BE = 1.0
MM = 0.8


def A_f(x, hb):
    return hb * hb * BE / 2.0 * math.exp(-3.0 * x)


def V_f(x, hb, mm):
    return A_f(x, hb) * B00 + hb * mm / 2.0


def dV_f(x, hb):
    return -3.0 * A_f(x, hb) * B00


def mu_f(x):
    return math.exp(3.0 * x) / BE


def Gnn(x):
    return -BE * math.exp(-3.0 * x)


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


def feld(psi, grid, hb):
    N = len(grid)
    h = grid[1] - grid[0]
    out = [0.0] * N
    for i in range(1, N - 1):
        if abs(psi[i]) > 1e-300:
            out[i] = Gnn(grid[i]) * hb * ((psi[i + 1] - psi[i - 1]) / (2.0 * h) / psi[i]).imag
    return out


def quantenpotential(psi, grid, hb):
    N = len(grid)
    h = grid[1] - grid[0]
    out = [0.0] * N
    for i in range(1, N - 1):
        R = abs(psi[i])
        if R > 1e-300:
            d2 = (abs(psi[i - 1]) - 2.0 * R + abs(psi[i + 1])) / (h * h)
            out[i] = A_f(grid[i], hb) * d2 / R
    return out


def evolution(hb, nmin, nmax, N, dt, schritte, n0, xi0, sig, guard=None):
    h = (nmax - nmin) / (N + 1)
    L = nmax - nmin
    grid = [nmin + h * (i + 1) for i in range(N)]
    inv_h2 = 1.0 / (h * h)
    Af = [A_f(x, hb) for x in grid]
    Vf = [V_f(x, hb, MM) for x in grid]
    psi = [math.exp(-((x - n0) ** 2) / (2.0 * sig * sig))
           * math.sin(math.pi * (x - nmin) / L) ** 8
           * complex(math.cos(xi0 * (x - n0)), math.sin(xi0 * (x - n0))) for x in grid]

    def gew(v):
        return math.fsum([mu_f(x) * abs(z) ** 2 for x, z in zip(grid, v)])

    def schwer(v):
        g = gew(v)
        return math.fsum([x * mu_f(x) * abs(z) ** 2 for x, z in zip(grid, v)]) / g

    start = gew(psi)
    drift = 0.0
    x_akt = n0
    v_prev = None
    spur = [(0.0, n0)]
    schwerpunkte = [(0.0, schwer(psi))]
    stop = None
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
        drift = max(drift, abs(gew(psi) - start) / start)
        z = schwer(psi)
        i0 = min(max(int(math.floor((x_akt - grid[0]) / h)), 0), N - 1)
        v_now = feld(psi, grid, hb)[i0]
        x_akt += dt * v_now if v_prev is None else 0.5 * dt * (v_prev + v_now)
        v_prev = v_now
        spur.append(((s + 1) * dt, x_akt))
        if (s + 1) % max(1, schritte // 5) == 0:
            schwerpunkte.append(((s + 1) * dt, z))
        if guard is not None and abs(x_akt - z) > guard * sig:
            stop = (s + 1) * dt
            break
    return {"psi": psi, "grid": grid, "h": h, "drift": drift, "spur": spur,
            "schwer": schwerpunkte, "stop": stop,
            "Q": quantenpotential(psi, grid, hb), "v": feld(psi, grid, hb),
            "dichte": [mu_f(x) * abs(z) ** 2 for x, z in zip(grid, psi)]}


def klassisch(hb, n0, P0, dt, schritte):
    nn, PP = n0, P0
    out = [(0.0, nn)]
    for s in range(schritte):
        def f(nn, PP):
            e3 = math.exp(-3.0 * nn)
            return (Gnn(nn) * PP, -(1.5 * BE * e3 * PP * PP + dV_f(nn, hb)))
        k1n, k1P = f(nn, PP)
        k2n, k2P = f(nn + 0.5 * dt * k1n, PP + 0.5 * dt * k1P)
        k3n, k3P = f(nn + 0.5 * dt * k2n, PP + 0.5 * dt * k2P)
        k4n, k4P = f(nn + dt * k3n, PP + dt * k3P)
        nn += dt / 6.0 * (k1n + 2 * k2n + 2 * k3n + k4n)
        PP += dt / 6.0 * (k1P + 2 * k2P + 2 * k3P + k4P)
        out.append(((s + 1) * dt, nn))
    return out


NMIN, NMAX, NZ = 0.2, 2.2, 400
N0, SIG, P0, TEND = 1.0, 0.30, 6.0, 1.0

print("=== A) Referenzlauf hbar=1, sigma=%.2f, P0=%.1f, xi0=P0/hbar, Domain [%.1f, %.1f] ==="
      % (SIG, P0, NMIN, NMAX))
erg = {}
for dt in (8e-4, 4e-4, 2e-4, 1e-4):
    r = evolution(1.0, NMIN, NMAX, NZ, dt, int(round(TEND / dt)), N0, P0, SIG)
    erg[dt] = r
    print("   dt=%8.1e  Normdrift=%.2e  Bahnende=%+.6f  Schwerpkt(T)=%+.6f  stop=%s"
          % (dt, r["drift"], r["spur"][-1][1], r["schwer"][-1][1], r["stop"]))
dts = [8e-4, 4e-4, 2e-4, 1e-4]
for a, b in zip(dts, dts[1:]):
    da = max(abs(x - y) for x, y in zip(erg[a]["psi"], erg[b]["psi"]))
    dbahn = max(abs(x[1] - y[1]) for x, y in zip(erg[a]["spur"], erg[b]["spur"]))
    dz = abs(erg[a]["schwer"][-1][1] - erg[b]["schwer"][-1][1])
    print("   %8.1e vs %8.1e : psi %.2e  Bahn %.2e  Schwerpkt %.2e" % (a, b, da, dbahn, dz))

dt = 2e-4
kl = klassisch(1.0, N0, P0, dt, int(round(TEND / dt)))
r = erg[2e-4]
dmax = max(abs(a[1] - b[1]) for a, b in zip(r["spur"], kl))
print("   klassischen Bahnende = %+.6f, max Abweichung gefuehrt = %.3e" % (kl[-1][1], dmax))

print("\n=== B) hbar-Skalierung bei festem physikalischem Impuls P0 ===")
werte = []
for hb in (1.0, 0.7, 0.5, 0.35, 0.25, 0.15):
    xi = P0 / hb
    sch = int(round(TEND / dt))
    rr = evolution(hb, NMIN, NMAX, NZ, dt, sch, N0, xi, SIG)
    kk = klassisch(hb, N0, P0, dt, sch)
    dm = max(abs(a[1] - b[1]) for a, b in zip(rr["spur"], kk))
    de = abs(rr["spur"][-1][1] - kk[-1][1])
    werte.append((hb, dm))
    print("   hbar=%.2f  xi0=%5.1f  gefuehrt %+.6f  klassisch %+.6f  max Diff %.3e  Ende %.3e"
          "  Normdrift %.1e" % (hb, xi, rr["spur"][-1][1], kk[-1][1], dm, de, rr["drift"]))
print("   Verhaeltnisse der max Abweichung bei hbar-Halbirung:")
for i in range(1, len(werte)):
    if werte[i][0] * 2 == werte[i - 1][0] or True:
        pass
for (h1, d1), (h2, d2) in zip(werte, werte[1:]):
    print("      hbar %.2f -> %.2f : %s / %s = %.3f (erwartet (h2/h1)^2 = %.3f)"
          % (h1, h2, "%.3e" % d1, "%.3e" % d2, d1 / d2, (h1 / h2) ** 2))

print("\n=== C) Kraftverhaeltnis fuer reines Gauj-Profil gegen 8/(9 sigma^2) ===")
h = (NMAX - NMIN) / (NZ + 1)
grid = [NMIN + h * (i + 1) for i in range(NZ)]
for sig in (0.30, 0.45, 0.60, 0.90, 1.50):
    R = [math.exp(-((x - N0) ** 2) / (2.0 * sig * sig)) for x in grid]
    Q = [A_f(x, 1.0) * ((R[i - 1] - 2.0 * R[i] + R[i + 1]) / (h * h)) / R[i]
         for i in range(1, NZ - 1)]
    g = grid[1:-1]
    i0 = min(range(len(g)), key=lambda i: abs(g[i] - N0))
    dQ = (Q[i0 + 1] - Q[i0 - 1]) / (2 * h)
    Qwert = Q[i0]
    klass = abs(dV_f(N0, 1.0))
    print("   sigma=%.2f  Q(Mitte) = %+.6f  analytisch %+.6f  |dQ/dn| = %.6f  analytisch %.6f"
          % (sig, Qwert, -A_f(N0, 1.0) / sig ** 2, abs(dQ), 3.0 * A_f(N0, 1.0) / sig ** 2))
    print("            |dV_eff| = %.6f  Messwert des Verhaeltnisses %.5f  8/(9 sigma^2) = %.5f"
          % (klass, abs(dQ) / klass, 8.0 / (9.0 * sig * sig)))

print("\nLaufzeit %.1f s" % (time.time() - T0))
