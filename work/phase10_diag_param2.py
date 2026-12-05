"""Nachlauf zu den offenen Punkten der Numerik:

  C) Kraftverhaeltnis fuer ein reines Gauj-Profil gegen 8/(9 sigma^2),
  D) Fuehrungsfeld mit traegerbereinigter Phase (psi = exp(i xi0 (n-n0)) chi):
     Vergleich des naiven und des bereinigten Schaetzers,
  E) Konvergenz der gefuehrten Bahn gegen dt bei kleinem hbar (Physik oder
     Numerik?),
  F) Breitenreihe sigma -> Abweichung gefuehrte/klassische Bahn.
"""
import math
import time

T0 = time.time()
B00 = -9.0 / 8.0
BE = 1.0
MM = 0.8


def A_f(x, hb):
    return hb * hb * BE / 2.0 * math.exp(-3.0 * x)


def V_f(x, hb):
    return A_f(x, hb) * B00 + hb * MM / 2.0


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


def feld_naiv(psi, grid, hb):
    N = len(grid)
    h = grid[1] - grid[0]
    out = [0.0] * N
    for i in range(1, N - 1):
        if abs(psi[i]) > 1e-300:
            out[i] = Gnn(grid[i]) * hb * ((psi[i + 1] - psi[i - 1]) / (2.0 * h) / psi[i]).imag
    return out


def feld_bereinigt(psi, grid, hb, xi0, n0):
    """S'(n) = hbar*(xi0 + Im(chi'/chi)) mit chi = psi * exp(-i xi0 (n-n0))."""
    N = len(grid)
    h = grid[1] - grid[0]
    chi = [psi[i] * complex(math.cos(-xi0 * (grid[i] - n0)), math.sin(-xi0 * (grid[i] - n0)))
           for i in range(N)]
    out = [0.0] * N
    for i in range(1, N - 1):
        if abs(chi[i]) > 1e-300:
            s1 = xi0 + ((chi[i + 1] - chi[i - 1]) / (2.0 * h) / chi[i]).imag
            out[i] = Gnn(grid[i]) * hb * s1
    return out


def evolution(hb, nmin, nmax, N, dt, schritte, n0, xi0, sig, estimator="bereinigt"):
    h = (nmax - nmin) / (N + 1)
    L = nmax - nmin
    grid = [nmin + h * (i + 1) for i in range(N)]
    inv_h2 = 1.0 / (h * h)
    Af = [A_f(x, hb) for x in grid]
    Vf = [V_f(x, hb) for x in grid]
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
        i0 = min(max(int(math.floor((x_akt - grid[0]) / h)), 0), N - 1)
        if estimator == "bereinigt":
            v_now = feld_bereinigt(psi, grid, hb, xi0, n0)[i0]
        else:
            v_now = feld_naiv(psi, grid, hb)[i0]
        x_akt += dt * v_now if v_prev is None else 0.5 * dt * (v_prev + v_now)
        v_prev = v_now
        spur.append(((s + 1) * dt, x_akt))
    return {"psi": psi, "grid": grid, "h": h, "drift": drift, "spur": spur,
            "schwer": schwer(psi)}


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


# ---------------------------------------------------------------- C) Kraftverhaeltnis
print("=== C) Kraftverhaeltnis fuer reines Gauj-Profil, beta=1, hbar=1, n0=1 ===")
NZ, NMIN, NMAX, N0 = 400, 0.2, 2.2, 1.0
h = (NMAX - NMIN) / (NZ + 1)
grid = [NMIN + h * (i + 1) for i in range(NZ)]
for sig in (0.30, 0.45, 0.60, 0.90, 1.20):
    R = [math.exp(-((x - N0) ** 2) / (2.0 * sig * sig)) for x in grid]
    Q = [A_f(grid[i], 1.0) * ((R[i - 1] - 2.0 * R[i] + R[i + 1]) / (h * h)) / R[i]
         for i in range(1, NZ - 1)]
    g = grid[1:-1]
    i0 = min(range(len(g)), key=lambda i: abs(g[i] - N0))
    dQ = (Q[i0 + 1] - Q[i0 - 1]) / (2 * h)
    klass = abs(dV_f(N0, 1.0))
    print("   sigma=%.2f  Q(Mitte)=%+.6f (analytisch %+.6f)  |dQ/dn|=%.6f (analytisch %.6f)"
          % (sig, Q[i0], -A_f(N0, 1.0) / sig ** 2, abs(dQ), 3.0 * A_f(N0, 1.0) / sig ** 2))
    print("            |dV_eff|=%.6f  Messwert %.5f  8/(9 sigma^2) = %.5f  Abweichung %.2e"
          % (klass, abs(dQ) / klass, 8.0 / (9.0 * sig * sig),
             abs(abs(dQ) / klass - 8.0 / (9.0 * sig * sig))))

# ------------------------------------------------- D/E) Traegerbereinigung, kleine hbar
print("\n=== D) naive vs traegerbereinigte Phasenableitung (hbar=0.15, dt=2e-4) ===")
hb, SIG, P0, TEND = 0.15, 0.30, 6.0, 1.0
xi = P0 / hb
for est in ("naiv", "bereinigt"):
    for dt in (4e-4, 2e-4, 1e-4):
        r = evolution(hb, NMIN, NMAX, NZ, dt, int(round(TEND / dt)), N0, xi, SIG, est)
        kl = klassisch(hb, N0, P0, dt, int(round(TEND / dt)))
        dm = max(abs(a[1] - b[1]) for a, b in zip(r["spur"], kl))
        print("   %-10s dt=%.1e  Bahnende %+.6f  klassisch %+.6f  max Diff %.3e"
              % (est, dt, r["spur"][-1][1], kl[-1][1], dm))

print("\n=== E) hbar-Reihe mit traegerbereinigter Phase (dt=2e-4) ===")
werte = []
for hb in (1.0, 0.7, 0.5, 0.35, 0.25, 0.15, 0.10):
    xi = P0 / hb
    sch = int(round(TEND / 2e-4))
    r = evolution(hb, NMIN, NMAX, NZ, 2e-4, sch, N0, xi, SIG)
    kl = klassisch(hb, N0, P0, 2e-4, sch)
    dm = max(abs(a[1] - b[1]) for a, b in zip(r["spur"], kl))
    de = abs(r["spur"][-1][1] - kl[-1][1])
    werte.append((hb, de))
    print("   hbar=%.2f  gefuehrt %+.6f  klassisch %+.6f  Ende-Abw %.3e  max Abw %.3e"
          % (hb, r["spur"][-1][1], kl[-1][1], de, dm))
print("   Verhaeltnisse der Ende-Abweichung:")
for (h1, d1), (h2, d2) in zip(werte, werte[1:]):
    print("      %.2f -> %.2f : %.3e / %.3e = %.3f  (erwartet %.3f)"
          % (h1, h2, d1, d2, d1 / d2, (h1 / h2) ** 2))

# ---------------------------------------------------------------- F) Breitenreihe
print("\n=== F) Breitenreihe sigma bei fixem P0 (hbar=1, dt=2e-4) ===")
for nmin, nmax, nz, sig in ((0.2, 2.2, 400, 0.30), (0.2, 2.2, 400, 0.45),
                            (-0.5, 2.5, 400, 0.60), (-1.5, 3.5, 500, 0.90),
                            (-2.0, 4.0, 500, 1.20)):
    sch = int(round(TEND / 2e-4))
    r = evolution(1.0, nmin, nmax, nz, 2e-4, sch, N0, P0, sig)
    kl = klassisch(1.0, N0, P0, 2e-4, sch)
    dm = max(abs(a[1] - b[1]) for a, b in zip(r["spur"], kl))
    de = abs(r["spur"][-1][1] - kl[-1][1])
    print("   sigma=%.2f  Domain [%+.1f,%.1f]  gefuehrt %+.6f  klassisch %+.6f  "
          "Abw Ende %.3e  Abw max %.3e  Normdrift %.1e"
          % (sig, nmin, nmax, r["spur"][-1][1], kl[-1][1], de, dm, r["drift"]))

print("\nLaufzeit %.1f s" % (time.time() - T0))
