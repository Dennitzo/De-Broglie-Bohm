"""Vortest fuer die offenen Punkte von Phase 4.

Getrennt geprueft:
  1. Verhalten der Hilfsfunktion MP auf exakte sympy-Ausdruecke (Grund fuer einen
     frueheren numerischen Toleranzfehler bei sqrt(2)/3),
  2. die born-oppenheimerischen Kopplungen A_0k und B_00 mit korrekter Breite,
  3. die Konvergenzordnung des Symmetriedefekts der Zentraldifferenzen mit und
     ohne Driftterm,
  4. Normerhaltung des Crank-Nicolson-Schemas mit konsistenter Randbehandlung,
  5. Konvergenz in dt und Skalierung der Abweichung gefuehrte Bahn / klassische
     Bahn mit hbar (Klassengrenze).
"""
import math
import time

import mpmath as mp
import sympy as sp

mp.mp.dps = 30
T0 = time.time()

# ---------------------------------------------------------------- 1. MP
n = sp.symbols("n", real=True)
beta, m, hbar = sp.symbols("beta m hbar", positive=True)
c = sp.symbols("c", real=True)

def MP(x):
    return mp.mpf(sp.N(x, 30))

wert = -sp.sqrt(2) / 3
print("1) MP(-sqrt(2)/3)      =", mp.nstr(MP(wert), 32))
print("   mp.sqrt(2)/3        =", mp.nstr(mp.sqrt(2) / 3, 32))
print("   Differenz           =", mp.nstr(abs(MP(wert)) - mp.sqrt(2) / 3, 6))
print("   sp.N(x,40) als str  =", str(sp.N(wert, 40)))
print("   los aus solve       =", sp.solve(sp.Eq(-2 * beta ** 3 * sp.exp(-9 * n)
                                                 * (1 - sp.Rational(9, 2) * sp.Symbol("nq") ** 2), 0),
                                           sp.Symbol("nq")))

# --------------------------------------------- 2. Uhrenkopplungen
sig2 = sp.symbols("sigma2", positive=True)          # das ist die Varianz sigma^2
sw = hbar * beta * sp.exp(-3 * n) / m               # sigma^2(n)
print("\n2) sigma^2(n) =", sw)

def chi(k, s):
    """instantane harmonische Eigenfunktion zur Varianz s = sigma^2 (k = 0..4)."""
    x = c / sp.sqrt(s)
    norm = (sp.pi * s) ** sp.Rational(-1, 4) / sp.sqrt(2 ** k * sp.factorial(k))
    herm = {0: 1, 1: 2 * x, 2: 4 * x ** 2 - 2, 3: 8 * x ** 3 - 12 * x,
            4: 16 * x ** 4 - 48 * x ** 2 + 12}[k]
    return sp.simplify(norm * herm * sp.exp(-c ** 2 / (2 * s)))

chi0 = chi(0, sw)
print("   Norm von chi_0 =", sp.simplify(sp.integrate(chi0 ** 2, (c, -sp.oo, sp.oo))))
A = {}
for k in range(5):
    A[k] = sp.simplify(sp.integrate(chi0 * sp.diff(chi(k, sw), n), (c, -sp.oo, sp.oo)))
    print("   A_0%d = %s" % (k, A[k]))
B00 = sp.simplify(sp.integrate(chi0 * sp.diff(chi0, n, 2), (c, -sp.oo, sp.oo)))
print("   B_00 =", B00)
summe = sp.simplify(sum(A[k] ** 2 for k in range(1, 5)))
print("   Summe A_0k^2 (k=1..4) =", summe, " (soll -B_00 =", sp.simplify(-B00), ")")

# Uhrenoperator mit Varianz-Notation: Grundzustand und Niveau 1
alpha_c_n = beta * sp.exp(-3 * n)
b_c_n = m ** 2 * sp.exp(3 * n) / beta
op_c = lambda f: sp.simplify(-hbar ** 2 / 2 * alpha_c_n * sp.diff(f, c, 2)
                             + b_c_n / 2 * c ** 2 * f)
for k, energy in ((0, hbar * m / 2), (1, 3 * hbar * m / 2), (2, 5 * hbar * m / 2)):
    f = chi(k, sw)
    rest = sp.simplify((op_c(f) / f - energy).rewrite(sp.exp))
    rest_glatt = sp.simplify(sp.factor(sp.together(rest)))
    print("   Niveau %d: Residual = %s" % (k, str(rest_glatt)[:70]))

# ------------------------------------------------- 3. Symmetriedefekt
mu_f = lambda x, z: mp.e ** (4.5 * x) / (mp.sqrt(2) * mp.sqrt(1 - mp.mpf("4.5") * z * z))
gnn_f = lambda x: -mp.e ** (-3 * x)
gqq_f = lambda x: 2 * mp.e ** (-3 * x)
b_n_f = lambda x: -1.5 * mp.e ** (-3 * x)
b_q_f = lambda x, z: 9 * mp.e ** (-3 * x) * z / (1 - mp.mpf("4.5") * z * z)


def defekt(h, achse, mit_drift=True):
    N = int(mp.floor(1.2 / h))
    pts = [-0.6 + h * (i + 1) for i in range(N)]
    Nq = int(mp.floor(0.7 / h))
    pts_q = [-0.35 + h * (i + 1) for i in range(Nq)]
    worst = mp.mpf(0)
    for x in pts:
        for y in pts:
            for z in pts_q:
                if achse == "n":
                    mi, Gi, bi = mu_f(x, z), gnn_f(x), b_n_f(x)
                    mj, Gj, bj = mu_f(x + h, z), gnn_f(x + h), b_n_f(x + h)
                else:
                    mi, Gi, bi = mu_f(x, z), gqq_f(x), b_q_f(x, z)
                    mj, Gj, bj = mu_f(x, z + h), gqq_f(x), b_q_f(x, z + h)
                links = mi * Gi / h ** 2 + (mi * bi / (2 * h) if mit_drift else 0)
                rechts = mj * Gj / h ** 2 - (mj * bj / (2 * h) if mit_drift else 0)
                worst = max(worst, abs(links - rechts))
    return worst


for achse in ("n", "q"):
    w1 = defekt(mp.mpf("0.1"), achse)
    w2 = defekt(mp.mpf("0.05"), achse)
    w3 = defekt(mp.mpf("0.025"), achse)
    o1 = defekt(mp.mpf("0.1"), achse, False)
    o2 = defekt(mp.mpf("0.05"), achse, False)
    print("\n3) Achse %s: Defekt mit Drift %s -> %s -> %s, Verhaeltnisse %s / %s"
          % (achse, mp.nstr(w1, 5), mp.nstr(w2, 5), mp.nstr(w3, 5),
             mp.nstr(w2 / w1, 4), mp.nstr(w3 / w2, 4)))
    print("   ohne Drift %s -> %s, Verhaeltnis %s" % (mp.nstr(o1, 5), mp.nstr(o2, 5),
                                                      mp.nstr(o2 / o1, 4)))

# --------------------------------------- 4./5. Solver mit richtiger Randbedingung
HB0, BE0 = mp.mpf(1), mp.mpf(1)
B00v = mp.mpf(-9) / 8


def A_f(x, hb):
    return hb ** 2 * BE0 / 2 * mp.e ** (-3 * x)


def V_f(x, hb, mm):
    return A_f(x, hb) * B00v + hb * mm / 2


def mu1(x):
    return mp.e ** (3 * x) / BE0


def thomas(lo, d, up, b):
    N = len(d)
    dd = [complex(x) for x in d]
    bb = [complex(x) for x in b]
    for i in range(1, N):
        mfac = lo[i] / dd[i - 1]
        dd[i] -= mfac * up[i - 1]
        bb[i] -= mfac * bb[i - 1]
    y = [0j] * N
    y[N - 1] = bb[N - 1] / dd[N - 1]
    for i in range(N - 2, -1, -1):
        y[i] = (bb[i] - up[i] * y[i + 1]) / dd[i]
    return y


def evolution(hb, mm, nmin, nmax, N, dt, schritte, n0, p0, sig):
    h = (nmax - nmin) / (N + 1)
    grid = [nmin + h * (i + 1) for i in range(N)]
    psi = [complex(math.cos(float(p0) * (x - n0)), math.sin(float(p0) * (x - n0)))
           * math.exp(-float((x - n0) ** 2) / (2 * float(sig) ** 2)) for x in grid]

    def gnorm(v):
        return mp.fsum([mu1(x) * abs(z) ** 2 for x, z in zip(grid, v)]) * h

    start = gnorm(psi)
    drift = mp.mpf(0)
    for s in range(schritte):
        re = []
        for i in range(N):
            lap = ((psi[i - 1] if i > 0 else 0.0) - 2 * psi[i]
                   + (psi[i + 1] if i < N - 1 else 0.0)) / (h * h)
            re.append(psi[i] + 0.5j * dt * (A_f(grid[i], hb) * lap + V_f(grid[i], hb, mm) * psi[i]))
        d = [complex(1.0) - 0.5j * dt * (-2 * A_f(x, hb) / (h * h) + V_f(x, hb, mm)) for x in grid]
        lo = [0j] + [-0.5j * dt * A_f(grid[i], hb) / (h * h) for i in range(1, N)]
        up = [-0.5j * dt * A_f(grid[i], hb) / (h * h) for i in range(N - 1)] + [0j]
        psi = thomas(lo, d, up, re)
        drift = max(drift, abs(gnorm(psi) - start) / start)
    return psi, grid, h, drift


print("\n4) Normerhaltung mit konsistenter Randbedingung (Dirichlet-Geistwerte 0)")
for (nmin, nmax, Nz, dt, sch) in ((-1.6, 1.8, 400, mp.mpf("2e-4"), 400),
                                  (-1.6, 1.8, 400, mp.mpf("1e-3"), 80),
                                  (-1.6, 1.8, 200, mp.mpf("1e-3"), 80),
                                  (-2.6, 1.4, 400, mp.mpf("2.5e-3"), 200)):
    psi, grid, h, dr = evolution(mp.mpf("1.0"), mp.mpf("0.8"), nmin, nmax, Nz, dt, sch,
                                 mp.mpf("-0.5"), mp.mpf("-1.5"), mp.mpf("0.25"))
    print("   Domain [%.1f,%.1f] N=%d h=%.4f dt=%.1e: Normdrift = %.3e, max|psi| = %.3e"
          % (nmin, nmax, Nz, float(h), float(dt), dr, max(abs(z) for z in psi)))

# Konvergenz in dt
print("\n5) Zeitschritt-Konvergenz (Endzeit t = 0.16, N = 400)")
res = {}
for dt in (mp.mpf("4e-4"), mp.mpf("2e-4"), mp.mpf("1e-4")):
    psi, grid, h, dr = evolution(mp.mpf("1.0"), mp.mpf("0.8"), mp.mpf("-1.6"), mp.mpf("1.8"),
                                 400, dt, int(0.16 / dt), mp.mpf("-0.5"), mp.mpf("-1.5"),
                                 mp.mpf("0.25"))
    res[dt] = psi
d1 = max(abs(a - b) for a, b in zip(res[mp.mpf("4e-4")], res[mp.mpf("2e-4")]))
d2 = max(abs(a - b) for a, b in zip(res[mp.mpf("2e-4")], res[mp.mpf("1e-4")]))
print("   Abstand dt/4e-4 vs 2e-4 = %.3e, 2e-4 vs 1e-4 = %.3e, Verhaeltnis = %.4f"
      % (d1, d2, d1 / d2))
print("   Laufzeit %.1f s" % (time.time() - T0))
