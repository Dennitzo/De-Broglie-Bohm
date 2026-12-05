"""Numerische Gegenprobe zur Hilbert-Schmidt-Realisierung des abgeschnittenen
Symbols h_phys aus Publikation.md 19.18/19.19.

Rolle: Pruefskript (keine Simulation, kein Plot). Es rekonstruiert das
abschnittsweise abgeschnittene Symbol auf dem freien Schnitt, bildet den
Weyl-Kern mit aeusserer Abschneidefunktion chi und prueft
(a) die Plancherel-Identitaet,
(b) die Hilbert-Schmidt-Norm gegen die geschlossene Form,
(c) die Konjugationssymmetrie des Kerns,
(d) die Isometrie fuer die Differenz zweier verschobener Stichproben bei
    identischem, vollstaendigem p-Fenster,
(e) die direkte Hilbert-Schmidt-Norm der Fourier-Differenz und
(f) den ersten Zeitableitungsschritt der unitaeren Entwicklung.

Das fruehere 1.50e-2-Ergebnis entstand, weil das verschobene Fenster von g1
bis p=0.015 reichte, das p-Gitter aber nur bis p=0.013. Hier ist das Gitter
vollstaendig; beide Stichproben liegen im selben Fenster. Die Isometrie wird
auf einem feinen Gitter, die Dynamik auf einem groben Gitter gerechnet.
"""
import math
import numpy as np

NT = 2048
th = 2 * np.pi * np.arange(NT) / NT
w = 1 / NT
z = np.cos(2 * th)
s = np.sin(th)
S = np.sin(2 * th)
C = np.cos(th)
P0 = math.sqrt(7 / 18.)


def H(pt, b):
    al = b * z - 0.75 * b * b
    P = pt * (1 + 3 * b * z) + (4 / 3) * np.exp(-0.75 * b) * s
    p = 1 + 2 * (4 * (1 / 3 + b) * np.exp(-1.5 * b) - 1) * z
    a = -2 * b * S
    q = C * np.exp(0.75 * b) / 3
    return w * np.sum(0.5 * np.exp(-3 * al) * (-P * P + p * p)
                     + np.exp(al) * (-a * a / 6 + q * q / 2))


def E(b):
    return w * np.sum(np.exp(-3 * (b * z - 0.75 * b * b)) * (1 + 3 * b * z) ** 2)


def d(b):
    return 4 * (1 / 3 + b) * math.exp(-1.5 * b) - 4 / 3 - 1.5 * b


def D(b):
    return math.exp(-1.5 * b) * (2 - 6 * b) - 1.5


lo, hi = 0.0, 0.12
for _ in range(200):
    m = (lo + hi) / 2
    lo, hi = (m, hi) if D(m) > 0 else (lo, m)
B = lo


def bs(v):
    b = 2 * v
    for _ in range(200):
        g = D(b)
        if abs(g) < 1e-13:
            break
        b = min(max(b - (d(b) - v) / g, -0.9999 * B), 0.9999 * B)
    return b


def h(v):
    b = bs(v)
    return -math.sqrt(P0 * P0 + 2 * H(P0, b) / E(b))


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


hb = 0.005
L = 9.0
PM = 0.016


def build(N, Np):
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    ch = smp((2.0 - np.abs(x)) / 0.4)
    pg = np.linspace(-PM, PM, Np)
    dp = pg[1] - pg[0]
    win0 = smp((0.013 - np.abs(pg)) / 0.003)
    win1 = smp((0.013 - np.abs(pg - 0.002)) / 0.003)
    g0 = np.array([h(float(q)) for q in pg]) * win0
    g1 = np.array([h(float(q - 0.002)) for q in pg]) * win1

    def kern(g):
        v = (np.arange(-(N - 1), N)) * dx
        G = np.empty(2 * N - 1, complex)
        for i in range(0, 2 * N - 1, 250):
            j = min(2 * N - 1, i + 250)
            G[i:j] = (np.exp(1j * np.outer(v[i:j], pg) / hb) @ g) * dp / (2 * math.pi * hb)
        kk = np.arange(N)
        U = 0.5 * (x[:, None] + x[None, :])
        return smp((2.0 - np.abs(U)) / 0.4) * G[(kk[:, None] - kk[None, :]) + (N - 1)], G

    K0, G0 = kern(g0)
    K1, G1 = kern(g1)
    return x, dx, ch, pg, dp, g0, g1, K0, K1, G0, G1


# Feines Gitter fuer die Isometrie
Nf, Npf = 3601, 3201
x, dx, ch, pg, dp, g0, g1, K0, K1, G0, G1 = build(Nf, Npf)
hs = math.sqrt(np.sum(abs(K0) ** 2)) * dx
pl = math.sqrt(np.sum(abs(G0) ** 2) * dx)
plc = math.sqrt(np.sum(g0 ** 2) * dp / (2 * math.pi * hb))
cf = math.sqrt(np.sum(ch ** 2) * dx * np.sum(g0 ** 2) * dp / (2 * math.pi * hb))
print("p-Fenster vollstaendig: max|pg|=%.4f, g0-Grenze=0.013, g1-Grenze=%.4f"
      % (PM, 0.002 + 0.013), flush=True)
print("Plancherel %.12f gegen %.12f rel %.2e" % (pl, plc, abs(pl - plc) / plc), flush=True)
print("HS numerisch %.12f gegen geschlossen %.12f rel %.2e"
      % (hs, cf, abs(hs - cf) / cf), flush=True)
print("Struktur |chi|_L2*sqrt(int|G|^2) %.12f rel %.2e"
      % (math.sqrt(np.sum(ch ** 2) * dx) * pl,
         abs(math.sqrt(np.sum(ch ** 2) * dx) * pl - cf) / cf), flush=True)
maxc = np.max(np.abs(K0 - np.conj(K0.T)))
print("Konjugationssymmetrie max|K-conj(K^T)| %.2e" % maxc, flush=True)
dn = math.sqrt(np.sum(abs(K0 - K1) ** 2)) * dx
dl = math.sqrt(np.sum(ch ** 2) * dx * np.sum((g0 - g1) ** 2) * dp / (2 * math.pi * hb))
dl2 = math.sqrt(np.sum(ch ** 2) * dx * np.sum(abs(G0 - G1) ** 2) * dx)
print("Isometrie Differenz (Plancherel) %.12f gegen %.12f rel %.2e"
      % (dn, dl, abs(dn - dl) / dl), flush=True)
print("Isometrie Differenz (direkt G) %.12f gegen %.12f rel %.2e"
      % (dn, dl2, abs(dn - dl2) / dl2), flush=True)

# Grobes Gitter fuer die Dynamik
Nc, Npc = 1801, 1601
x, dx, ch, pg, dp, g0, g1, K, _, _, _ = build(Nc, Npc)
s0 = 0.3
x0 = 0.0
psi = np.exp(-(x - x0) ** 2 / (2 * s0 * s0))
psi /= math.sqrt(np.sum(psi ** 2) * dx)
lam, V = np.linalg.eigh(K)
lam = lam * dx  # Eigenwerte des Integraloperators; K ist die Kernmatrix ohne dx
opnorm = float(np.max(np.abs(lam)))
ev = np.sum(np.conj(psi) * (K @ psi)) * dx * dx
print("Operatornorm (grobes Gitter) %.12f, <K> im Gauss-Zustand %.12f" % (opnorm, ev), flush=True)
print("Spektrum [%.6f, %.6f]" % (lam[0], lam[-1]), flush=True)
for tau in [8e-5, 4e-5, 2e-5, 1e-5]:
    U = V @ np.diag(np.exp(-1j * tau * lam)) @ np.conj(V.T)
    Upsi = U @ psi
    dpsi = -1j * (K @ psi * dx)
    fd = (Upsi - psi) / tau
    rel = math.sqrt(np.sum(abs(fd - dpsi) ** 2) * dx) / math.sqrt(np.sum(abs(dpsi) ** 2) * dx)
    rel2 = (math.sqrt(np.sum(abs(Upsi - (psi + tau * dpsi)) ** 2) * dx)
            / math.sqrt(np.sum(abs(psi) ** 2) * dx))
    normdev = abs(math.sqrt(np.sum(abs(Upsi) ** 2) * dx) - 1)
    print("tau=%.1e: (U-I)/tau vs -iK rel %.2e, U vs I+tau(-iK) rel %.2e, Normabw. %.2e"
          % (tau, rel, rel2, normdev), flush=True)
