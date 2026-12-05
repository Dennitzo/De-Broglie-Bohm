"""Gezielte Gegenprobe zur Randbehandlung des Crank-Nicolson-Schritts.

Der Hauptsolver in work/phase10_quantisierung.py zeigt eine Normdrift von 9e2 und
laufen ueber. Der Operator H = A(n) d^2 + V_eff(n) mit A = hbar^2 beta/2 e^{-3n}
ist zum Gewicht mu = e^{3n}/beta exakt selbstadjungiert, weil mu*A = hbar^2/2
konstant ist. fuer einen solchen Operator erhaelt der Crank-Nicolson-Schritt die
mu-Gewichtete Norm exakt (siehe work/phase10_quantisierung_lean.lean).

Diese Datei prueft deshalb nur eine einzige Frage: liegt der Fehler an der
Randzeile der rechten Seite? Verglichen werden zwei Varianten, die sich NUR in
der Randbehandlung der rechten Seite unterscheiden:

  Variante "code":        lap = (-2 psi_i)/h^2               an i=0 und i=N-1
  Variante "konsistent":  lap = (-2 psi_i + psi_nachbar)/h^2 an i=0 und i=N-1

Die Matrix der linken Seite ist in beiden Faellen identisch und enthält an der
Randzeile die Kopplung zum Nachbarn. Nur die zweite Variante wendet damit
rechts denselben Operator an wie links.

Erwartung: Variante "code" wachst, Variante "konsistent" erhaelt die Norm auf
Maschinengenauigkeit. Zusaetzlich wird die anti-selbstadjungierte Komponente der
Matrix im Gewicht mu und der betragsgroesste Eigenwert beider
Fortfuehrungsmatrizen gemessen.
"""

import math
import time

import numpy as np

T0 = time.time()
E = np.exp

hbar_v, beta_n, m_n = 1.0, 1.0, 0.8
B00_v = -9.0 / 8.0


def A_f(x):
    return hbar_v ** 2 * beta_n / 2 * E(-3 * x)


def Veff_f(x):
    return A_f(x) * B00_v + hbar_v * m_n / 2


Nz = 400
nz_min, nz_max = -2.6, 1.4
hz = (nz_max - nz_min) / (Nz + 1)
grid = np.array([nz_min + hz * (i + 1) for i in range(Nz)])
gewicht = E(3 * grid) / beta_n
Ai = np.array([A_f(x) for x in grid])
Vi = np.array([Veff_f(x) for x in grid])

x_mitte, sig_start, trag_impuls = -0.6, 0.35, 4.0
psi0 = E(-((grid - x_mitte) ** 2) / (2 * sig_start ** 2)) * np.exp(1j * trag_impuls * (grid - x_mitte))

print("Gitter: Nz = %d, h = %.6e, dt = 2.5e-3" % (Nz, hz), flush=True)
print("A/h^2 am linken Rand = %.4e, am rechten Rand = %.4e" % (Ai[0] / hz ** 2, Ai[-1] / hz ** 2), flush=True)
print("Gewichtsschwankung mu*A: max |mu_i A_i - hbar^2/2| = %.3e"
      % np.max(np.abs(gewicht * Ai - hbar_v ** 2 / 2)), flush=True)

# ---- Matrix H wie im Solver: Diagonale -2A/h^2+V, Nachbarzeile A_i/h^2 -------
H = np.zeros((Nz, Nz), dtype=complex)
for i in range(Nz):
    H[i, i] = -2 * Ai[i] / hz ** 2 + Vi[i]
    if i > 0:
        H[i, i - 1] = Ai[i] / hz ** 2
    if i < Nz - 1:
        H[i, i + 1] = Ai[i] / hz ** 2

# mu-selbstadjungiert heisst  M = diag(sqrt(mu)) H diag(1/sqrt(mu))  hermitesch
W = np.sqrt(gewicht)
Hsym = (W[:, None] * H) / W[None, :]
anti = 0.5 * (Hsym - Hsym.conj().T)
print("anti-hermitescher Anteil von H im Gewicht mu: ||.||_F = %.3e  (erwartet 0)"
      % np.linalg.norm(anti, "fro"), flush=True)

# --- Fortfuehrungsmatrizen --------------------------------------------------
dt = 2.5e-3
I = np.eye(Nz, dtype=complex)


def cayley(Hmat):
    return np.linalg.solve(I - 0.5j * dt * Hmat, I + 0.5j * dt * Hmat)


def mu_operator_norm(M):
    """Groesste Verstaerkung der mu-Gewichteten Norm: ||diag(sqrt(mu)) M diag(1/sqrt(mu))||_2."""
    Ms = (W[:, None] * M) / W[None, :]
    return float(np.max(np.linalg.svd(Ms, compute_uv=False)))


# H_tilde = Matrix, die die rechte Seite des Codes realmente anwendet:
# an den Randzeilen fehlt der Nachbarterm.
Ht = H.copy()
Ht[0, 1] = 0.0
Ht[-1, -2] = 0.0

Mk = cayley(H)
Mc = cayley(Ht)
print("Verstaerkung der mu-Norm, konsistenter Operator : %.12f" % mu_operator_norm(Mk), flush=True)
print("Verstaerkung der mu-Norm, rechte Seite wie im Code: %.12f" % mu_operator_norm(Mc), flush=True)

# --- Zeitschritt wie im Solver, mit beiden rechten Seiten --------------------
d = 1.0 - 0.5j * dt * (-2 * Ai / hz ** 2 + Vi)
lo = np.concatenate([[0.0], -0.5j * dt * Ai[1:] / hz ** 2])
up = np.concatenate([-0.5j * dt * Ai[:-1] / hz ** 2, [0.0]])


def thomas(lo_, d_, up_, b_):
    n = len(d_)
    dd = np.array(d_, dtype=complex)
    bb = np.array(b_, dtype=complex)
    ll = np.zeros(n, dtype=complex)
    for i in range(1, n):
        mm = lo_[i] / dd[i - 1]
        ll[i] = mm
        dd[i] -= mm * up_[i - 1]
        bb[i] -= mm * bb[i - 1]
    x = np.zeros(n, dtype=complex)
    x[n - 1] = bb[n - 1] / dd[n - 1]
    for i in range(n - 2, -1, -1):
        x[i] = (bb[i] - up_[i] * x[i + 1]) / dd[i]
    return x


def laufe(variante, schritte=600):
    psi = psi0.copy()
    start = float(np.sum(gewicht * abs(psi) ** 2))
    worst = 0.0
    for s in range(schritte):
        lap = np.empty(Nz, dtype=complex)
        lap[1:-1] = (psi[:-2] - 2 * psi[1:-1] + psi[2:]) / hz ** 2
        if variante == "code":
            lap[0] = -2 * psi[0] / hz ** 2
            lap[-1] = -2 * psi[-1] / hz ** 2
        else:
            lap[0] = (-2 * psi[0] + psi[1]) / hz ** 2
            lap[-1] = (psi[-2] - 2 * psi[-1]) / hz ** 2
        re = psi + 0.5j * dt * (Ai * lap + Vi * psi)
        psi = thomas(lo, d, up, re)
        wert = float(np.sum(gewicht * abs(psi) ** 2))
        drift = abs(wert - start) / start
        if not math.isfinite(drift):
            return drift, s + 1, float("inf")
        worst = max(worst, drift)
        if drift > 1e6:
            return drift, s + 1, wert
    return worst, schritte, math.sqrt(worst)


for variante in ("code", "konsistent"):
    drift, bis, endwert = laufe(variante)
    print("Variante %-12s : max relative Normdrift ueber %4d Schritte = %.3e (%.1f s)"
          % (variante, bis, drift, time.time() - T0), flush=True)

print("\nGesamtlaufzeit %.1f s" % (time.time() - T0))
