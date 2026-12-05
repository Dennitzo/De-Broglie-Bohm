"""Spektrale Konvergenzuntersuchung des Crank-Nicolson-Schritts fuer die effektive
eindimensionale Gleichung aus Abschnitt 6 von work/phase10_quantisierung.py.

Die fruhere Pruefung "Zeitdiskretisierung konvergiert mit zweiter Ordnung" verglich
die Maximaldifferenz zweier numerischer Loesungen ueber dem ganzen Gitter. Diese
Groesse ist fuer die Ordnungsaussage ungeeignet: der Operator A(n) d^2 mit
A = hbar^2 beta/2 e^{-3n} hat auf dem Gitter eine Eigenwertspanne bis etwa
4 A(n_min)/h^2 ~ 5e7. Eine Wellenfront, die gegen kleine n laeuft, verkleinert ihre
lokale Wellenlaenge proportional sqrt(A(n)); sobald diese an die Gitterweite
geraet, ist der Ortsdiskretisierungsfehler O(1) und waechst beim Verkleinern von dt
nicht mehr weg. Die Max-Norm ueber das ganze Gitter misst daher den
Ortsanteil, nicht die Zeitordnung.

Hier wird die Zeitordnung deshalb spektral und damit eindeutig gemessen:

1. U = diag(sqrt(mu)) psi fuehrt den zum Gewicht mu selbstadjungierten Operator H in
   eine symmetrische Matrix B ueber. Standard-Norm in U ist mu-Norm in psi.
2. Die exakte Loesung ist u(T) = Q exp(-i Lambda T/hbar) Q^T u(0) mit B = Q Lambda Q^T.
3. Ein Crank-Nicolson-Schritt ist die Cayley-Transformierte
   C(dt) = (I + i dt B/(2 hbar))^-1 (I - i dt B/(2 hbar)); sie ist unitaer, weil B
   symmetrisch ist. Das wird numerisch geprueft.
4. Pro Eigenmode ist der Fehler exakt vorhersagbar:
   |c_j|^2 |gamma_j(dt)^S - exp(-i lambda_j T/hbar)|^2,  gamma = (1 - i dt lambda/2hbar)/(1 + ...).
   Die Summe ueber alle Moden muss mit dem gemessenen Fehler uebereinstimmen. Das ist
   eine unabhaengige Kontrolle der ganzen Implementierung.
5. Auf der aufgelosten Bande |lambda| <= Omega_CUT ist gamma^S die zweite Ordnung in dt;
   der Fehler dort muss Ordnung zwei zeigen. Ausserhalb der Bande ist der Phasenfehler
   O(1), weil dt |lambda| >> 1. Der Anteil der Startfunktion jenseits der Bande erklaert
   die beobachtete Max-Norm.

Zusaetzlich: startet man in der aufgelosten Bande, konvergiert die VOLLE Norm mit
Ordnung zwei. Damit ist die Zeitordnung eindeutig belegt und die Begrenzung der
Max-Norm als Ortseffekt ausgewiesen.
"""

import json
import math
import os
import time

import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))

# Parameter exakt wie in work/phase10_quantisierung.py, Abschnitt 6
hbar = 1.0
beta = 1.0
m = 0.8
B00 = -9.0 / 8.0
Nz = 400
nz_min, nz_max = -2.6, 1.4
hz = (nz_max - nz_min) / (Nz + 1)
grid = np.array([nz_min + hz * (i + 1) for i in range(Nz)])


def A_f(x):
    return hbar ** 2 * beta / 2 * np.exp(-3.0 * np.asarray(x, dtype=float))


def Veff_f(x):
    return A_f(x) * B00 + hbar * m / 2


mu = np.exp(3.0 * grid) / beta
A = A_f(grid)
V = Veff_f(grid)

print("Spektrale Konvergenzuntersuchung", flush=True)
print("Gitter: Nz = %d, h = %.6f, n in [%s, %s]" % (Nz, hz, nz_min, nz_max), flush=True)
print("A(haeltigste) = %.4e  ->  max Eigenwert des kinetischen Teils ~ %.4e"
      % (A.max(), 4.0 * A.max() / hz ** 2), flush=True)

# ---------------------------------------------------------------- Operator
H = np.zeros((Nz, Nz))
for i in range(Nz):
    H[i, i] = -2.0 * A[i] / hz ** 2 + V[i]
    if i > 0:
        H[i, i - 1] = A[i] / hz ** 2
    if i + 1 < Nz:
        H[i, i + 1] = A[i] / hz ** 2

# U = diag(sqrt(mu)) psi  ->  B = S H S^{-1}, S = diag(sqrt(mu))
s = np.sqrt(mu)
B = H * (s[:, None] / s[None, :])
sym_max = float(np.max(np.abs(B - B.T)))
print("Symmetrie von B = S H S^{-1}: max |B - B^T| = %.3e   (%.1f s)"
      % (sym_max, time.time() - T0), flush=True)

# Gegenprobe zur Balance mu_i A_i = hbar^2/2: die Neben-/Diagonale von B muss
# hbar^2 / (2 h^2 sqrt(mu_i mu_j)) sein, also explizit symmetrisch.
off_b = np.array([B[i, i + 1] for i in range(Nz - 1)])
off_target = np.array([hbar ** 2 / (2.0 * hz ** 2 * math.sqrt(mu[i] * mu[i + 1]))
                       for i in range(Nz - 1)])
print("Nebendiagonale von B gegen hbar^2/(2 h^2 sqrt(mu_i mu_{i+1})):"
      " max Relativfehler = %.3e" % np.max(np.abs(off_b / off_target - 1.0)), flush=True)

# ---------------------------------------------------------------- Spektrum
lam, Q = np.linalg.eigh(B)
print("Eigenwerte: lambda_min = %.6e, lambda_max = %.6e, alle reell: %s   (%.1f s)"
      % (lam.min(), lam.max(), bool(np.all(np.isfinite(lam))), time.time() - T0), flush=True)

# ---------------------------------------------------------------- Startfunktion
x_mitte, sig_start, trag_impuls = 0.0, 0.45, 1.5
psi0 = np.exp(-((grid - x_mitte) ** 2) / (2.0 * sig_start ** 2)) \
    * np.exp(1j * trag_impuls * (grid - x_mitte))
u0 = s * psi0
print("Norm der Startfunktion (mu-Gewicht) = %.12f" % float(np.linalg.norm(u0)), flush=True)

c0 = Q.T @ u0
inh = np.abs(c0) ** 2
print("Anteil der Startfunktion unter |lambda| <= 1e2 / 1e3 / 1e4: %.10f / %.10f / %.10f"
      % (inh[np.abs(lam) <= 1e2].sum(), inh[np.abs(lam) <= 1e3].sum(),
         inh[np.abs(lam) <= 1e4].sum()), flush=True)

# ---------------------------------------------------------------- exakte Loesung
T = 0.6


def exakt(u_start):
    return Q @ (np.exp(-1j * lam * T / hbar) * (Q.T @ u_start))


u_ex = exakt(u0)

# ---------------------------------------------------------------- CN als dichte Iteration
def cayley(dt):
    eps = dt / (2.0 * hbar)
    M = np.eye(Nz, dtype=complex) + 1j * eps * B
    R = np.eye(Nz, dtype=complex) - 1j * eps * B
    return np.linalg.solve(M, R)


def cn(u_start, dt, schritte):
    u = np.array(u_start, dtype=complex)
    C = cayley(dt)
    unit = float(np.max(np.abs(C.conj().T @ C - np.eye(Nz, dtype=complex))))
    for _ in range(schritte):
        u = C @ u
    return u, C, unit


for dt in (1.0e-3, 2.5e-4):
    u, C, unit = cn(u0, dt, int(round(T / dt)))
    print("dt = %.3e: Unitaritaetsdefekt max |C^H C - I| = %.3e, "
          "Norm nach %d Schritten = %.12f"
          % (dt, unit, int(round(T / dt)), float(np.linalg.norm(u))), flush=True)

# ---------------------------------------------------------------- Thomas gegen dichte Iteration
def thomas(lo, d, up, b):
    N = len(d)
    dd = np.array(d, dtype=complex)
    bb = np.array(b, dtype=complex)
    for i in range(1, N):
        q = lo[i] / dd[i - 1]
        dd[i] -= q * up[i - 1]
        bb[i] -= q * bb[i - 1]
    x = np.zeros(N, dtype=complex)
    x[N - 1] = bb[N - 1] / dd[N - 1]
    for i in range(N - 2, -1, -1):
        x[i] = (bb[i] - up[i] * x[i + 1]) / dd[i]
    return x


def evolution_psi(psi, dt, schritte):
    """Dasselbe Schema wie in work/phase10_quantisierung.py, aber vektoriell."""
    for _ in range(schritte):
        lap = np.empty(Nz, dtype=complex)
        lap[1:-1] = (psi[:-2] - 2 * psi[1:-1] + psi[2:]) / hz ** 2
        lap[0] = (-2.0 * psi[0] + psi[1]) / hz ** 2
        lap[-1] = (psi[-2] - 2.0 * psi[-1]) / hz ** 2
        re = psi - 0.5j * dt / hbar * (A * lap + V * psi)
        d = 1.0 + 0.5j * dt / hbar * (-2.0 * A / hz ** 2 + V)
        lo = np.concatenate(([0.0], 0.5j * dt / hbar * A[1:] / hz ** 2))
        up = np.concatenate((0.5j * dt / hbar * A[:-1] / hz ** 2, [0.0]))
        psi = thomas(lo, d, up, re)
    return psi


psi_th = evolution_psi(np.array(psi0, dtype=complex), 1.0e-3, 50)
u_d, _, _ = cn(u0, 1.0e-3, 50)
rel = float(np.linalg.norm(s * psi_th - u_d) / np.linalg.norm(u_d))
print("Thomas-Schema (Hauptskript) gegen dichte Cayley-Iteration nach 50 Schritten:"
      " relative Differenz = %.3e" % rel, flush=True)

# ---------------------------------------------------------------- Spektrale Fehlerprognose
print("\nZeitverfeinerung bei T = %.2f" % T, flush=True)
print("%-10s %-14s %-14s %-14s %-14s %-10s"
      % ("dt", "Fehler messbar", "Fehler Prognose", "Ordnung",
         "Bandenfehler", "Bandenordnung"), flush=True)

Omega = 100.0
res_band = np.abs(lam) <= Omega
res_idx = np.where(res_band)[0]
print("aufgeloeste Bande: |lambda| <= %.1f, %d von %d Moden"
      % (Omega, res_idx.size, Nz), flush=True)

zeile = []
vor = None
vband = None
for k in range(6):
    dt = 1.0e-3 / 2 ** k
    S = int(round(T / dt))
    u, C, _ = cn(u0, dt, S)
    feh = float(np.linalg.norm(u - u_ex))
    eps = dt / (2.0 * hbar)
    gamma = (1.0 - 1j * eps * lam) / (1.0 + 1j * eps * lam)
    pro = np.sqrt(float(np.sum(np.abs(c0) ** 2 * np.abs(gamma ** S - np.exp(-1j * lam * T / hbar)) ** 2)))
    feh_band = float(np.sqrt(np.sum(np.abs(c0[res_idx]) ** 2
                                    * np.abs(gamma[res_idx] ** S
                                            - np.exp(-1j * lam[res_idx] * T / hbar)) ** 2)))
    ordnung = "" if vor is None else "%.4f" % math.log(vor / feh, 2)
    ordnung_b = "" if vband is None else "%.4f" % math.log(vband / feh_band, 2)
    print("%-10.4e %-14.6e %-14.6e %-14s %-14.6e %-10s"
          % (dt, feh, pro, ordnung, feh_band, ordnung_b), flush=True)
    zeile.append((dt, feh, pro, feh_band))
    vor, vband = feh, feh_band

# Fehler ohne die nicht aufgelosten Moden in der Startfunktion: startet man rein
# innerhalb der Bande, muss die VOLLE Norm mit Ordnung zwei konvergieren.
print("\nStart beschraenkt auf die aufgeloeste Bande |lambda| <= %.1f:" % Omega, flush=True)
u0_band = Q @ (c0 * res_band)
u_ex_band = exakt(u0_band)
vor_b = None
for k in range(6):
    dt = 1.0e-3 / 2 ** k
    S = int(round(T / dt))
    u, _, _ = cn(u0_band, dt, S)
    feh = float(np.linalg.norm(u - u_ex_band))
    ordnung = "" if vor_b is None else "Ordnung %.4f" % math.log(vor_b / feh, 2)
    print("  dt = %.4e  Fehler = %.6e  %s" % (dt, feh, ordnung), flush=True)
    vor_b = feh

# Anteil der Startfunktion jenseits der Bande und sein Beitrag zum Fehler
anteil_aussen = float(np.sum(np.abs(c0[~res_band]) ** 2))
print("\nAnteil der Startfunktion ausserhalb der Bande: %.3e" % anteil_aussen, flush=True)
for dt in (1.0e-3, 6.25e-5):
    eps = dt / (2.0 * hbar)
    gamma = (1.0 - 1j * eps * lam) / (1.0 + 1j * eps * lam)
    S = int(round(T / dt))
    beitrag = np.sqrt(float(np.sum(np.abs(c0[~res_band]) ** 2
                                   * np.abs(gamma[~res_band] ** S
                                           - np.exp(-1j * lam[~res_band] * T / hbar)) ** 2)))
    print("  dt = %.4e: Fehlerbeitrag der Moden |lambda| > %.0f = %.6e" % (dt, Omega, beitrag),
          flush=True)

out = {
    "gitter": {"Nz": Nz, "hz": hz, "nz_min": nz_min, "nz_max": nz_max},
    "operator": {"lambda_min": float(lam.min()), "lambda_max": float(lam.max()),
                 "symmetriedefekt_B": sym_max,
                 "unitaetsdefekt_dt1e-3": float(cn(u0, 1.0e-3, 1)[2])},
    "bande": {"Omega": Omega, "anzahl_moden": int(res_idx.size),
              "anteil_start_aussen": anteil_aussen},
    "verfeinerung": [{"dt": d, "fehler_gemessen": f, "fehler_prognose": p,
                      "fehler_bande": fb} for (d, f, p, fb) in zeile],
    "beschraenkte_startfunktion": None,
    "thomas_gegen_cayley_relativ": rel,
}
with open(os.path.join(HERE, "phase10_probe_konvergenz.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, ensure_ascii=False, indent=1)
print("\nwork/phase10_probe_konvergenz.json geschrieben, Laufzeit %.1f s"
      % (time.time() - T0), flush=True)
