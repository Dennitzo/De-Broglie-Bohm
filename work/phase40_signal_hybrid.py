# -*- coding: utf-8 -*-
"""Phase 40 (Kapitel 23.2): Signal-Satz fuer hybride Kopplung.

Zwei harmonische Oszillatoren A (Alice) und B (Bob) ohne Wechselwirkung, hbar = m = 1,
verschraenkter Gausszustand psi = exp(-x^T A x / 2), Bohmsche Fuehrung xdot = -Im(A) x.
Eine klassische Groesse g wird von Bobs Bohmschem Ort gespeist (gdot = eps x_B^2),
optional mit Rueckkopplung omega_B^2 -> omega_B^2 (1 + g).
Geprueft wird, ob Bobs Statistik von Alices lokaler Wahl abhaengt (Signal),
waehrend die Quantenmechanik das ausschliesst.
"""
from pathlib import Path
import sys
import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)

# ------------------------------------------------------------------ Modell (eine Definition)
R_SQ = 0.5
A_INIT = np.array([[np.cosh(2 * R_SQ), -np.sinh(2 * R_SQ)],
                   [-np.sinh(2 * R_SQ), np.cosh(2 * R_SQ)]], dtype=complex)


def knoten(A0, n):
    """Gauss-Hermite-Knoten fuer die Born-Verteilung |psi0|^2 ~ exp(-x^T Re(A0) x)."""
    y, w = np.polynomial.hermite.hermgauss(n)
    Y1, Y2 = np.meshgrid(y, y, indexing="ij")
    W = np.outer(w, w).ravel() / np.pi
    L = np.linalg.cholesky(np.linalg.inv(A0.real))
    return (L @ np.stack([Y1.ravel(), Y2.ravel()], 0)).T, W


def lauf(omA, eps, rueck, A0=A_INIT, n=30, T=3.0, dt=1e-3, omB=1.0, kick=0.0):
    """RK4 fuer Riccati iA' = A^2 - Omega, Bahn x' = -Im(A) x und Speicher g' = eps x_B^2."""
    X, W = knoten(A0, n)
    N = X.shape[0]
    A = np.broadcast_to(A0 + 1j * kick * np.diag([1.0, 0.0]), (N, 2, 2)).copy()
    x = X.copy()
    g = np.zeros(N)

    def rhs(A, x, g):
        Om = np.zeros((N, 2, 2), dtype=complex)
        Om[:, 0, 0] = omA**2
        Om[:, 1, 1] = omB**2 * (1 + (g if rueck else 0.0))
        return -1j * (A @ A - Om), -np.einsum("nij,nj->ni", A.imag, x), eps * x[:, 1]**2

    for _ in range(int(round(T / dt))):
        k1 = rhs(A, x, g)
        k2 = rhs(A + dt / 2 * k1[0], x + dt / 2 * k1[1], g + dt / 2 * k1[2])
        k3 = rhs(A + dt / 2 * k2[0], x + dt / 2 * k2[1], g + dt / 2 * k2[2])
        k4 = rhs(A + dt * k3[0], x + dt * k3[1], g + dt * k3[2])
        A = A + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        x = x + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        g = g + dt / 6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
    xB = x[:, 1]
    return dict(ExB2=W @ xB**2, ExB4=W @ xB**4, Eg=W @ g, Varg=W @ g**2 - (W @ g)**2,
                qm_xB2=0.5 * np.linalg.inv(A[0].real)[1, 1])


# ------------------------------------------------------------------ S0 Born-Kontrolle
o1, o3 = lauf(1.0, 0.0, False), lauf(3.0, 0.0, False)
pr.check("S0.1", "eps=0: Bohmsches Mittel E[x_B^2](T) = QM <x_B^2>(T)",
         abs(o1["ExB2"] - o1["qm_xB2"]) < 1e-9, f"{o1['ExB2']:.12f} vs {o1['qm_xB2']:.12f}")
pr.check("S0.2", "eps=0: Bobs Ortsstatistik haengt nicht von omega_A ab (kein Signal in QM und Bohm)",
         abs(o1["ExB2"] - o3["ExB2"]) < 1e-9, f"{o1['ExB2']:.12f} vs {o3['ExB2']:.12f}")
pr.mutation("S0.2m", "Gegenprobe: Behauptung, E[x_B^2] unterscheide sich um mehr als 1e-6",
            abs(o1["ExB2"] - o3["ExB2"]) > 1e-6)

# ------------------------------------------------------------------ S1 Speicher ohne Rueckkopplung
a1, a3 = lauf(1.0, 1.0, False), lauf(3.0, 1.0, False)
a1b, a3b = lauf(1.0, 1.0, False, n=40), lauf(3.0, 1.0, False, n=40)
pr.check("S1.1", "Mittel des Speichers E[g(T)] = int <x_B^2> dt haengt nicht von omega_A ab",
         abs(a1["Eg"] - a3["Eg"]) < 1e-8, f"{a1['Eg']:.10f} vs {a3['Eg']:.10f}")
dvar = a3["Varg"] - a1["Varg"]
pr.check("S1.2", "Varianz des Speichers haengt von omega_A ab (Signal), quadraturkonvergent",
         abs(dvar) > 0.5 and abs((a3b["Varg"] - a1b["Varg"]) - dvar) < 1e-7,
         f"Var[g]: {a1['Varg']:.10f} (omega_A=1) vs {a3['Varg']:.10f} (omega_A=3)")

# QM-Referenz: Speicher als Quantenvariable, Var = int int 2 Re C(s,s')^2 mit Bobs reduziertem Zustand
X2 = P2 = np.cosh(2 * R_SQ) / 2


def C_qm(s, sp_):
    return (X2 * np.cos(s) * np.cos(sp_) + P2 * np.sin(s) * np.sin(sp_)
            + 0.5j * np.cos(s) * np.sin(sp_) - 0.5j * np.sin(s) * np.cos(sp_))


sq, wq = np.polynomial.legendre.leggauss(400)
sq, wq = (sq + 1) * 1.5, wq * 1.5
S1m, S2m = np.meshgrid(sq, sq, indexing="ij")
var_qm = float(np.sum(np.outer(wq, wq) * 2 * np.real(C_qm(S1m, S2m)**2)))
pr.check("S1.3", "QM-Speicher: Var = 3.1243 (nur Bobs reduzierter Zustand), weicht von beiden Bohm-Werten ab",
         abs(var_qm - 3.1243036722) < 1e-8 and min(abs(var_qm - a1["Varg"]), abs(var_qm - a3["Varg"])) > 1,
         f"QM {var_qm:.10f}")
pr.mutation("S1.2m", "Gegenprobe: Behauptung, die Speichervarianz sei signalfrei (Differenz < 1e-6)",
            abs(dvar) < 1e-6)

# ------------------------------------------------------------------ S2 Rueckkopplung und Gegenprobe ohne Verschraenkung
f1, f3 = lauf(1.0, 0.1, True), lauf(3.0, 0.1, True)
pr.check("S2.1", "Mit Rueckkopplung haengt Bobs eigene Ortsstatistik von omega_A ab",
         abs(f1["ExB4"] - f3["ExB4"]) > 1e-2, f"E[x_B^4]: {f1['ExB4']:.10f} vs {f3['ExB4']:.10f}")
lin = []
for eps in (1e-3, 1e-4):
    g1, g3 = lauf(1.0, eps, True), lauf(3.0, eps, True)
    lin.append((g1["ExB4"] - g3["ExB4"]) / eps)
pr.check("S2.2", "Signal ist erster Ordnung in der Kopplung (lineare Antwort Delta/eps konvergiert)",
         abs(lin[0] - lin[1]) < 0.02 * abs(lin[1]) and abs(lin[1]) > 0.5, f"Delta/eps: {lin}")
A_prod = np.eye(2, dtype=complex)
n1, n3 = lauf(1.0, 1.0, False, A0=A_prod), lauf(3.0, 1.0, False, A0=A_prod)
m1, m3 = lauf(1.0, 0.1, True, A0=A_prod), lauf(3.0, 0.1, True, A0=A_prod)
pr.check("S2.3", "Gegenprobe ohne Verschraenkung: kein Signal (Speicher und Rueckkopplung)",
         abs(n1["Varg"] - n3["Varg"]) < 1e-9 and abs(m1["ExB4"] - m3["ExB4"]) < 1e-9,
         f"{n1['Varg']:.10f} vs {n3['Varg']:.10f}; {m1['ExB4']:.10f} vs {m3['ExB4']:.10f}")
pr.mutation("S2.3m", "Gegenprobe: Behauptung eines Signals ohne Verschraenkung",
            abs(n1["Varg"] - n3["Varg"]) > 1e-6)

# ------------------------------------------------------------------ S3 exakter Taylorkern (lokaler Phasenstoss)
a, b, c, w, kap = sp.symbols("a b c omega kappa", real=True)
X0 = sp.Matrix([[a, c], [c, b]])
Y0 = sp.Matrix([[kap, 0], [0, 0]])
Om = sp.diag(w**2, w**2)
Xs, Ys, Ls = [X0], [Y0], [sp.eye(2)]
for n in range(5):
    sX, sY, sL = sp.zeros(2), sp.zeros(2), sp.zeros(2)
    for k in range(n + 1):
        bn = sp.binomial(n, k)
        sX += bn * (Xs[k] * Ys[n - k] + Ys[k] * Xs[n - k])
        sY += bn * (Xs[k] * Xs[n - k] - Ys[k] * Ys[n - k])
        sL += bn * Ys[k] * Ls[n - k]
    Xs.append(sp.expand(sX))
    Ys.append(sp.expand((Om if n == 0 else sp.zeros(2)) - sY))
    Ls.append(sp.expand(-sL))
C0 = X0.inv() / 2
koeff = [sp.simplify((Ls[n] * C0)[1, 1]) for n in range(6)]
pr.check("S3.1", "Taylorkoeffizienten 0..4 von E[x_B(0) x_B(t)] haengen nicht von kappa ab",
         all(is_zero(sp.diff(koeff[n], kap)) for n in range(5)))
pr.check("S3.2", "fuenfter Koeffizient = -10 c^2 kappa (a+b) (Verschraenkung c, Stoss kappa)",
         is_zero(koeff[5] + 10 * c**2 * kap * (a + b)), str(koeff[5]))
pr.check("S3.3", "QM: Bobs Momente <x_B^2> = (C0)_BB und Re<x_B p_B> = -(Y0 C0)_BB sind kappa-frei",
         is_zero(sp.diff(C0[1, 1], kap)) and is_zero((Y0 * C0)[1, 1]))


def korrelation(kick, t_end, dt=2e-5):
    """E[x_B(0) x_B(t)] = (Lambda(t) C0)_BB mit Lambda' = -Im(A) Lambda (linearer Fluss)."""
    A = A_INIT + 1j * kick * np.diag([1.0, 0.0])
    Lm = np.eye(2)
    Omn = np.eye(2, dtype=complex)

    def rhs(A, Lm):
        return -1j * (A @ A - Omn), -A.imag @ Lm

    for _ in range(int(round(t_end / dt))):
        k1 = rhs(A, Lm)
        k2 = rhs(A + dt / 2 * k1[0], Lm + dt / 2 * k1[1])
        k3 = rhs(A + dt / 2 * k2[0], Lm + dt / 2 * k2[1])
        k4 = rhs(A + dt * k3[0], Lm + dt * k3[1])
        A = A + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        Lm = Lm + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    return (Lm @ (np.linalg.inv(A_INIT.real) / 2))[1, 1]


an, bn_, cn, kn = float(A_INIT[0, 0].real), float(A_INIT[1, 1].real), float(A_INIT[0, 1].real), 0.7
vorhersage = -10 * cn**2 * kn * (an + bn_) / 120
quot = []
for tt in (0.1, 0.05, 0.025):
    d = (korrelation(kn, tt) - korrelation(-kn, tt)) / 2
    quot.append(d / (vorhersage * tt**5))
richardson = (4 * quot[2] - quot[1]) / 3          # Fehler O(t^2) eliminiert
pr.check("S3.4", "Numerik: antisymmetrischer Anteil von E[x_B(0)x_B(t)] / (Koeff t^5/5!) -> 1 (Fehler O(t^2), Richardson)",
         abs(richardson - 1) < 2e-3 and abs(quot[2] - 1) < abs(quot[1] - 1) < abs(quot[0] - 1),
         f"Quotienten {quot}, Richardson {richardson}")
pr.mutation("S3.4m", "Gegenprobe: Koeffizient -5 statt -10 passt nicht zur Numerik",
            abs(richardson * 2 - 1) < 2e-3)

ok = pr.finish()
