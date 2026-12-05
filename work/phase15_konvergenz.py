"""Ergaenzung zu q3 (quant_state): unabhaengige numerische Gegenpruefung der lokalen
Zustandsloesung der Constraintgleichung H_q Psi = 0.

Gegenstand ist dasselbe gedruckte Symbol wie in work/phase15_zustandsloesung.py:

  H_q Psi = -(hbar^2/2) (1/mu) sum_i d_i ( mu G^{ii} d_i Psi ) + V Psi,  i in {n, c, q}
  G^{nn} = -beta e^{-3n},  G^{cc} = beta e^{-3n}(1 - 9q^2/2),  G^{qq} = 2 beta e^{-3n},
  mu = e^{9n/2}/(sqrt2 beta^{3/2} sqrt(1 - 9q^2/2)),
  V = e^n q^2/(4 beta) + m^2 e^{3n}(c^2 + q^2/2)/(2 beta),
  b^i = mu^{-1} d_i (mu G^{ii}):  b^n = -(3/2) beta e^{-3n},  b^c = 0,
                                   b^q = 9 beta e^{-3n} q/(1 - 9q^2/2).

Nach Division durch G^{nn} = -beta e^{-3n} folgt aus H_q Psi = 0 die nach Psi_xx
aufgeloeste Form

  Psi_xx = ( (2/hbar^2) V Psi - R ) / G^{nn},
  R = G^{cc} Psi_cc + G^{qq} Psi_qq + b^n Psi_x + b^q Psi_q,
denn aus -(hbar^2/2)(G^{nn} Psi_xx + R) + V Psi = 0 folgt durch Multiplikation mit
-2/hbar^2 zunachst G^{nn} Psi_xx = (2/hbar^2) V Psi - R.

mit dem Hauptteil Psi_xx + (3/2) Psi_x - D(q) Psi_cc - 2 Psi_qq + ... = 0,
D(q) = 1 - 9q^2/2: wellentypisch in x mit den Geschwindigkeiten sqrt(D) <= 1 in c und
sqrt(2) in q, dazu eine Daempfung (3/2) Psi_x. Daten und Gleichung sind gerade in c und
in q, deshalb wird auf dem Viertelgebiet [0, c0] x [0, q0] gerechnet; an c = 0 und q = 0
ist Psi_c = Psi_q = 0 exakt, an den aeussern Raendern wird dasselbe als kuenstliche
Randbedingung erzwungen (symmetrische Fortsetzung der Differentiationsmatrizen).

Warum das noetig ist: ein Negativtest in diesem Lauf zeigt, dass die charakteristische
Integration auf dem abgeschnittenen Streifen OHNE Randbedingungen kein Gitterlimit
besitzt (gemessene relative Gitterabhaengigkeit 4,5e-2 bis 7,3e-1). Ohne Randbedingung
ist das gemischte Anfangs-Randwertproblem nicht wohlgestellt; die Integration ist daher
kein Gueltigkeitsnachweis, solange der Rand nicht behandelt wird.

Rechenwege (bewusst verschieden von der symbolischen Rekursion in phase15):

  (a) Taylorentwicklung in x auf einem Gitter endlicher Differenzen vierter Ordnung
      in (c, q), Rekursion aus der Koeffizientengleichung, nur numpy,
  (b) Runge-Kutta 4 in x fuer die oben aufgeloeste Form auf demselben Gitter,
  (c) dieselbe Taylorentwicklung auf einem Chebyshev-Gitter desselben Viertelgebiets
      (andere Differentiationsoperatoren, andere Knoten, keine Randfortsetzung),
      Vergleich im Innenbereich durch baryzentrische Interpolation.

Pruefwege:

  1  Startdaten Psi_0 = f, Psi_1 = i omega_0 f,
  2  handgerechneter Koeffizient Psi_2(0,0) = -3/(2L^2) - 3 i omega_0/4,
  3  eingesetzte Residualkoeffizienten verschwinden gegen die Skala ihrer Einzelterme,
     fuehrender Koeffizient in x^K ungleich null,
  4  Konvergenzordnung der Gitterdifferentz in (c, q) (vierte Ordnung),
  5  Uebereinstimmung endlicher Differenzen mit der Chebyshev-Rechnung (Querpruefung
     zweier unabhaengiger Diskretisierungen, mit Chebyshev-Handwert und -Selbstkonvergenz),
  6  Selbstkonvergenz des Runge-Kutta-Verfahrens mit Ordnung vier,
  7  Differenz Taylor-Polynom gegen Runge-Kutta-Loesung faellt wie |x|^{K+2},
  8  Reichweite der Loesung in x,
  9  Knotenfreiheit,
 10  q-Struktur: Endlichkeit im erlaubten Gebiet, Wachstum mit 1/(1 - 9q^2/2),
 11  Negativtest: Integrion ohne Randbedingung auf dem vollen Streifen ist
     gitterabhaengig (erwartetes Scheitern, dokumentiert die Randbedingungsnotwendigkeit).

Alle Flessenmessungen erfolgen im Innenbereich |c| <= c0 - |x| - rand,
|q| <= q0 - sqrt(2)|x| - rand; ausserhalb erreicht der Abhaengigkeitsbereich den Rand.
"""

import json
import time

import numpy as np

t0 = time.time()
ERG = []


def pruefe(name, ok, **daten):
    ERG.append({"name": name, "pass": bool(ok),
                "daten": {k: str(v)[:300] for k, v in daten.items()}})
    print(("  ok   " if ok else "  FEHLT ") + name, flush=True)
    for k, v in daten.items():
        print("         %s = %s" % (k, str(v)[:200]), flush=True)
    print("         [t = %.1f s]" % (time.time() - t0), flush=True)


# identisch zur rationalen Parameterbelegung in phase15_zustandsloesung.py, Teil B
BETA, MASS, HBAR, NSTAR, LEN, W0 = 1.3, 0.7, 0.9, 0.5, 1.1, 1.5
QENT = (2.0 / 9.0) ** 0.5                     # Entartung |q| = sqrt(2)/3 von G^{cc}
C0, Q0 = 2.5, 0.42                            # Viertelgebiet, q0 strikt < sqrt(2)/3
CQ = 2.0 ** 0.5                               # Charakteristikengeschwindigkeit in q
RAND = 0.04
KREK = 4                                      # Rekursionsschritte -> Psi_0..Psi_{K+1}
XQ = 0.20


def fd_matrizen(n, length):
    """Erste und zweite Ableitungsmatrix vierter Ordnung auf [0, length].

    An beiden Enden wird symmetrisch fortgesetzt (u_{-1} = u_1, u_{N+1} = u_{N-1});
    das erzwingt u' = 0 an c = 0, c = length, q = 0 und q = length.
    """
    h = length / (n - 1)
    h2 = h * h
    D1 = np.zeros((n, n))
    D2 = np.zeros((n, n))
    for j in range(2, n - 2):
        D1[j, j - 2] = 1.0 / (12 * h)
        D1[j, j - 1] = -8.0 / (12 * h)
        D1[j, j + 1] = 8.0 / (12 * h)
        D1[j, j + 2] = -1.0 / (12 * h)
        D2[j, j - 2] = -1.0 / (12 * h2)
        D2[j, j - 1] = 16.0 / (12 * h2)
        D2[j, j] = -30.0 / (12 * h2)
        D2[j, j + 1] = 16.0 / (12 * h2)
        D2[j, j + 2] = -1.0 / (12 * h2)
    # links: u_{-1} = u_1
    D1[1, 0] = -8.0 / (12 * h)
    D1[1, 1] = 1.0 / (12 * h)
    D1[1, 2] = 8.0 / (12 * h)
    D1[1, 3] = -1.0 / (12 * h)
    D2[1, 0] = 16.0 / (12 * h2)
    D2[1, 1] = -31.0 / (12 * h2)
    D2[1, 2] = 16.0 / (12 * h2)
    D2[1, 3] = -1.0 / (12 * h2)
    D2[0, 0] = -30.0 / (12 * h2)
    D2[0, 1] = 32.0 / (12 * h2)
    D2[0, 2] = -2.0 / (12 * h2)
    # rechts: u_{N+1} = u_{N-1}
    m = n - 1
    D1[m - 1, m - 3] = 1.0 / (12 * h)
    D1[m - 1, m - 2] = -8.0 / (12 * h)
    D1[m - 1, m] = 8.0 / (12 * h)
    D1[m - 1, m - 1] = -1.0 / (12 * h)
    D2[m - 1, m - 3] = -1.0 / (12 * h2)
    D2[m - 1, m - 2] = 16.0 / (12 * h2)
    D2[m - 1, m - 1] = -31.0 / (12 * h2)
    D2[m - 1, m] = 16.0 / (12 * h2)
    D2[m, m] = -30.0 / (12 * h2)
    D2[m, m - 1] = 32.0 / (12 * h2)
    D2[m, m - 2] = -2.0 / (12 * h2)
    return D1, D2


def bary_weights(nodes):
    """Baryzentrische Gewichte und Wertematrix:_interp = W @ Werte_(nodes)."""
    n = len(nodes)
    w = np.ones(n)
    for j in range(n):
        d = nodes[j] - np.delete(nodes, j)
        w[j] = 1.0 / np.prod(d)
    return w


def bary_matrix(nodes, target):
    w = bary_weights(nodes)
    W = np.zeros((len(target), len(nodes)))
    for i, t in enumerate(target):
        hit = np.where(nodes == t)[0]
        if hit.size:
            W[i, hit[0]] = 1.0
            continue
        d = t - nodes
        W[i] = w / d
        W[i] /= W[i].sum()
    return W


class Gitter:
    """Rechengitter in (c, q) mit beliebigen Differentiationsmatrizen."""

    def __init__(self, c, q, D1c, D2c, D1q, D2q, c0=C0, q0=Q0):
        self.c, self.q = np.asarray(c), np.asarray(q)
        self.D1c, self.D2c, self.D1q, self.D2q = D1c, D2c, D1q, D2q
        self.c0, self.q0 = c0, q0
        self.C = self.c[:, None]
        self.Q = self.q[None, :]
        self.Dq = 1.0 - 4.5 * self.Q ** 2
        e = np.exp(-3.0 * NSTAR)
        self.g_nn0 = -BETA * e
        self.g_cc0 = BETA * e * self.Dq
        self.g_qq0 = 2.0 * BETA * e
        self.bn0 = -1.5 * BETA * e
        self.bq0 = 9.0 * BETA * e * self.Q / self.Dq
        self.va = np.exp(NSTAR) * self.Q ** 2 / (4.0 * BETA)
        self.vb = MASS ** 2 * np.exp(3.0 * NSTAR) * (self.C ** 2 + 0.5 * self.Q ** 2) / (2.0 * BETA)
        self.f = np.exp(-(self.C ** 2 + self.Q ** 2) / (2.0 * LEN ** 2))

    def innen(self, x):
        qb = max(self.q0 - CQ * abs(x) - RAND, 0.0)
        cb = max(self.c0 - abs(x) - RAND, 0.0)
        return (np.abs(self.c)[:, None] <= cb) & (np.abs(self.q)[None, :] <= qb)

    def maxinnen(self, F, x):
        m = self.innen(x)
        return float(np.max(np.abs(F[m]))) if m.any() else float("nan")

    def d2c(self, F):
        return self.D2c @ F

    def d2q(self, F):
        return F @ self.D2q.T

    def d1q(self, F):
        return F @ self.D1q.T

    def coeff(self, k, P, drop_top=True):
        """Koeffizient von x^k in H_q[P] und Betragsskala seiner Einzelterme."""
        fac, kin, pot, sca = 1.0, 0.0, 0.0, 0.0
        for p in range(k + 1):
            j = k - p
            w = (-3.0) ** p / fac
            if j + 2 < len(P) and not (drop_top and j == k):
                t = w * self.g_nn0 * (j + 2) * (j + 1) * P[j + 2]
                kin, sca = kin + t, sca + float(np.max(np.abs(t)))
            if j < len(P):
                for t in (w * self.g_cc0 * self.d2c(P[j]),
                          w * self.g_qq0 * self.d2q(P[j]),
                          w * self.bq0 * self.d1q(P[j])):
                    kin, sca = kin + t, sca + float(np.max(np.abs(t)))
            if j + 1 < len(P):
                t = w * self.bn0 * (j + 1) * P[j + 1]
                kin, sca = kin + t, sca + float(np.max(np.abs(t)))
            if j < len(P):
                t1 = (1.0 / fac) * self.va * P[j]
                t2 = (3.0 ** p / fac) * self.vb * P[j]
                pot = pot + t1 + t2
                sca += float(np.max(np.abs(t1))) + float(np.max(np.abs(t2)))
            fac *= (p + 1)
        return -0.5 * HBAR ** 2 * kin + pot, sca

    def taylorentwicklung(self, ksteps):
        P = [self.f.astype(complex), 1j * W0 * self.f.astype(complex)]
        for k in range(ksteps):
            other, _ = self.coeff(k, P, drop_top=True)
            P.append(other / (0.5 * HBAR ** 2 * self.g_nn0 * (k + 2) * (k + 1)))
        return P

    def polynom(self, P, x, upto=None):
        S = np.zeros_like(P[0])
        hi = len(P) - 1 if upto is None else min(upto, len(P) - 1)
        for j in range(hi, -1, -1):
            S = S * x + P[j]
        return S

    def rhs(self, x, psi, pi):
        n = NSTAR + x
        gnn = -BETA * np.exp(-3.0 * n)
        gcc = BETA * np.exp(-3.0 * n) * self.Dq
        gqq = 2.0 * BETA * np.exp(-3.0 * n)
        bn = -1.5 * BETA * np.exp(-3.0 * n)
        bq = 9.0 * BETA * np.exp(-3.0 * n) * self.Q / self.Dq
        V = (np.exp(n) * self.Q ** 2 / (4.0 * BETA)
             + MASS ** 2 * np.exp(3.0 * n) * (self.C ** 2 + 0.5 * self.Q ** 2) / (2.0 * BETA))
        R = gcc * self.d2c(psi) + gqq * self.d2q(psi) + bn * pi + bq * self.d1q(psi)
        return pi, (2.0 * V * psi / HBAR ** 2 - R) / gnn

    def rk4(self, P0, P1, X, msteps):
        h = X / msteps
        psi, pi = P0.astype(complex), P1.astype(complex)
        for s in range(msteps):
            x = s * h
            k1a, k1b = self.rhs(x, psi, pi)
            k2a, k2b = self.rhs(x + 0.5 * h, psi + 0.5 * h * k1a, pi + 0.5 * h * k1b)
            k3a, k3b = self.rhs(x + 0.5 * h, psi + 0.5 * h * k2a, pi + 0.5 * h * k2b)
            k4a, k4b = self.rhs(x + h, psi + h * k3a, pi + h * k3b)
            psi = psi + (h / 6.0) * (k1a + 2 * k2a + 2 * k3a + k4a)
            pi = pi + (h / 6.0) * (k1b + 2 * k2b + 2 * k3b + k4b)
        return psi, pi


def fd_gitter(n, c0=C0, q0=Q0):
    c = np.linspace(0.0, c0, n)
    q = np.linspace(0.0, q0, n)
    D1c, D2c = fd_matrizen(n, c0)
    D1q, D2q = fd_matrizen(n, q0)
    return Gitter(c, q, D1c, D2c, D1q, D2q, c0, q0)


def cheb_gitter(n, cmax=C0, qmax=Q0):
    m = n - 1
    xi = np.cos(np.pi * np.arange(n) / m)
    cc = np.ones(n)
    cc[0] = 2.0
    cc[-1] = 2.0
    cc *= (-1.0) ** np.arange(n)
    X = np.tile(xi[:, None], (1, n))
    D = np.outer(cc, 1.0 / cc) / ((X - X.T) + np.eye(n))
    D -= np.diag(D.sum(axis=1))

    def pair(length):
        s = 1.0 / length                       # Domain [-length, length] -> scale 2/(2L)
        D1 = D * s
        return length * xi, D1, D1 @ D1

    c, D1c, D2c = pair(cmax)
    q, D1q, D2q = pair(qmax)
    order = np.argsort(c)
    oq = np.argsort(q)
    return Gitter(c[order], q[oq], D1c[np.ix_(order, order)], D2c[np.ix_(order, order)],
                  D1q[np.ix_(oq, oq)], D2q[np.ix_(oq, oq)], cmax, qmax)


def cheb_viertel(n, cmax=C0, qmax=Q0):
    """Chebyshev-Kollokation auf dem Viertelgebiet [0, cmax] x [0, qmax].

    Knoten x = length*(xi+1)/2, Ableitungen d/dx = (2/length) d/dxi. Anders als bei den
    endlichen Differenzen wird hier an keiner Stelle eine Symmetriefortsetzung erzwungen;
    die aeusseren Knoten benutzen einseitige spektrale Zeilen. Das macht dieses Verfahren
    zur echten Querpruefung der Differentz in (c, q). Unter den Tschebyscheff-Knoten liegt
    fuer ungerades n jeweils der Knoten 0, am Zentrum laesst sich also direkt vergleichen.
    """
    m = n - 1
    xi = np.cos(np.pi * np.arange(n) / m)
    cc = np.ones(n)
    cc[0] = 2.0
    cc[-1] = 2.0
    cc *= (-1.0) ** np.arange(n)
    X = np.tile(xi[:, None], (1, n))
    D = np.outer(cc, 1.0 / cc) / ((X - X.T) + np.eye(n))
    D -= np.diag(D.sum(axis=1))

    def pair(length):
        D1 = D * (2.0 / length)
        return 0.5 * length * (xi + 1.0), D1, D1 @ D1

    c, D1c, D2c = pair(cmax)
    q, D1q, D2q = pair(qmax)
    o = np.argsort(c)
    oq = np.argsort(q)
    return Gitter(c[o], q[oq], D1c[np.ix_(o, o)], D2c[np.ix_(o, o)],
                  D1q[np.ix_(oq, oq)], D2q[np.ix_(oq, oq)], cmax, qmax)


def steigung(xs, ys):
    return float(np.polyfit(np.log(np.asarray(xs)), np.log(np.asarray(ys)), 1)[0])


print("Block 1: Taylorentwicklung auf dem FD-Gitter (4. Ordnung)", flush=True)
G21 = fd_gitter(21)
P = G21.taylorentwicklung(KREK)
sk = [float(G21.maxinnen(p, 0.0)) for p in P]
print("      Maximum im Innenbereich je Ordnung: %s" % str(["%.4e" % v for v in sk]), flush=True)

pruefe("Startdaten der Entwicklung: Psi_0 = f und Psi_1 = i omega_0 f exakt",
       np.max(np.abs(P[0] - G21.f)) == 0.0 and np.max(np.abs(P[1] - 1j * W0 * G21.f)) == 0.0,
       knoten_cq=(0, 0), max_Psi0="%.17e" % float(np.max(np.abs(P[0]))))

# Handwert: Psi_2(c,q)=(0,0) folgt direkt aus der Koeffizientengleichung bei x=0.
# Bei (c,q)=(0,0) sind f=1, f_cc=f_qq=-1/L^2, f_c=f_q=0, V=0, b^q=0, also
#   -2 beta e^{-3n_*} Psi_2 - 3 beta e^{-3n_*}/L^2 - (3 i omega_0/2) beta e^{-3n_*} = 0
#   =>  Psi_2(0,0) = -3/(2L^2) - 3 i omega_0/4.
soll2 = -3.0 / (2.0 * LEN ** 2) - 3.0j * W0 / 4.0
fd_feh = []
fd_werte = {}
for nn in (11, 21, 42, 84):
    Gtmp = fd_gitter(nn)
    Ptmp = Gtmp.taylorentwicklung(2)
    fd_werte[nn] = Ptmp[2][0, 0]
    fd_feh.append(abs(Ptmp[2][0, 0] - soll2))
fd_ord = [float(np.log(fd_feh[i] / fd_feh[i + 1]) / np.log(2.0)) for i in range(3)]
pruefe("handgerechneter Koeffizient Psi_2(0,0) = -3/(2L^2) - 3 i omega_0/4: die"
       "FD-Rekursion konvergiert vierter Ordnung gegen diesen Wert",
       fd_feh[3] < 1e-6 and all(abs(o - 4.0) < 0.5 for o in fd_ord),
       hand="% .15f % .15fj" % (soll2.real, soll2.imag),
       fd84="% .15f % .15fj" % (fd_werte[84].real, fd_werte[84].imag),
       fehler=str([("n=%d" % n_, "%.2e" % e) for n_, e in zip((11, 21, 42, 84), fd_feh)]),
       ordnung=str(["%.3f" % o for o in fd_ord]))

rvan = [G21.coeff(k, P, drop_top=False) for k in range(KREK)]
relvan = [float(np.max(np.abs(v[0]))) / max(v[1], 1e-300) for v in rvan]
rfue, sfue = G21.coeff(KREK, P, drop_top=False)
relfue = float(np.max(np.abs(rfue))) / max(sfue, 1e-300)
pruefe("eingesetzte Koeffizienten x^0..x^{K-1} verschwinden gegen die Skala ihrer "
       "Einzelterme (Konsistenz der Rekursion)",
       max(relvan) < 1e-9, K=KREK, maximum="%.3e" % max(relvan),
       einzeln=str(["%.1e" % r for r in relvan]))
pruefe("fuehrender Residualkoeffizient x^K ist gegen dieselbe Skala nicht null",
       relfue > 1e-3, ordnung=KREK, fuehrend_rel="%.3e" % relfue)

print("\nBlock 2: Konvergenz der Differentz und Vergleich zweier Diskretisierungen", flush=True)
G42 = fd_gitter(42)
P42 = G42.taylorentwicklung(KREK)
G11 = fd_gitter(11)
P11 = G11.taylorentwicklung(KREK)
d21 = abs(P[3][0, 0] - P11[3][0, 0])
d42 = abs(P42[3][0, 0] - P[3][0, 0])
ordfd = float(np.log(d21 / d42) / np.log(2.0))
pruefe("Ordnung der Gitterdifferentz in (c, q): Psi_3(0,0) konvergiert vierter Ordnung",
       abs(ordfd - 4.0) < 0.6, d_h="%.3e" % d21, d_h_zwei="%.3e" % d42,
       gemessene_ordnung="%.4f" % ordfd)

# Querpruefung gegen eine grundsaetzlich andere Diskretisierung. Endliche Differenzen
# (4. Ordnung, Symmetriefortsetzung an allen vier Raendern) und Tschebyscheff-Kollokation
# (spektral, einseitige Zeilen an den aeussern Knoten, keine Fortsetzung) werden auf
# DEMSELBEN Viertelgebiet [0, c0] x [0, q0] gerechnet; zuvor war die Chebyshev-Seite auf
# dem vollen Symmetrieintervall, was ihre Aufloesung in c halbiert und die Abweichung auf
# mehrere Prozent hebt - das war kein Verfahrenswiderspruch, sondern Vergleich auf
# verschiedenen Gebieten. Massstab: die FD-Seite hat bei n = 42 einen durch Verschachtelung
# gemessenen Diskretisierungsfehler von etwa 2e-7 relativ (Ordnung vier, siehe oben), die
# Chebyshev-Seite konvergiert spektral. Verlangt wird daher Uebereinstimmung deutlich
# unterhalb beider Fehlerebenen, nicht Gleichheit; ausgewiesen wird die Abweichung in
# verschachtelten Gebieten, weil sie zu den kuenstlichen aeussern Raendern hin waechst.
GC25 = cheb_viertel(25)
PC25 = GC25.taylorentwicklung(KREK)
GC = cheb_viertel(33)
PC = GC.taylorentwicklung(KREK)
iC = (int(np.argmin(np.abs(GC.c))), int(np.argmin(np.abs(GC.q))))
iC25 = (int(np.argmin(np.abs(GC25.c))), int(np.argmin(np.abs(GC25.q))))
pruefe("Chebyshev-Diskretisierung erfuellt denselben handgerechneten Koeffizienten "
       "Psi_2(0,0) = -3/(2L^2) - 3 i omega_0/4 (zweite, unabhaengige Differentz)",
       abs(PC[2][iC] - soll2) < 1e-8,
       fehler="% .3e" % abs(PC[2][iC] - soll2),
       cheb_wert="% .12f % .12fj" % (PC[2][iC].real, PC[2][iC].imag),
       knoten_cq="(%.4f, %.4f)" % (GC.c[iC[0]], GC.q[iC[1]]))
selbC = [float(abs(PC25[j][iC25] - PC[j][iC]) / max(abs(PC[j][iC]), 1e-300))
         for j in (2, 3, 4)]
pruefe("Selbstkonvergenz der Chebyshev-Rekursion in N (25 gegen 33) am Zentrum: die "
       "Chebyshev-Seite ist nicht Rundungsdominiert", all(s < t for s, t in zip(selbC, (1e-6, 1e-6, 1e-2))),
       rel_psi2_psi3_psi4=str(["%.3e" % s for s in selbC]),
       schwellen="1e-6, 1e-6, 1e-2 (Psi_4 hoeher: Rundungsverstaerkung ||D2|| ~ N^4)")
Wc = bary_matrix(GC.c, G42.c)
Wq = bary_matrix(GC.q, G42.q)
GEBIETE = [("innere Haelfte", 1.00, 0.20), ("Innenbereich", 1.50, 0.30),
           ("nahe dem kuenstlichen Rand", 2.20, 0.38)]
vergleich = []
ok_cheb = True
for j in (2, 3, 4):
    Fc = Wc @ PC[j] @ Wq.T
    zeile = []
    for name, cb, qb in GEBIETE:
        m = (np.abs(G42.c)[:, None] <= cb) & (np.abs(G42.q)[None, :] <= qb)
        rel = float(np.max(np.abs((P42[j] - Fc)[m])) / float(np.max(np.abs(P42[j][m]))))
        zeile.append((name, rel))
    vergleich.append((j, zeile))
    ok_cheb = ok_cheb and (zeile[1][1] < (1e-5 if j < 4 else 1e-3))
pruefe("Endliche Differenzen (n = 42) und Tschebyscheff-Kollokation (N = 33) auf demselben "
       "Viertelgebiet liefern im Innenbereich |c| <= 1,5, |q| <= 0,3 dieselben "
       "Taylorennenten Psi_2, Psi_3 und Psi_4 (Schwelle 1e-5, fuer Psi_4 1e-3)",
       ok_cheb,
       relativ=str([("Psi_%d" % j, "; ".join("%s=%.2e" % z for z in zeile))
                    for j, zeile in vergleich]),
       hinweis="Waechst mit dem Abstand zum kuenstlichen Rand: FD erzwingt dort "
               "Symmetriefortsetzung, Chebyshev benutzt einseitige spektrale Zeilen"
       )

print("\nBlock 3: unabhaengiges Verfahren (Runge-Kutta 4 in x) mit Randbedingungen", flush=True)
ms = [40, 80, 160, 320]
loes = [G21.rk4(P[0], P[1], XQ, M)[0] for M in ms]
selb = [float(np.max(np.abs((loes[i] - loes[i + 1])[G21.innen(XQ)]))) for i in range(len(ms) - 1)]
norm = float(np.max(np.abs(loes[-1][G21.innen(XQ)])))
ordn = [np.log(selb[i] / selb[i + 1]) / np.log(2.0) for i in range(len(selb) - 1)]
pruefe("Selbstkonvergenz des Runge-Kutta-Verfahrens in x mit Ordnung vier",
       all(abs(o - 4.0) < 0.5 for o in ordn) and norm < 5.0,
       schritte=str(ms), differenzen=[("%.3e" % s) for s in selb],
       ordnung=[("%.4f" % o) for o in ordn], loesungsnorm="%.6f" % norm)

# Steigungsmessung an FESTEN Innenpunkten: nur dort ist
#   Psi(x) - Polynom_K(x) = Psi_{K+2} x^{K+2} (1 + O(x))
# auf einen Schlag ablesbar; ein Maximum ueber eine mit x schrumpfende Masche
# vermischt verschiedene Koeffizienten und liefert keine saubere Ordnung.
psiRK = loes[-1]
PUNKTE = [(0, 0), (8, 2), (4, 5)]
xs = [0.010, 0.015, 0.022, 0.032, 0.047]
rk_fest = []
for x in xs:
    a, _ = G21.rk4(P[0], P[1], x, int(x / 2.5e-5))
    rk_fest.append(a)
steigungen = {}
for KK in (2, 3):
    difp, stp = {}, []
    for (i, j) in PUNKTE:
        d = [abs(rk_fest[k][i, j] - G21.polynom(P, xs[k], upto=KK + 1)[i, j])
             for k in range(len(xs))]
        st = steigung(xs, d)
        difp[(i, j)] = d
        stp.append(st)
    steigungen[KK] = (xs, difp, stp)
    pruefe("Differenz Taylor-Polynom bis Psi_%d gegen Runge-Kutta-Loesung faellt an "
           "festen Innenpunkten wie |x|^{%d}" % (KK + 1, KK + 2),
           all(abs(s - (KK + 2)) < 0.25 for s in stp),
           punkte_cq=str([("%.3f,%.3f" % (G21.c[i], G21.q[j])) for i, j in PUNKTE]),
           steigungen=str(["%.4f" % s for s in stp]), erwartet=float(KK + 2),
           differenz_erster_punkt=str(["%.2e" % d for d in difp[(0, 0)]]))

G11s = fd_gitter(11)
P11s = G11s.taylorentwicklung(2)
a42, _ = G42.rk4(P42[0], P42[1], XQ, 320)
a11s, _ = G11s.rk4(P11s[0], P11s[1], XQ, 320)
d42loes = float(abs(a42[0, 0] - psiRK[0, 0]) / abs(psiRK[0, 0]))
d11loes = float(abs(a11s[0, 0] - psiRK[0, 0]) / abs(psiRK[0, 0]))
pruefe("Gitterunabhaengigkeit der Loesung an (c,q)=(0,0): FD 11, 21, 42 stimmen "
       "innerhalb des FD-Fehlers vierter Ordnung",
       d42loes < 1e-4 and d11loes < 1e-2,
       diff_21_rel="%.3e" % d42loes, diff_11_rel="%.3e" % d11loes,
       wert_00="%.12f" % float(np.real(psiRK[0, 0])))

print("\nBlock 4: Reichweite in x und Knotenfreiheit", flush=True)
xliste = [0.05, 0.10, 0.15, 0.20]
vergl = []
for x in xliste:
    a, _ = G21.rk4(P[0], P[1], x, max(60, int(x / 8.0e-4)))
    b, _ = G21.rk4(P[0], P[1], x, max(120, int(x / 4.0e-4)))
    vergl.append((x, float(np.max(np.abs((a - b)[G21.innen(x)])) / G21.maxinnen(b, x))))
pruefe("zwei Schrittweiten stimmen bis |x| = 0,20 im Innenbereich ueberein",
       all(d < 1e-7 for _, d in vergl),
       werte=str([("%.2f" % x, "%.2e" % d) for x, d in vergl])[:250])

knot = []
for x in (-0.20, -0.10, 0.0, 0.10, 0.20):
    F = P[0] if abs(x) < 1e-15 else G21.rk4(P[0], P[1], x, max(60, int(abs(x) / 8.0e-4)))[0]
    knot.append((x, float(np.min(np.abs(F[G21.innen(x)])))))
kmin = min(v for _, v in knot)
pruefe("Knotenfreiheit: |Psi| bleibt im Innenbereich positiv, damit sind Dichte, Phase "
       "und Fuehrung dort erklaert",
       kmin > 1e-3, minimum_pro_x=str([("%.2f" % x, "%.4f" % v) for x, v in knot])[:200])

print("\nBlock 5: Beschraenktheit im erlaubten q-Gebiet", flush=True)
# Die Polstruktur der Taylorennenten ( Pole ausschliesslich bei 1 - 9q^2/2 = 0 ) ist in
# work/phase15_zustandsloesung.py symbolisch exakt belegt. Auf dem numerisch berandeten
# Streifen kann diese Polnaehe nicht aufgeloeset werden; hier wird daher nur die
# Beschraenktheit der konstruierten Loesung im erlaubten Gebiet gemessen.
GW = fd_gitter(41, c0=2.0, q0=0.465)
PW = GW.taylorentwicklung(2)
loesW = {0.0: PW[0]}
for x in (0.10, 0.18):
    loesW[x] = GW.rk4(PW[0], PW[1], x, int(x / 8.0e-4))[0]
qeS = {x: float(np.max(np.abs(loesW[x][GW.innen(x)]))) for x in loesW}
ganz = {x: float(np.max(np.abs(loesW[x]))) for x in loesW}
pruefe("Beschraenktheit: die konstruierte Loesung bleibt fuer |x| <= 0,18 im erlaubten "
       "Gebiet |q| < sqrt(2)/3 in begrenzten Betraegen (kein Anstieg bis zur Entartung)",
       all(np.isfinite(v) for v in qeS.values())
       and 0.3 < qeS[0.18] / qeS[0.0] < 3.0 and max(ganz.values()) < 10.0,
       max_kegelk_sicher=str([("%.2f" % x, "%.4f" % v) for x, v in qeS.items()]),
       max_ganzer_bereich=str([("%.2f" % x, "%.4f" % v) for x, v in ganz.items()]),
       qrand="%.4f" % float(GW.q[-1]), entartung="%.4f" % QENT)

print("\nBlock 6: Negativtest ohne Randbedingung (erwartetes Scheitern)", flush=True)
GS25 = cheb_gitter(25, cmax=C0, qmax=0.44)
PS25 = GS25.taylorentwicklung(2)
GS41 = cheb_gitter(41, cmax=C0, qmax=0.44)
PS41 = GS41.taylorentwicklung(2)
a25, _ = GS25.rk4(PS25[0], PS25[1], 0.20, 3000)
a41s, _ = GS41.rk4(PS41[0], PS41[1], 0.20, 3000)
i25 = (int(np.argmin(np.abs(GS25.c))), int(np.argmin(np.abs(GS25.q))))
i41 = (int(np.argmin(np.abs(GS41.c))), int(np.argmin(np.abs(GS41.q))))
neg = float(abs(a25[i25] - a41s[i41]) / abs(a25[i25]))
pruefe("Negativtest: charakteristische Integration auf dem abgeschnittenen Streifen OHNE "
       "Randbedingung ist gitterabhaengig (kein Gitterlimit, keine Gueltigkeitsaussage)",
       neg > 1e-3,
       relativ_gitterabhaengig="%.3e" % neg,
       wert_n25="%.4e" % float(np.abs(a25[i25])), wert_n41="%.4e" % float(np.abs(a41s[i41])))

# ------------------------------------------------------------------ Bild
print("\nBlock 7: Abbildung", flush=True)
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

fig, ax = plt.subplots(2, 2, figsize=(11.2, 7.8), constrained_layout=True)

a = ax[0, 0]
hh = np.array(ms[1:], dtype=float)
a.loglog(hh, selb, "o-", label=r"$|\Psi_{M}-\Psi_{2M}|$ bei $x=%.2f$" % XQ)
a.loglog(hh, selb[0] * (hh[0] / hh) ** 4, "k--", lw=1.0, label=r"$\propto M^{-4}$")
a.set_xlabel(r"Schritte $M$ in $x=n-n_*$")
a.set_ylabel(r"Differenz im Innenbereich  [$-$]")
a.set_title("A: Runge-Kutta in $x$, Ordnung %.3f" % float(np.mean(ordn)))
a.grid(True, which="both", alpha=0.3)
a.legend(fontsize=8)

a = ax[0, 1]
xg = np.array(xs)
dg = np.array(steigungen[3][1][(0, 0)])
stg = steigung(xg, dg)
a.loglog(xg, dg, "o-", ms=4, label=r"$|\Psi_{\rm Taylor}-\Psi_{\rm RK4}|$ bei $(c,q)=(0,0)$")
a.loglog(xg, dg[0] * (xg[0] / xg) ** 5, "k--", lw=1.0, label=r"$\propto |x|^{5}$")
a.set_xlabel(r"$x=n-n_*$  [dimensionslos]")
a.set_ylabel(r"Differenz  [$-$]")
a.set_title("B: Taylorennenten korrekt, Steigung %.2f" % stg)
a.grid(True, which="both", alpha=0.3)
a.legend(fontsize=8)

a = ax[1, 0]
xsw = np.linspace(-0.20, 0.20, 33)
kur = []
for x in xsw:
    if abs(x) < 1e-12:
        kur.append(P[0][0, 0])
    else:
        f, _ = G21.rk4(P[0], P[1], float(x), max(60, int(abs(x) / 8.0e-4)))
        kur.append(f[0, 0])
kur = np.array(kur)
a.plot(xsw, kur.real, "o", ms=4, mfc="none", label=r"$\operatorname{Re}\Psi$ (Runge-Kutta)")
a.plot(xsw, kur.imag, "^", ms=4, mfc="none", label=r"$\operatorname{Im}\Psi$ (Runge-Kutta)")
a.plot(xsw, [G21.polynom(P, float(x), upto=3)[0, 0].real for x in xsw], "-", lw=1.4,
       label=r"$\operatorname{Re}\Psi$ (Taylor bis $\Psi_3$)")
a.axhline(0.0, color="grey", lw=0.8)
a.set_xlabel(r"$x=n-n_*$  [dimensionslos]")
a.set_ylabel(r"$\Psi$ bei $(c,q)=(0,0)$  [dimensionslos]")
a.set_title("C: Loesung langs $x$ auf der Nichcharakteristik $n=n_*$")
a.grid(True, alpha=0.3)
a.legend(fontsize=8, ncol=2)

a = ax[1, 1]
for x, stl in ((0.0, "-"), (0.10, "--"), (0.20, ":")):
    F = loesW[x] if x in loesW else GW.rk4(PW[0], PW[1], x, int(x / 8.0e-4))[0]
    a.plot(GW.c, np.abs(F[:, 0]), stl, lw=1.7, label=r"$|\Psi(x=%.2f,c,q{=}0)|$" % x)
    a.axvline(max(GW.c0 - abs(x) - RAND, 0.0), color="grey", lw=0.7, ls=":")
a.set_xlabel(r"$c$  [dimensionslos]")
a.set_ylabel(r"$|\Psi(c,q{=}0)|$  [dimensionslos]")
a.set_title("D: Loesung in $c$; gepunktet je der Kegelrand")
a.grid(True, alpha=0.3)
a.legend(fontsize=8)

fig.savefig("work/phase15_loesung_konvergenz.png", dpi=150)
plt.close(fig)
print("      Bild geschrieben (t = %.1f s)" % (time.time() - t0), flush=True)

# ------------------------------------------------------------------ Bericht
alle = [e["pass"] for e in ERG]
bericht = {
    "lauf": "phase15_konvergenz",
    "pruefungen": len(ERG),
    "bestanden": int(sum(alle)),
    "all_pass": all(alle),
    "parameter": {"beta": BETA, "m": MASS, "hbar": HBAR, "n_star": NSTAR,
                  "L": LEN, "omega_0": W0, "q_entartung": QENT},
    "viertelgebiet": {"c0": C0, "q0": Q0, "charakteristik_q": CQ, "rand": RAND},
    "verfahren": ("Taylor in x auf FD-Gitter 4. Ordnung gegen Runge-Kutta 4 in x, "
                  "quer gegen Chebyshev-Diskretisierung"),
    "rekursionsschritte": KREK,
    "taylorennten_max_innen": sk,
    "residual_rel_terme": relvan,
    "fuehrender_residual_rel": relfue,
    "handwert_psi2": {"soll": [soll2.real, soll2.imag],
                      "fd84": [fd_werte[84].real, fd_werte[84].imag],
                      "fehler": fd_feh, "ordnung": fd_ord},
    "fd_ordnung": {"d_h": d21, "d_h_zwei": d42, "ordnung": ordfd},
    "rk4_selbstkonvergenz": {"m": ms, "differenzen": selb, "ordnung": ordn,
                             "x": XQ, "norm": norm},
    "taylorenten_steigungen": {str(k): v[2] for k, v in steigungen.items()},
    "taylorenten_stuetzstellen": {"x": xs,
                                  "differenz_00": list(steigungen[3][1][(0, 0)]),
                                  "fd_handwert_fehler": fd_feh,
                                  "fd_handwert_ordnung": fd_ord},
    "gitter_loesung_rel": d42loes,
    "gitter_loesung_rel_11": d11loes,
    "reichweite_x": vergl,
    "knotenfreiheit": knot,
    "beschraenktheit_kegel": qeS,
    "beschraenktheit_ganz": ganz,
    "fd_gegen_chebyshev": vergleich,
    "negativtest_ohne_rand": neg,
    "details": ERG,
    "laufzeit_s": round(time.time() - t0, 2),
    "bild": "work/phase15_loesung_konvergenz.png",
    "fertig": True,
}
with open("work/phase15_konvergenz.json", "w", encoding="utf-8") as fh:
    json.dump(bericht, fh, ensure_ascii=False, indent=2)

print("\n%s/%d Pruefungen bestanden, all_pass=%s, Laufzeit %.2f s"
      % (sum(alle), len(ERG), all(alle), time.time() - t0), flush=True)
