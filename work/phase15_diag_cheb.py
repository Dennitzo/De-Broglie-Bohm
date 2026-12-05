"""Diagnose (kein Pflichtbeleg): Woher stammt die Differenz FD gegen Chebyshev?

Es wird nur der Definitionsanteil von work/phase15_konvergenz.py ausgefuehrt
(imports, Matrizen, Gitterklasse), danach werden verglichen:

  (1) Chebyshev-Handwert am Zentrum (0,0) fuer Psi_2, Psi_3, Psi_4,
  (2) Chebyshev-Selbstkonvergenz N = 25, 33, 41 am Zentrum,
  (3) FD-Selbstkonvergenz n = 21, 42, 84 in verschachtelten Gebieten,
  (4) FD gegen Chebyshev in denselben verschachtelten Gebieten,
  (5) Chebyshev auf dem Symmetrie-Viertelgebiet [0, c0] x [0, q0] gegen FD.

Zweck: Prüfumfang und Schwelle fuer die Querpruefung im Hauptskript
sachlich begruendet festlegen statt zu raten.
"""

import time

import numpy as np

t0 = time.time()
PFAD = "work/phase15_konvergenz.py"
src = open(PFAD, encoding="utf-8").read()
head = src.split('print("Block 1')[0]
ns = {"__name__": "diag"}
exec(compile(head, PFAD, "exec"), ns)

fd_gitter = ns["fd_gitter"]
cheb_gitter = ns["cheb_gitter"]
bary_matrix = ns["bary_matrix"]
Gitter = ns["Gitter"]
C0, Q0, KREK = ns["C0"], ns["Q0"], ns["KREK"]
LEN, W0 = ns["LEN"], ns["W0"]

soll2 = -3.0 / (2.0 * LEN ** 2) - 3.0j * W0 / 4.0
REG = [("Zentrum", 0.0, 0.0), ("klein", 0.60, 0.12), ("mittel", 1.00, 0.20),
       ("gross", 1.50, 0.30), ("randnah", 2.20, 0.38)]


def mask(G, cb, qb):
    return (np.abs(G.c)[:, None] <= cb) & (np.abs(G.q)[None, :] <= qb)


print("=== (1) und (2): Chebyshev am Zentrum, Selbstkonvergenz in N ===", flush=True)
zent = {}
for N in (17, 25, 33, 41):
    GC = cheb_gitter(N)
    PC = GC.taylorentwicklung(KREK)
    ic, iq = int(np.argmin(np.abs(GC.c))), int(np.argmin(np.abs(GC.q)))
    zent[N] = [PC[j][ic, iq] for j in (2, 3, 4)]
    print("  N=%2d  Psi2=(% .12f% .12fj)  |Psi2-Hand|=%.3e   Psi3=(% .6e% .6ej)  "
          "Psi4=(% .6e% .6ej)  [t=%.1fs]"
          % (N, zent[N][0].real, zent[N][0].imag, abs(zent[N][0] - soll2),
             zent[N][1].real, zent[N][1].imag, zent[N][2].real, zent[N][2].imag,
             time.time() - t0), flush=True)
for Na, Nb in ((17, 25), (25, 33), (33, 41)):
    print("  Selbstkonv. %2d->%2d: rel Psi2=%.3e Psi3=%.3e Psi4=%.3e"
          % (Na, Nb,
             abs(zent[Na][0] - zent[Nb][0]) / abs(zent[Nb][0]),
             abs(zent[Na][1] - zent[Nb][1]) / max(abs(zent[Nb][1]), 1e-300),
             abs(zent[Na][2] - zent[Nb][2]) / max(abs(zent[Nb][2]), 1e-300)), flush=True)

print("\n=== (3) und (4): FD-Selbstkonvergenz und FD gegen Chebyshev, verschachtelt ===",
      flush=True)
# Verschachtelte FD-Gitter: n = 21, 41, 81 haben gemeinsame Knoten (h = c0/20, c0/40,
# c0/80), der Grob-Fein-Vergleich läuft deshalb ohne Interpolation.
FDs = {}
for n in (21, 41, 81):
    G = fd_gitter(n)
    FDs[n] = (G, G.taylorentwicklung(KREK))
G42, P42 = FDs[81]
GC25 = cheb_gitter(25)
PC25 = GC25.taylorentwicklung(KREK)
Wc = bary_matrix(GC25.c, G42.c)
Wq = bary_matrix(GC25.q, G42.q)
PCi = [Wc @ PC25[j] @ Wq.T for j in range(len(PC25))]

for j in (2, 3, 4):
    for name, cb, qb in REG:
        m = mask(G42, cb, qb)
        scale = float(np.max(np.abs(P42[j][m])))
        # FD 21 gegen FD 41: Werte auf gemeinsamen Knoten (Jeder zweite Knoten)
        m41 = mask(FDs[41][0], cb, qb)
        idx = np.arange(0, 81, 4)              # Knoten von n=21 auf dem n=81-Gitter
        id2 = np.arange(0, 81, 2)              # Knoten von n=41 auf dem n=81-Gitter
        P21f = FDs[21][1][j]
        m21 = mask(FDs[21][0], cb, qb)
        dfd = float(np.max(np.abs((P21f - P42[j][np.ix_(idx, idx)])[m21])))
        d41 = float(np.max(np.abs((FDs[41][1][j] - P42[j][np.ix_(id2, id2)])[m41])))
        dch = float(np.max(np.abs((P42[j] - PCi[j])[m])))
        print("  Psi_%d  %-8s |c|<=%.1f |q|<=%.2f   FD21-81 rel=%.3e  FD41-81 rel=%.3e  "
              "FD81-Cheb25 rel=%.3e" % (j, name, cb, qb, dfd / max(scale, 1e-300),
                                        d41 / max(scale, 1e-300), dch / max(scale, 1e-300)),
              flush=True)
    print("", flush=True)

print("=== (5) Chebyshev auf dem Viertelgebiet [0,c0]x[0,q0] gegen FD ===", flush=True)


def cheb_viertel(n, cmax=C0, qmax=Q0):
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
        # x = length*(xi+1)/2 auf [0, length]  =>  d/dx = (2/length) d/dxi
        D1 = D * (2.0 / length)
        return 0.5 * length * (xi + 1.0), D1, D1 @ D1

    c, D1c, D2c = pair(cmax)
    q, D1q, D2q = pair(qmax)
    o = np.argsort(c)
    oq = np.argsort(q)
    return Gitter(c[o], q[oq], D1c[np.ix_(o, o)], D2c[np.ix_(o, o)],
                  D1q[np.ix_(oq, oq)], D2q[np.ix_(oq, oq)], cmax, qmax)


for N in (25, 33, 41):
    GV = cheb_viertel(N)
    PV = GV.taylorentwicklung(KREK)
    WcV = bary_matrix(GV.c, G42.c)
    WqV = bary_matrix(GV.q, G42.q)
    for j in (2, 3, 4):
        PV_i = WcV @ PV[j] @ WqV.T
        aus = []
        for name, cb, qb in REG[:4]:
            m = mask(G42, cb, qb)
            scale = float(np.max(np.abs(P42[j][m])))
            d = float(np.max(np.abs((P42[j] - PV_i)[m])))
            aus.append("%s=%.2e" % (name, d / max(scale, 1e-300)))
        print("  Viertel-Cheb N=%2d gegen FD42: Psi_%d  %s" % (N, j, "  ".join(aus)),
              flush=True)
    ic, iq = int(np.argmin(np.abs(GV.c))), int(np.argmin(np.abs(GV.q)))
    print("     Handwert Psi2 am c-Rand (c=0,q=0): % .12e (|c=0 ist Rand des Viertelgebiets)"
          % abs(PV[2][ic, iq] - soll2), flush=True)

print("\nDiagnose fertig nach %.1f s" % (time.time() - t0), flush=True)
