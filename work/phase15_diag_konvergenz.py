"""Diagnose zu work/phase15_konvergenz.py: Woher stammt die Abweichung zwischen
Taylor-Polynom und Runge-Kutta-Loesung, und wie verteilen sich die Taylorennenten?

Nur Diagnose, kein Pflichtbeleg.
"""
import importlib.util
import numpy as np

spec = importlib.util.spec_from_file_location("p15k", "work/phase15_konvergenz.py")
m = importlib.util.module_from_spec(spec)
import sys
sys.argv = ["x"]
# Modul bis vor den Pruefblock laden: wir bauen die Objekte selbst nach
src = open("work/phase15_konvergenz.py", encoding="utf-8").read()
head = src.split('print("Block 1:')[0]
exec(compile(head, "head", "exec"), m.__dict__)

G = m.fd_gitter(21)
P = G.taylorentwicklung(m.KREK)
print("Knoten: c[0..3] =", np.round(G.c[:4], 5), " q[0..3] =", np.round(G.q[:4], 5))
print("max |Psi_k| ueber x=0-Innenbereich:",
      ["%.4e" % G.maxinnen(p, 0.0) for p in P])
print("max |Psi_k| ueber x=0.17-Innenbereich:",
      ["%.4e" % G.maxinnen(p, 0.17) for p in P])
for k in range(len(P)):
    idx = np.unravel_index(np.argmax(np.abs(P[k] * G.innen(0.17))), P[k].shape)
    print("  Psi_%d: Maximum im Innenbereich bei (c,q) = (%.3f, %.3f), Betrag %.4e"
          % (k, G.c[idx[0]], G.q[idx[1]], abs(P[k][idx])))

for x in (0.05, 0.10, 0.17):
    a, _ = G.rk4(P[0], P[1], x, max(60, int(x / 8.0e-4)))
    msk = G.innen(x)
    d2 = np.abs(a - G.polynom(P, x, upto=2))
    d3 = np.abs(a - G.polynom(P, x, upto=3))
    i2 = np.unravel_index(np.argmax(d2 * msk), d2.shape)
    i3 = np.unravel_index(np.argmax(d3 * msk), d3.shape)
    print("\nx = %.2f   (max ueber Innenbereich, Norm %.4f)"
          % (x, G.maxinnen(a, x)))
    print("  |a - poly_2| max = %.4e bei (c,q)=(%.3f,%.3f);  |Psi_3|x^3 = %.4e an dieser Stelle"
          % (d2[i2], G.c[i2[0]], G.q[i2[1]], abs(P[3][i2]) * x ** 3))
    print("  |a - poly_3| max = %.4e bei (c,q)=(%.3f,%.3f);  |Psi_4|x^4 = %.4e an dieser Stelle"
          % (d3[i3], G.c[i3[0]], G.q[i3[1]], abs(P[4][i3]) * x ** 4))
    # Koeffizientenreihe der Differenz: (a - poly_2)/x^3 sollte gegen Psi_3 streben
    r3 = (a - G.polynom(P, x, upto=2)) / x ** 3
    print("  (a-poly_2)/x^3 : Max %s   an (0,0): %s   Psi_3 an (0,0): %s"
          % (np.array2string(np.array([G.maxinnen(r3, x)]), precision=4),
             np.round(r3[0, 0], 6), np.round(P[3][0, 0], 6)))
    r4 = (a - G.polynom(P, x, upto=3)) / x ** 4
    print("  (a-poly_3)/x^4 : Max %s   an (0,0): %s   Psi_4 an (0,0): %s"
          % (np.array2string(np.array([G.maxinnen(r4, x)]), precision=4),
             np.round(r4[0, 0], 6), np.round(P[4][0, 0], 6)))

# Handwert-Fehler der FD-Discretisierung mit Gitterverfeinerung
soll2 = -3.0 / (2.0 * m.LEN ** 2) - 3.0j * m.W0 / 4.0
werte = {}
for n in (11, 21, 42, 84):
    Gn = m.fd_gitter(n)
    Pn = Gn.taylorentwicklung(2)
    werte[n] = Pn[2][0, 0]
    print("FD n=%3d : Psi_2(0,0) = %.15f  Fehler %.3e" % (n, werte[n].real, abs(werte[n] - soll2)))
e11 = abs(werte[11] - soll2)
e21 = abs(werte[21] - soll2)
e42 = abs(werte[42] - soll2)
e84 = abs(werte[84] - soll2)
print("Ordnung gegen Handwert: %.3f, %.3f, %.3f"
      % (np.log(e11 / e21) / np.log(2), np.log(e21 / e42) / np.log(2),
         np.log(e42 / e84) / np.log(2)))

# Chebyshev gegen FD an (0,0)
GC = m.cheb_gitter(49)
PC = GC.taylorentwicklung(3)
i0 = (int(np.argmin(np.abs(GC.c))), int(np.argmin(np.abs(GC.q))))
print("Cheb49 Psi_2(0,0) = %.15f (Fehler %.3e)"
      % (PC[2][i0].real, abs(PC[2][i0] - soll2)))
GC25 = m.cheb_gitter(25)
PC25 = GC25.taylorentwicklung(3)
i0 = (int(np.argmin(np.abs(GC25.c))), int(np.argmin(np.abs(GC25.q))))
print("Cheb25 Psi_2(0,0) = %.15f (Fehler %.3e)"
      % (PC25[2][i0].real, abs(PC25[2][i0] - soll2)))
