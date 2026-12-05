"""Symbolische Vorabprobe der nichtadiabatischen Kopplungen mit der korrigierten Breite.

Die Hauptrechnung verwendet fuer die instantanen Eigenfunktionen der Uhr eine
Breite, die nicht dieloeschende Breite des c^2-Koeffizienten ist. Diese Probe
setzt die korrigierte Breite sigma = sqrt(hbar beta/m) e^{-3n/2} ein und misst
A_00, A_01, A_02 und B_00, damit die spaeteren Aussagen der Hauptrechnung
vorzeichenrichtig formuliert werden koennen.
"""

import time

import sympy as sp

T0 = time.time()
n, c = sp.symbols("n c", real=True)
beta, m, hbar = sp.symbols("beta m hbar", positive=True)

sig = sp.sqrt(hbar * beta / m) * sp.exp(-sp.Rational(3, 2) * n)
omega = sp.simplify(sp.diff(sig, n) / sig)
print("sigma =", sig, " omega = sigma'/sigma =", omega, flush=True)

chi0 = (sp.pi * sig ** 2) ** sp.Rational(-1, 4) * sp.exp(-c ** 2 / (2 * sig ** 2))
chi1 = (sp.pi * sig ** 2) ** sp.Rational(-1, 4) * sp.sqrt(2) * c / sig * sp.exp(-c ** 2 / (2 * sig ** 2))
chi2 = (sp.pi * sig ** 2) ** sp.Rational(-1, 4) * (1 / sp.sqrt(2)) * (2 * c ** 2 / sig ** 2 - 1) * sp.exp(-c ** 2 / (2 * sig ** 2))

for name, f in (("norm0", chi0 ** 2), ("orth01", chi0 * chi1), ("orth02", chi0 * chi2)):
    print(name, "=", sp.simplify(sp.integrate(f, (c, -sp.oo, sp.oo))), "(%.1f s)" % (time.time() - T0), flush=True)

A00 = sp.simplify(sp.integrate(chi0 * sp.diff(chi0, n), (c, -sp.oo, sp.oo)))
print("A00 =", A00, "(%.1f s)" % (time.time() - T0), flush=True)
A01 = sp.simplify(sp.integrate(chi0 * sp.diff(chi1, n), (c, -sp.oo, sp.oo)))
print("A01 =", A01, "(%.1f s)" % (time.time() - T0), flush=True)
A02 = sp.simplify(sp.integrate(chi0 * sp.diff(chi2, n), (c, -sp.oo, sp.oo)))
print("A02 =", A02, "(%.1f s)" % (time.time() - T0), flush=True)
B00 = sp.simplify(sp.integrate(chi0 * sp.diff(chi0, n, 2), (c, -sp.oo, sp.oo)))
print("B00 =", B00, "(%.1f s)" % (time.time() - T0), flush=True)

print("Vergleich A02 mit -omega/sqrt(2):", sp.simplify(A02 + omega / sp.sqrt(2)), flush=True)
print("Vergleich A02 mit +omega/sqrt(2):", sp.simplify(A02 - omega / sp.sqrt(2)), flush=True)
print("Vergleich B00 mit -omega^2/2:", sp.simplify(B00 + omega ** 2 / 2), flush=True)
print("A02 numerisch (beta=m=hbar=1):", sp.N(A02.subs({beta: 1, m: 1, hbar: 1, n: 0}), 12), flush=True)
print("3*sqrt(2)/4 =", sp.N(3 * sp.sqrt(2) / 4, 12), flush=True)
print("Fertig nach %.1f s" % (time.time() - T0))
