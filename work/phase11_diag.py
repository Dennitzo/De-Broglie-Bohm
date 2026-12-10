"""Kurze Diagnose zu Block 5 von work/phase11_umfang.py.

Vergleich bei A ungleich null:
  (a) direkte mpmath-Quadratur von (e^{3n}/β)<e^{3As}V(c-3Aq/2+qs)>,
  (b) manuell aufgeteilter Besselausdruck mit den expliziten Ableitungen
      I0' = I1, I0'' = (I0+I2)/2, I0''' = (3I1+I3)/4, I0'''' = (3I0+4I2+I4)/8,
  (c) der aus sympy lambdifizierten Ausdruck.

Nur (b) gegen (a) prüft die Identität; (c) gegen (b) prüft die Auswertung.
"""

import mpmath as mp

mp.mp.dps = 50
import sympy as sp

# Daten
Av = mp.mpf("1") / 20
cw = mp.mpf("3") / 4
qw = mp.mpf("2") / 5
nv = mp.mpf("1") / 2
bv = mp.mpf("3") / 2
m2 = mp.mpf("49") / 100
lam = mp.mpf("1") / 5

cs = cw - mp.mpf("1.5") * Av * qw
z = 3 * Av

# (a) Quadratur
def integrand(t):
    st = mp.sin(t)
    y = cs + qw * st
    return mp.e ** (3 * Av * st) * (mp.mpf("0.5") * m2 * y ** 2 + lam * y ** 4 / 24)


wert_quad = mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi)
wert_quad = mp.e ** (3 * nv) / bv * wert_quad

# (b) manueller Besselausdruck
I0 = mp.besseli(0, z)
I1 = mp.besseli(1, z)
I2 = mp.besseli(2, z)
I3 = mp.besseli(3, z)
I4 = mp.besseli(4, z)
M = [I0,
     I1,
     (I0 + I2) / 2,
     (3 * I1 + I3) / 4,
     (3 * I0 + 4 * I2 + I4) / 8]


def binom(n, k):
    return mp.mpf(sp.binomial(n, k))


summe = mp.mpf("0")
for k, ak in ((2, mp.mpf("0.5") * m2), (4, lam / 24)):
    inner = mp.mpf("0")
    for j in range(k + 1):
        inner += binom(k, j) * cs ** (k - j) * qw ** j * M[j]
    summe += ak * inner
wert_manuell = mp.e ** (3 * nv) / bv * summe

# (c) sympy-lambdifiziert
th = sp.symbols("theta", real=True)
s = sp.sin(th)
A, c, q, n, beta, m, ll = sp.symbols("A c q n beta m lambda", real=True)
csA = c - sp.Rational(3, 2) * A * q
Hform = sp.exp(3 * n) / beta * sum(
    sp.binomial(k, j) * csA ** (k - j) * q ** j * ak
    * sp.diff(sp.besseli(0, sp.Symbol("z")), (sp.Symbol("z"), j)).subs(sp.Symbol("z"), 3 * A)
    for k, ak in ((2, sp.Rational(1, 2) * m ** 2), (4, sp.Rational(1, 24) * ll))
    for j in range(k + 1))
f = sp.lambdify((A, c, q, n, beta, m, ll), Hform, modules="mpmath")
wert_lamb = f(Av, cw, qw, nv, bv, m2, lam)

print("A =", mp.nstr(Av, 10), " z = 3A =", mp.nstr(z, 10), flush=True)
print("(a) Quadratur       :", mp.nstr(wert_quad, 30), flush=True)
print("(b) manuell Bessel  :", mp.nstr(wert_manuell, 30), flush=True)
print("(c) lambdifiziert   :", mp.nstr(wert_lamb, 30), flush=True)
print("rel (b)/(a)         :", mp.nstr(wert_manuell / wert_quad, 12), flush=True)
print("rel (c)/(a)         :", mp.nstr(wert_lamb / wert_quad, 12), flush=True)
print("rel (c)/(b)         :", mp.nstr(wert_lamb / wert_manuell, 12), flush=True)
print("Momentverhaeltnis M2/I0:", mp.nstr(M[2] / M[0], 12), flush=True)
print("Quadratur-Moment <s^2 e^{zs}>:",
      mp.nstr(mp.quad(lambda t: mp.sin(t) ** 2 * mp.e ** (z * mp.sin(t)),
                      [0, 2 * mp.pi]) / (2 * mp.pi), 12), flush=True)
print("Quadratur-Moment <s^4 e^{zs}>:",
      mp.nstr(mp.quad(lambda t: mp.sin(t) ** 4 * mp.e ** (z * mp.sin(t)),
                      [0, 2 * mp.pi]) / (2 * mp.pi), 12), flush=True)
print("M4                    :", mp.nstr(M[4], 12), flush=True)
