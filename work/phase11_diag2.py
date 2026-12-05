"""Mikrodiagnose: warum die lambdifizierte Besselform von der Quadratur abweicht.

Vergleich für j = 0..4:
  (i)  sympys Ausdruck für ∂_z^j I_0(z),
  (ii) dessen numerischer Wert über sp.lambdify(modules="mpmath"),
  (iii) Wert über sp.N,
  (iv) Wert der Verschiebungsformel 2^-j Σ_m C(j,m) I_{|j-2m|}(z).
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40
z = sp.symbols("z", real=True)
zz = mp.mpf("3") / mp.mpf("20")


def moment(j, wert):
    total = mp.mpf("0")
    for m_ord in range(j + 1):
        total += mp.mpf(int(sp.binomial(j, m_ord))) * mp.besseli(abs(j - 2 * m_ord), wert)
    return total / mp.mpf(2 ** j)


for j in range(5):
    ausdruck = sp.diff(sp.besseli(0, z), (z, j))
    f = sp.lambdify((z,), ausdruck, modules="mpmath")
    try:
        wert_lamb = mp.mpf(f(zz))
    except Exception as fehler:  # pragma: no cover
        wert_lamb = mp.nan
        print(f"j={j}: lambdify-Fehler {fehler}", flush=True)
    wert_N = mp.mpf(str(sp.N(ausdruck.subs(z, zz), 30)))
    wert_mom = moment(j, zz)
    print(f"j={j}: Ausdruck = {ausdruck}", flush=True)
    print(f"      lambdify      = {mp.nstr(wert_lamb, 20)}", flush=True)
    print(f"      sp.N          = {mp.nstr(wert_N, 20)}", flush=True)
    print(f"      Verschiebungsformel = {mp.nstr(wert_mom, 20)}", flush=True)
    print(f"      Abweichung lambdify gegen Formel = "
          f"{mp.nstr(abs(wert_lamb - wert_mom) / abs(wert_mom), 4)}", flush=True)

# Quadratur derselben Momente als unabhängiger Anker
for j in range(5):
    wert_quad = mp.quad(lambda t, jj=j: mp.sin(t) ** jj * mp.e ** (zz * mp.sin(t)),
                        [0, 2 * mp.pi]) / (2 * mp.pi)
    print(f"j={j}: Quadratur = {mp.nstr(wert_quad, 20)}, "
          f"Formel = {mp.nstr(moment(j, zz), 20)}", flush=True)
