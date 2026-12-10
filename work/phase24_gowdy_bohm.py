# -*- coding: utf-8 -*-
"""Phase 24 (rechnende Fassung): unabhaengige numerische Gegenprobe des Moden-Sektors (Gauss, Fuehrung, Aequivarianz).

Methode unabhaengig von phase27 (dort symbolisch): Die Wellenfunktion wird aus w = H0^(1)(kt) explizit gebaut,
die Schroedinger-Gleichung i hbar Psi_t = -hbar^2/(2t) Psi_xx + t k^2 x^2 Psi/2 numerisch an Stuetzstellen eingesetzt,
die Bohmsche Bahn durch numerische Integration der Fuehrungsgleichung bestimmt. 30 Dezimalstellen.
"""
import mpmath as mp
from pruefrahmen import Pruefung

pr = Pruefung("phase24_gowdy_bohm")
mp.mp.dps = 25
hb, k, t0 = mp.mpf(1), mp.mpf(2), mp.mpf(1)


def w(tt):
    return mp.besselj(0, k * tt) + 1j * mp.bessely(0, k * tt)


def wd(tt):
    return -k * (mp.besselj(1, k * tt) + 1j * mp.bessely(1, k * tt))


def A(tt):
    return -1j * tt / hb * wd(tt) / w(tt)


_gamma_cache = {}


def gamma(tt):
    schluessel = mp.mpf(tt)
    if schluessel not in _gamma_cache:
        _gamma_cache[schluessel] = mp.quad(lambda s: -hb * A(s) / (2 * s), [t0, tt])
    return _gamma_cache[schluessel]


def Psi(x, tt):
    return mp.exp(-A(tt) * x**2 / 2 + 1j * gamma(tt))


def residuum(x, tt, massenfaktor):
    lhs = 1j * hb * mp.diff(lambda s: Psi(x, s), tt)
    rhs = -hb**2 * massenfaktor(tt) / 2 * mp.diff(lambda y: Psi(y, tt), x, 2) + tt * k**2 * x**2 / 2 * Psi(x, tt)
    return abs(lhs - rhs) / abs(Psi(x, tt))


punkte = [(mp.mpf("0.3"), mp.mpf("1.2")), (mp.mpf("-0.8"), mp.mpf("2")), (mp.mpf("1.1"), mp.mpf("2.7"))]
res = [residuum(x, tt, lambda s: 1 / s) for x, tt in punkte]
pr.check("N1.1", "Schroedinger-Gleichung mit Operator -hbar^2/(2t) d_x^2 + t k^2 x^2/2 erfuellt (Residuum < 1e-15)", max(res) < mp.mpf(10)**-15, max(res))
res_f = [residuum(x, tt, lambda s: 1) for x, tt in punkte]
pr.mutation("N1.1m", "Operator ohne 1/t (fruehere Fassung)", max(res_f) < mp.mpf(10)**-15, max(res_f))

norm = [mp.quad(lambda x: abs(Psi(x, tt))**2, [-mp.inf, mp.inf]) for tt in (mp.mpf(1), mp.mpf(2), mp.mpf(3))]
pr.check("N1.2", "Koordinatennorm int |Psi|^2 dx ist bei t = 1, 2, 3 gleich (relativ < 1e-20)",
         max(abs(n / norm[0] - 1) for n in norm) < mp.mpf(10)**-20, [mp.nstr(n, 15) for n in norm])
pr.check("N1.3", "Re A > 0 (normierbar) bei t = 1, 2, 3", all(mp.re(A(tt)) > 0 for tt in (1, 2, 3)))

x0, t1 = mp.mpf("0.7"), mp.mpf(3)
geschw = lambda tt, x: -hb * mp.im(A(tt)) * x / tt
def rk4(f, ta, xa, tb, n):
    h = (tb - ta) / n
    tt, xx = ta, xa
    for _ in range(n):
        k1 = f(tt, xx); k2 = f(tt + h / 2, xx + h * k1 / 2)
        k3 = f(tt + h / 2, xx + h * k2 / 2); k4 = f(tt + h, xx + h * k3)
        xx += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        tt += h
    return xx
x_num = rk4(geschw, t0, x0, t1, 400)
x_grob = rk4(geschw, t0, x0, t1, 200)
x_formel = x0 * abs(w(t1)) / abs(w(t0))
pr.check("N2.1", "numerisch integrierte Bohm-Bahn (RK4, 400 Schritte) = x0 |w(t)|/|w(t0)| (relativ < 1e-10, Konvergenz 4. Ordnung)",
         abs(x_num / x_formel - 1) < mp.mpf(10)**-10 and abs(x_num - x_formel) < abs(x_grob - x_formel) / 8, (x_num, x_formel, x_grob))
pr.check("N2.2", "unverschobener Gauss: die Bohm-Bahn ist nicht stationaer", abs(x_num - x0) > mp.mpf("0.01"), x_num - x0)
anteil = lambda tt, xb: mp.quad(lambda x: abs(Psi(x, tt))**2, [-mp.inf, xb]) / mp.quad(lambda x: abs(Psi(x, tt))**2, [-mp.inf, mp.inf])
pr.check("N2.3", "Aequivarianz: Anteil der |Psi|^2-Masse unterhalb der Bahn bei t = 1 und t = 3 gleich",
         abs(anteil(t0, x0) - anteil(t1, x_num)) < mp.mpf(10)**-10, (anteil(t0, x0), anteil(t1, x_num)))
pr.mutation("N2.3m", "Bahn ohne Quantenanteil (eingefroren bei x0) waere ebenfalls aequivariant",
            abs(anteil(t0, x0) - anteil(t1, x0)) < mp.mpf(10)**-10)

v0 = geschw(t0, x0)
J0, Y0 = mp.besselj(0, k * t0), mp.bessely(0, k * t0)
dJ0, dY0 = -k * mp.besselj(1, k * t0), -k * mp.bessely(1, k * t0)
al, be = mp.lu_solve(mp.matrix([[J0, Y0], [dJ0, dY0]]), mp.matrix([x0, v0]))
x_kl = al * mp.besselj(0, k * t1) + be * mp.bessely(0, k * t1)
pr.check("N3.1", "klassische Bahn mit gleichen Anfangsdaten (x0, v0) weicht bei t = 3 von der Bohm-Bahn ab (Quantenkraft)",
         abs(x_kl - x_num) > mp.mpf("0.01"), (x_kl, x_num))
pr.mutation("N3.1m", "Behauptung der frueheren Fassung: die Bohm-Bahn ist die klassische Bahn", abs(x_kl - x_num) < mp.mpf("0.01"))

pr.finish()
