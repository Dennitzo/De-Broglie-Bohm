# -*- coding: utf-8 -*-
"""Phase 48 (Kapitel 24.2): Globale Existenz der Bohmschen Bahnen ueber die Oszillatorzeit.

B1  Lewis-Riesenfeld-Fock-Zustaende loesen die Moden-Schroedinger-Gleichung (n=0,1,2).
B2  Chirp-Kuerzung: dX/dt = (hbar a/t) Im(d_X F/F) mit adot = 2 hbar a b/t.
B3  F ist Loesung des Standard-Oszillators in der Oszillatorzeit vartheta.
B4  Zeitabbildung: thetadot = hbar a/t, Asymptotik, endliches vartheta(0+).
B5  Bahn in psi_0+psi_1: zwei unabhaengige Rechenwege, Beschraenktheit, Grenzwert X(0+).
B6  AVTD-Form fuer die Superposition und fuer das Vakuum: x/(-L) -> X(0+) sqrt(2 hbar/pi).

Die Breiten a, b gehen als reelle Symbole ein; ihre Zeitableitungen sind die
Riccati-Gleichungen aus Phase 47 und werden hier eingesetzt, nicht angenommen.
Die Toleranzen der Asymptotikpruefungen sind aus dem ersten Korrekturterm
abgeleitet: bei |L| = 69 ist der relative Fehler von der Ordnung 1/L^2 < 3e-4.
"""
from pathlib import Path
import sys

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)

t = sp.symbols("t", positive=True)
x = sp.symbols("x", real=True)
X = sp.symbols("X", real=True)
hb = sp.symbols("hbar", positive=True)
k = sp.symbols("k", positive=True)
a = sp.symbols("a", positive=True)
b = sp.symbols("b", real=True)
adot = sp.symbols("adot", real=True)
bdot = sp.symbols("bdot", real=True)
vartheta = sp.symbols("vartheta", real=True)
A = a + sp.I * b
adot_ric = 2 * hb * a * b / t
bdot_ric = (hb**2 * (b**2 - a**2) + k**2 * t**2) / (hb * t)
thetadot = hb * a / t

# ------------------------------------------------------- B1 Fock-Zustaende
af, bf, thf = sp.Function("a")(t), sp.Function("b")(t), sp.Function("vartheta")(t)
subs_deriv = {sp.diff(af, t): adot, sp.diff(bf, t): bdot, sp.diff(thf, t): thetadot}
subs_fun = {af: a, bf: b, thf: vartheta}


def fock_residuum(n, thetadot_wert=None):
    """(i hbar d_t - H) psi_n, multipliziert mit dem inversen Kern (kein Kuerzen von exp)."""
    norm = (af / sp.pi) ** sp.Rational(1, 4) / sp.sqrt(2**n * sp.factorial(n))
    psi_n = (norm * sp.hermite(n, sp.sqrt(af) * x) * sp.exp(-(af + sp.I * bf) * x**2 / 2)
             * sp.exp(-sp.I * (n + sp.Rational(1, 2)) * thf))
    kern = sp.exp((af + sp.I * bf) * x**2 / 2) * sp.exp(sp.I * (n + sp.Rational(1, 2)) * thf)
    lhs = sp.I * hb * sp.diff(psi_n, t)
    rhs = -(hb**2 / (2 * t)) * sp.diff(psi_n, x, 2) + t * k**2 / 2 * x**2 * psi_n
    quo = sp.expand((lhs - rhs) * kern / norm)
    ersatz = dict(subs_deriv)
    if thetadot_wert is not None:
        ersatz[sp.diff(thf, t)] = thetadot_wert
    quo = quo.subs(ersatz).subs(subs_fun).subs({adot: adot_ric, bdot: bdot_ric})
    return sp.simplify(quo)


for n in (0, 1, 2):
    res = fock_residuum(n)
    pr.check(f"B1.{n}", f"Fock-Zustand n={n} loest die Moden-Schroedinger-Gleichung",
             is_zero(res), str(res))
res_wrong = fock_residuum(1, thetadot_wert=2 * hb * a / t)
pr.mutation("B1m", "Gegenprobe: Phasenfaktor (n+1) statt (n+1/2) erfuellt die Gleichung nicht",
            is_zero(res_wrong))

# ------------------------------------------------------- B2 Chirp-Kuerzung
s = sp.symbols("s", positive=True)   # s = sqrt(a)
ImF = sp.symbols("ImF", real=True)   # Im(d_X F/F)
xdot = -(hb * b * x / t) + hb * s / t * ImF
dXdt = sp.expand((s * xdot + (adot_ric / (2 * s)) * x).subs(a, s**2))
ziel = hb * s**2 / t * ImF
pr.check("B2.1", "Chirp-Kuerzung: sqrt(a) xdot + adot/(2 sqrt(a)) x = hbar a/t Im(d_X F/F)",
         is_zero(dXdt - ziel), str(dXdt))
adot_wrong = hb * a * b / t
dXdt_wrong = sp.expand((s * xdot + (adot_wrong / (2 * s)) * x).subs(a, s**2))
pr.mutation("B2m", "Gegenprobe: adot ohne Faktor 2 laesst einen x-Term stehen",
            is_zero(dXdt_wrong - ziel), str(dXdt_wrong))

# ------------------------------------------- B3 Standardoszillator in vartheta
def phi_osc(n):
    return sp.hermite(n, X) * sp.exp(-X**2 / 2)


def H_osc(f, pot_faktor=sp.Rational(1, 2)):
    return -sp.diff(f, X, 2) / 2 + pot_faktor * X**2 * f


osc_ok = all(is_zero(sp.simplify(H_osc(phi_osc(n)) - (n + sp.Rational(1, 2)) * phi_osc(n)))
             for n in range(4))
pr.check("B3.1", "Hermite-Funktionen erfuellen H_osc phi_n = (n+1/2) phi_n fuer n=0..3", osc_ok)
phase_ok = all(is_zero(sp.simplify(
    sp.I * sp.diff(sp.exp(-sp.I * (n + sp.Rational(1, 2)) * vartheta) * phi_osc(n), vartheta)
    - (n + sp.Rational(1, 2)) * sp.exp(-sp.I * (n + sp.Rational(1, 2)) * vartheta) * phi_osc(n)))
    for n in range(3))
pr.check("B3.2", "i d_vartheta (e^{-i(n+1/2)vartheta} phi_n) = (n+1/2) e^{-i(n+1/2)vartheta} phi_n", phase_ok)
osc_wrong = all(is_zero(sp.simplify(H_osc(phi_osc(n), sp.Rational(1, 4))
                                    - (n + sp.Rational(1, 2)) * phi_osc(n))) for n in range(4))
pr.mutation("B3m", "Gegenprobe: Potential X^2/4 statt X^2/2 erfuellt die Oszillatorgleichung nicht",
            osc_wrong)

# ---------------------------------------------------- B4 Zeitabbildung
Habs = sp.symbols("Habs", positive=True)   # |H_0^{(1)}(kt)|
a_hankel = (2 / sp.pi) / (hb * Habs**2)
pr.check("B4.1", "thetadot = hbar a/t = (2/pi)/(t |H_0^{(1)}|^2) mit a = (2/pi)/(hbar |H|^2)",
         is_zero((hb * a_hankel / t) - (2 / sp.pi) / (t * Habs**2)))
pr.mutation("B4.1m", "Gegenprobe: thetadot = hbar a/t^2 ist nicht (2/pi)/(t|H|^2)",
            is_zero((hb * a_hankel / t**2) - (2 / sp.pi) / (t * Habs**2)))
pr.check("B4.2", "Monotonie: thetadot = hbar a/t ist fuer a>0, hbar>0, t>0 positiv",
         sp.simplify(hb * a / t).is_positive is True or (hb * a / t).is_positive is True)

mp.mp.dps = 40


def thetadot_num(kk, tt, hh=1):
    """(2/pi)/(t |H_0^{(1)}(k t)|^2), exakt aus der Hankel-Funktion."""
    z = mp.mpf(kk) * mp.mpf(tt)
    return (2 / mp.pi) / (mp.mpf(tt) * abs(mp.hankel1(0, z))**2)


kk, hh = 1, 1
rate_big = thetadot_num(kk, mp.mpf("1e6"), hh)
pr.check("B4.3", "kt >> 1: thetadot -> k (Abweichung < 1e-4 bei kt = 1e6)",
         abs(rate_big - kk) < mp.mpf("1e-4"), mp.nstr(rate_big, 20))

tt_tiny = mp.mpf("1e-40")
L_tiny = mp.log(kk * tt_tiny / 2) + mp.euler
rate_tiny = thetadot_num(kk, tt_tiny, hh)
pr.check("B4.4", "kt << 1: t thetadot -> pi/(2 L^2) (relativ < 1e-3 bei kt = 1e-40)",
         abs(rate_tiny * tt_tiny / (mp.pi / (2 * L_tiny**2)) - 1) < mp.mpf("1e-3"),
         mp.nstr(rate_tiny * tt_tiny / (mp.pi / (2 * L_tiny**2)), 12))


def I_von_null_bis(tt, kk=1, hh=1):
    """Integral int_0^t (2/pi)/(s |H_0^{(1)}(ks)|^2) ds, substituiert s=(2/k)e^{L-gamma}."""
    Lt = mp.log(kk * mp.mpf(tt) / 2) + mp.euler

    def integrand(L):
        s_ = 2 * mp.e ** (L - mp.euler) / kk
        return thetadot_num(kk, s_, hh) * s_

    return mp.quad(integrand, [-mp.inf, Lt])


tt_ref = mp.mpf("1e-30")
L_ref = mp.log(kk * tt_ref / 2) + mp.euler
I_num = I_von_null_bis(tt_ref, kk, hh)
form = mp.pi / 2 - mp.atan(2 * abs(L_ref) / mp.pi)
pr.check("B4.5", "Integral von 0 bis t ist pi/2 - arctan(2|L|/pi) (relativ < 1e-3 bei |L| = 69)",
         abs(I_num / form - 1) < mp.mpf("1e-3"), mp.nstr(I_num, 20) + " vs " + mp.nstr(form, 20))
pr.check("B4.6", "fuehrende Asymptotik: pi/2 - arctan(2|L|/pi) = pi/(2|L|) + O(1/|L|^3) (relativ < 1e-3)",
         abs(form / (mp.pi / (2 * abs(L_ref))) - 1) < mp.mpf("1e-3"),
         mp.nstr(mp.pi / (2 * abs(L_ref)), 20))
pr.mutation("B4.6m", "Gegenprobe: die Behauptung pi/|L| statt pi/(2|L|) scheitert",
            abs(form / (mp.pi / abs(L_ref)) - 1) < mp.mpf("1e-3"))
pr.check("B4.7", "verfuegbare Oszillatorzeit vartheta(0+)-vartheta(t) ist endlich und kleiner als 2 pi",
         I_num < 2 * mp.pi and I_num > 0, mp.nstr(I_num, 20))

# ------------------------------------- B5 Bahn in psi_0 + psi_1, zwei Wege
mp.mp.dps = 30
sq2 = mp.sqrt(2)
pi34 = mp.pi ** mp.mpf("0.25")


def F_sup(Xv, thv):
    """Superposition (phi_0 + phi_1)/sqrt(2) in der Oszillatorzeit."""
    e0 = mp.e ** (-1j * thv / 2)
    e1 = mp.e ** (-3j * thv / 2)
    phi0 = mp.e ** (-Xv**2 / 2) / pi34
    phi1 = sq2 * Xv * mp.e ** (-Xv**2 / 2) / pi34
    return (e0 * phi0 + e1 * phi1) / sq2


def dF_sup(Xv, thv):
    e0 = mp.e ** (-1j * thv / 2)
    e1 = mp.e ** (-3j * thv / 2)
    phi0 = mp.e ** (-Xv**2 / 2) / pi34
    dphi0 = -Xv * phi0
    dphi1 = sq2 * (1 - Xv**2) * mp.e ** (-Xv**2 / 2) / pi34
    return (e0 * dphi0 + e1 * dphi1) / sq2


def v_osc(Xv, thv):
    return mp.im(dF_sup(Xv, thv) / F_sup(Xv, thv))


def rk4(f, y0, t0, t1, h):
    n = int(abs((t1 - t0) / h)) + 1
    hh = (t1 - t0) / n
    y = y0
    tv = t0
    for _ in range(n):
        k1 = f(tv, y)
        k2 = f(tv + hh / 2, y + hh * k1 / 2)
        k3 = f(tv + hh / 2, y + hh * k2 / 2)
        k4 = f(tv + hh, y + hh * k3)
        y = y + hh * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        tv = tv + hh
    return y


X0 = mp.mpf(0)
I_eins = I_von_null_bis(1, 1, 1)
bahn_th = rk4(lambda thv, y: v_osc(y, thv), X0, mp.mpf(0), -I_eins, mp.mpf("0.001"))
pr.check("B5.1", "Oszillatorbahn laeuft rueckwaerts bis vartheta(0+) ohne Divergenz und bleibt beschraenkt",
         abs(bahn_th) < 10, mp.nstr(bahn_th, 15))
bahn_fw = rk4(lambda thv, y: v_osc(y, thv), X0, mp.mpf(0), mp.mpf(200), mp.mpf("0.002"))
pr.check("B5.2", "Oszillatorbahn bleibt ueber 200 Oszillatorzeiten beschraenkt (|X| < 5)",
         abs(bahn_fw) < 5, mp.nstr(bahn_fw, 15))
links = rk4(lambda thv, y: v_osc(y, thv), mp.mpf("-0.3"), mp.mpf(0), mp.mpf(50), mp.mpf("0.002"))
rechts = rk4(lambda thv, y: v_osc(y, thv), mp.mpf("0.3"), mp.mpf(0), mp.mpf(50), mp.mpf("0.002"))
pr.check("B5.3", "Ordnungserhaltung: zwei Startwerte im selben Blatt kreuzen sich nicht",
         links < rechts, mp.nstr(links, 12) + " < " + mp.nstr(rechts, 12))


def a_num(tt, kk=1, hh=1):
    return (2 / mp.pi) / (hh * abs(mp.hankel1(0, mp.mpf(kk) * mp.mpf(tt)))**2)


def L_num(tt, kk=1):
    return mp.log(mp.mpf(kk) * mp.mpf(tt) / 2) + mp.euler


def v_x(tt, xx, thv, kk=1, hbar_wert=1):
    """Bohmsche Geschwindigkeit dx/dt direkt aus psi_0+psi_1 in der x-Darstellung."""
    z = mp.mpf(kk) * mp.mpf(tt)
    w = mp.hankel1(0, z)
    dw = -mp.hankel1(1, z) * kk
    Acomp = -(1j * mp.mpf(tt) / hbar_wert) * dw / w
    aa = mp.re(Acomp)
    bb = mp.im(Acomp)
    Xv = mp.sqrt(aa) * xx
    e0 = mp.e ** (-1j * thv / 2)
    e1 = mp.e ** (-3j * thv / 2)
    phi0 = mp.e ** (-Xv**2 / 2) / pi34
    phi1 = sq2 * Xv * mp.e ** (-Xv**2 / 2) / pi34
    dphi0 = -Xv * phi0
    dphi1 = sq2 * (1 - Xv**2) * mp.e ** (-Xv**2 / 2) / pi34
    Fv = (e0 * phi0 + e1 * phi1) / sq2
    dFv = (e0 * dphi0 + e1 * dphi1) / sq2
    return (hbar_wert / mp.mpf(tt)) * (mp.sqrt(aa) * mp.im(dFv / Fv) - bb * xx)


def bahn_t(tau1, x0=mp.mpf(0), kk=1, hbar_wert=1, schritt=mp.mpf("0.01")):
    """RK4 in tau = ln t fuer das Paar (x, vartheta); d vartheta/d tau = (2/pi)/|H|^2."""
    n = int(abs(tau1 / schritt)) + 1
    hh = tau1 / n
    xx, thv = x0, mp.mpf(0)
    tau = mp.mpf(0)
    for _ in range(n):
        def f(tau_, yy):
            x_, th_ = yy
            tt_ = mp.e**tau_
            return (tt_ * v_x(tt_, x_, th_, kk, hbar_wert), thetadot_num(kk, tt_, hbar_wert) * tt_)
        k1 = f(tau, (xx, thv))
        k2 = f(tau + hh / 2, (xx + hh * k1[0] / 2, thv + hh * k1[1] / 2))
        k3 = f(tau + hh / 2, (xx + hh * k2[0] / 2, thv + hh * k2[1] / 2))
        k4 = f(tau + hh, (xx + hh * k3[0], thv + hh * k3[1]))
        xx = xx + hh * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]) / 6
        thv = thv + hh * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]) / 6
        tau = tau + hh
    return xx, thv


# Weg 1 (Oszillatorzeit) und Weg 2 (direkte x-Dynamik) bei t = 1e-12
tt_mid = mp.mpf("1e-12")
th_mid = I_von_null_bis(tt_mid, 1, 1) - I_eins
x_ueber_th = rk4(lambda thv, y: v_osc(y, thv), X0, mp.mpf(0), th_mid, mp.mpf("0.001")) / mp.sqrt(a_num(tt_mid))
x_ueber_t, th_ueber_t = bahn_t(mp.log(tt_mid))
pr.check("B5.4", "beide Wege liefern dieselbe Bahn bei t=1e-12 (relativ < 1e-4)",
         abs(x_ueber_th / x_ueber_t - 1) < mp.mpf("1e-4"),
         mp.nstr(x_ueber_th, 15) + " vs " + mp.nstr(x_ueber_t, 15))
pr.check("B5.5", "die mitgefuehrte Oszillatorzeit trifft das Integral bis auf 1e-6",
         abs(th_ueber_t / th_mid - 1) < mp.mpf("1e-6"),
         mp.nstr(th_ueber_t, 15) + " vs " + mp.nstr(th_mid, 15))

# ------------------------------------------------- B6 AVTD-Form
koeff = mp.sqrt(2 / mp.pi) * bahn_th
avtd_mid = x_ueber_t / (-L_num(tt_mid))
# Der Grenzwert gilt fuer t -> 0; bei t = 1e-30 ist die Restoszillatorzeit
# pi/(2|L|) = 0.023. Die Bahn bewegt sich dort noch um 5e-3, deshalb wird eine
# relative Toleranz von 1e-2 zugelassen; die Konvergenz selbst prueft B6.2.
x_fern, th_fern = bahn_t(mp.log(tt_ref), schritt=mp.mpf("0.02"))
avtd_fern = x_fern / (-L_num(tt_ref))
pr.check("B6.1", "AVTD-Koeffizient bei t=1e-30 stimmt mit X(0+) sqrt(2/pi) (relativ < 1e-2)",
         abs(avtd_fern / koeff - 1) < mp.mpf("1e-2"),
         mp.nstr(avtd_fern, 15) + " vs " + mp.nstr(koeff, 15))
pr.mutation("B6m", "Gegenprobe: Koeffizient sqrt(1/pi) statt sqrt(2/pi) scheitert",
            abs(avtd_fern / (mp.sqrt(1 / mp.pi) * bahn_th) - 1) < mp.mpf("1e-2"))

# Konvergenz der AVTD-Form: der Wert bei 1e-30 liegt naeher am Grenzwert als der bei 1e-12
pr.check("B6.2", "AVTD-Form konvergiert: Abstand zum Grenzwert bei t=1e-30 kleiner als bei t=1e-12",
         abs(avtd_fern - koeff) < abs(avtd_mid - koeff),
         mp.nstr(abs(avtd_fern - koeff), 8) + " < " + mp.nstr(abs(avtd_mid - koeff), 8))
# Vakuumfall: X bleibt konstant, x = X0/sqrt(a) traegt dieselbe Normierung
X0v = mp.mpf("0.5")
x_vakuum = X0v / mp.sqrt(a_num(tt_ref))
pr.check("B6.3", "Vakuumfall: x/(-L) -> X0 sqrt(2/pi) mit konstantem X0 (relativ < 1e-3)",
         abs(x_vakuum / (-L_num(tt_ref)) / (X0v * mp.sqrt(2 / mp.pi)) - 1) < mp.mpf("1e-3"),
         mp.nstr(x_vakuum / (-L_num(tt_ref)), 15))

pr.finish()
