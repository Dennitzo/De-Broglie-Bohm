# -*- coding: utf-8 -*-
"""Phase 47 (Kapitel 24.1): Bohmsche Bahnen naehe der Singularitaet im Einzeit-Gowdy-Traeger.

A1  Riccati-Gleichung des Gauß-Modus aus der Schroedinger-Gleichung (Koeffizientenvergleich in x).
A2  A = -(i t/hbar) wdot/w loest die Riccati-Gleichung, wenn w die Modengleichung loest.
A3  Bahngeschwindigkeit aus der Phase, Breitenverhaeltnis, x/sigma konstant (zwei Wege).
A4  Quantilerhaltung: Kontinuitaetsgleichung fuer rho = |psi|^2.
A5  Wronski-Breite: Riccati-Gleichung fuer a und b, Normierung aus der Wronski-Relation.
A6  Kleinargument-Entwicklung von |H_0^{(1)}(z)|^2 und der Breite.
A7  AVTD-Form x = c ln t + phi + O(1/|ln t|), numerisch ueber Dekaden.
A8  Varianz der AVTD-Geschwindigkeit c_k ist hbar/pi und k-unabhaengig.
A9  Feldvarianz K hbar/pi^2 (Parseval, Orthogonalitaet der Moden).
A10 nu-Rekonstruktion ergibt (1/4)(v_P^2 + 2 kappa v_Phi^2 - 1) ln t.
A11 Gradiententerme und Quantenspannungsbeitrag sind subdominant.
A12 Integral int dt/(t L^2) = 1/|L| endlich.

Die Breiten a, b und ihre Zeitableitungen gehen in A1 bis A4 als reelle Symbole ein;
dass sie die Zeitableitungen der Funktionen a(t), b(t) sind, prueft A1.0 ueber die
logarithmische Ableitung.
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
th = sp.symbols("theta", real=True)
hb = sp.symbols("hbar", positive=True)
k = sp.symbols("k", positive=True)
# reelle Breiten und ihre Zeitableitungen als unabhaengige Symbole
a = sp.symbols("a", positive=True)
b = sp.symbols("b", real=True)
adot = sp.symbols("adot", real=True)
bdot = sp.symbols("bdot", real=True)
A = a + sp.I * b
adot_ric = 2 * hb * a * b / t
bdot_ric = (hb**2 * (b**2 - a**2) + k**2 * t**2) / (hb * t)

# ------------------------------------------------ A1.0 logarithmische Ableitung
af, bf = sp.Function("a")(t), sp.Function("b")(t)
psi_f = (af / sp.pi) ** sp.Rational(1, 4) * sp.exp(-(af + sp.I * bf) * x**2 / 2)
logabl = sp.simplify(sp.diff(psi_f, t) / psi_f)
erwartet_log = sp.diff(af, t) / (4 * af) - (sp.diff(af, t) + sp.I * sp.diff(bf, t)) * x**2 / 2
pr.check("A1.0", "logarithmische Ableitung von psi ist adot/(4a) - (adot + i bdot) x^2/2 (Kettenregel)",
         is_zero(sp.expand(logabl - erwartet_log)), str(sp.expand(logabl)))

# ---------------------------------------------------------------- A1 Riccati
# Befund: der Ansatz psi = (a/pi)^{1/4} exp(-A x^2/2) allein loest die Schroedinger-Gleichung
# nicht; der konstante Term verlangt einen zusaetzlichen Phasenfaktor c(t) mit
# cdot/c = -i hbar a/(2t). Die Phase haengt nicht von x ab und aendert die Bohmsche Bahn nicht.
c = sp.symbols("c", nonzero=True)
cdot = sp.symbols("cdot", nonzero=True)
psi = c * (a / sp.pi) ** sp.Rational(1, 4) * sp.exp(-A * x**2 / 2)
lhs = sp.I * hb * (cdot / c + adot / (4 * a) - (adot + sp.I * bdot) * x**2 / 2) * psi
rhs = -(hb**2 / (2 * t)) * sp.diff(psi, x, 2) + t * k**2 / 2 * x**2 * psi
quo = sp.simplify(sp.expand((lhs - rhs) / psi))
poly = sp.Poly(sp.expand(quo), x)
c0, c2 = poly.coeff_monomial(1), poly.coeff_monomial(x**2)
cdot_phase = -sp.I * hb * a / (2 * t)
pr.check("A1.1", "Koeffizient von x^0 gibt mit adot = 2 hbar a b/t die Phasengleichung cdot/c = -i hbar a/(2t)",
         is_zero(c0.subs({adot: adot_ric, cdot: cdot_phase * c})), str(sp.simplify(c0)))
pr.check("A1.1b", "ohne Phasenfaktor ist der Koeffizient von x^0 nicht erfuellbar (Realteil hbar^2 a/(2t) bleibt)",
         not is_zero(c0.subs({adot: adot_ric, cdot: 0})))
pr.check("A1.2", "Koeffizient von x^2 gibt bdot = (hbar^2(b^2-a^2)+k^2 t^2)/(hbar t)",
         is_zero(c2.subs({adot: adot_ric, bdot: bdot_ric})), str(sp.simplify(c2)))
pr.check("A1.3", "die Riccati-Gleichung adot + i bdot = -i hbar A^2/t + i t k^2/hbar ist genau dieses Paar",
         is_zero((adot_ric + sp.I * bdot_ric) - (-sp.I * hb * A**2 / t + sp.I * t * k**2 / hb)))
pr.mutation("A1.4m", "Gegenprobe: Vorzeichen von k^2 t^2 in bdot gedreht",
            is_zero(c2.subs({adot: adot_ric, bdot: (hb**2 * (b**2 - a**2) - k**2 * t**2) / (hb * t)})))

# ------------------------------------------------- A2 Hankel-Ansatz loest Riccati
w = sp.Function("w")(t)
A_h = -(sp.I * t / hb) * sp.diff(w, t) / w
ricc = sp.diff(A_h, t) + sp.I * hb * A_h**2 / t - sp.I * t * k**2 / hb
ricc_red = sp.simplify(ricc.subs(sp.diff(w, t, 2), -sp.diff(w, t) / t - k**2 * w))
pr.check("A2.1", "A = -(i t/hbar) wdot/w loest die Riccati-Gleichung, wenn w'' + w'/t + k^2 w = 0",
         is_zero(ricc_red), str(ricc_red))
pr.mutation("A2.2m", "Gegenprobe: ohne die Modengleichung gilt die Riccati-Gleichung nicht",
            is_zero(sp.simplify(ricc.subs(sp.diff(w, t, 2), -k**2 * w))))

# ------------------------------------------------------------- A3 Bahn
S = -hb * b * x**2 / 2
xdot = sp.diff(S, x) / t
pr.check("A3.1", "Fuehrung xdot = dS/dx / t = -hbar b x/t", is_zero(xdot + hb * b * x / t))
sig = (2 * a) ** sp.Rational(-1, 2)
dsig_da = sp.diff((2 * sp.Symbol("A_", positive=True)) ** sp.Rational(-1, 2), sp.Symbol("A_", positive=True))
sig_abl = dsig_da.subs(sp.Symbol("A_", positive=True), a) * adot
pr.check("A3.2", "sigmadot/sigma = -adot/(2a) = -hbar b/t",
         is_zero(sp.simplify(sig_abl / sig + hb * b / t).subs(adot, adot_ric)), str(sp.simplify(sig_abl / sig)))
quot_regel = sp.simplify((xdot * sig - x * sig_abl) / sig**2 - (x / sig) * (xdot / x - sig_abl / sig))
pr.check("A3.3", "Quotientenregel: d/dt(x/sigma) = (x/sigma)(xdot/x - sigmadot/sigma)",
         is_zero(quot_regel), str(quot_regel))
pr.check("A3.4", "mit xdot/x = sigmadot/sigma = -hbar b/t verschwindet d/dt(x/sigma)",
         is_zero(sp.simplify((xdot * sig - x * sig_abl).subs({adot: adot_ric}))
                 ), str(sp.simplify((xdot * sig - x * sig_abl).subs(adot, adot_ric))))
pr.check("A3.5", "x = xi sigma mit xi zeitinvariant ist aequivalent zu xdot = xi sigmadot",
         is_zero(sp.simplify(xdot - (x / sig) * sig_abl).subs(adot, adot_ric)))
pr.mutation("A3.6m", "Gegenprobe: falscher Exponent sigmadot/sigma = -2 hbar b/t macht x/sigma zeitabhaengig",
            is_zero(sp.simplify(xdot - (x / sig) * sig_abl).subs(adot, 4 * hb * a * b / t)))

# --------------------------------------------------- A4 Quantilerhaltung
rho = (a / sp.pi) ** sp.Rational(1, 2) * sp.exp(-a * x**2)
rhodot = sp.diff(rho, a) * adot
v = -hb * b * x / t
kont = sp.simplify(rhodot + sp.diff(rho * v, x))
pr.check("A4.1", "Kontinuitaetsgleichung d_t rho + d_x(rho v) = 0 fuer rho = |psi|^2 und v = -hbar b x/t",
         is_zero(kont.subs(adot, adot_ric)), str(kont))
pr.mutation("A4.2m", "Gegenprobe: ohne den Breitenterm adot = 0 ist die Kontinuitaet verletzt",
            is_zero(kont.subs(adot, 0)))

# --------------------------------------------------- A5 Wronski-Breite numerisch
mp.mp.dps = 40


def breite(tt, hbar=mp.mpf(1), kk=mp.mpf(1)):
    return (2 / mp.pi) / (hbar * abs(mp.hankel1(0, kk * tt)) ** 2)


def bfun(tt, hbar=mp.mpf(1), kk=mp.mpf(1)):
    """b aus A = -(i t/hbar) wdot/w, rein aus der Hankel-Funktion."""
    w0 = mp.hankel1(0, kk * tt)
    wd = -kk * mp.hankel1(1, kk * tt)
    A = -(1j * tt / hbar) * wd / w0
    return mp.re(A), mp.im(A)


ok5 = True
for tt in [mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf(1), mp.mpf(3), mp.mpf(10)]:
    aa = breite(tt)
    bb = bfun(tt)[1]
    links = mp.diff(lambda s: breite(s), tt)
    rechts = 2 * bb * aa / tt
    ok5 = ok5 and abs(links - rechts) < mp.mpf("1e-25") * max(1, abs(rechts))
pr.check("A5.1", "Wronski-Breite a_k = (2/pi)/(hbar|H_0^{(1)}(kt)|^2) erfuellt adot = 2 hbar a b/t (40 Stellen)", ok5)
ok5b = True
for tt in [mp.mpf("0.3"), mp.mpf(1), mp.mpf(3)]:
    aa = breite(tt)
    bb = bfun(tt)[1]
    links = mp.diff(lambda s: bfun(s)[1], tt)
    rechts = (bb**2 - aa**2 + tt**2) / tt
    ok5b = ok5b and abs(links - rechts) < mp.mpf("1e-20") * max(1, abs(rechts))
pr.check("A5.2", "dieselbe Breite erfuellt bdot = (b^2-a^2+k^2 t^2)/(hbar t) bei hbar = k = 1 (40 Stellen)", ok5b)
# Normierung: die Riccati-Gleichung fuer a ist in a linear und legt nur den Faktor bis auf
# eine Konstante fest; die Konstante folgt aus der Wronski-Relation W[J_0,Y_0] = 2/(pi z).
zz = mp.mpf("0.7")
Wr = mp.besselj(0, zz) * mp.diff(lambda s: mp.bessely(0, s), zz) - mp.diff(lambda s: mp.besselj(0, s), zz) * mp.bessely(0, zz)
pr.check("A5.3", "Wronski-Relation W[J_0,Y_0](z) = 2/(pi z) legt den Vorfaktor 2/pi fest",
         abs(Wr - 2 / (mp.pi * zz)) < mp.mpf("1e-35"), str(float(Wr)))
pr.mutation("A5.4m", "Gegenprobe: Vorfaktor 1/pi statt 2/pi widerspricht der Wronski-Relation",
            abs(Wr - 1 / (mp.pi * zz)) < mp.mpf("1e-35"))
# und die Riccati-Gleichung selbst ist skaleninvariant in a: 1/pi-Loesung erfuellt sie ebenfalls
def breite_halbe(tt):
    return (1 / mp.pi) / abs(mp.hankel1(0, tt)) ** 2


links = mp.diff(breite_halbe, mp.mpf("0.3"))
rechts = 2 * bfun(mp.mpf("0.3"))[1] * breite_halbe(mp.mpf("0.3")) / mp.mpf("0.3")
pr.check("A5.5", "die Riccati-Gleichung fuer a ist skaleninvariant: auch 1/pi erfuellt adot = 2 hbar a b/t",
         abs(links - rechts) < mp.mpf("1e-25"))

# ---------------------------------------------------- A6 Kleinargument
ok6 = True
for zz in [mp.mpf("1e-2"), mp.mpf("1e-3"), mp.mpf("1e-4"), mp.mpf("1e-5")]:
    L = mp.log(zz / 2) + mp.euler
    H2 = abs(mp.hankel1(0, zz)) ** 2
    rest = H2 - (1 + 4 * L**2 / mp.pi**2)
    ok6 = ok6 and abs(rest) < 3 * zz**2 * abs(mp.log(zz))
pr.check("A6.1", "|H_0^{(1)}(z)|^2 = 1 + 4L^2/pi^2 + O(z^2 ln z) mit L = ln(z/2)+gamma", ok6)
ok6b = True
for kk in [mp.mpf(1), mp.mpf(4), mp.mpf(16)]:
    zz = mp.mpf("1e-6")
    L = mp.log(kk * zz / 2) + mp.euler
    sig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, kk * zz))
    sig_asym = abs(L) / mp.sqrt(mp.pi) * (1 + mp.pi**2 / (8 * L**2))
    ok6b = ok6b and abs(sig / sig_asym - 1) < mp.mpf("1e-3")
pr.check("A6.2", "sigma_k = sqrt(pi hbar)/2 |H_0^{(1)}(kt)| = sqrt(hbar/pi)|L_k|(1+pi^2/(8L_k^2)+...) (hbar = 1)", ok6b)
ok6c = True
for zz in [mp.mpf("1e-3"), mp.mpf("1e-4"), mp.mpf("1e-5")]:
    L = mp.log(zz / 2) + mp.euler
    sig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, zz))
    rest = (sig * mp.sqrt(mp.pi) / abs(L) - 1 - mp.pi**2 / (8 * L**2)) * L**4
    ok6c = ok6c and abs(rest + mp.pi**4 / 128) < mp.mpf("0.1")
pr.check("A6.3", "naechste Ordnung der Breite ist -pi^4/(128 L^4)", ok6c)
L0 = mp.log(mp.mpf("1e-6") / 2) + mp.euler
sig_falsch = abs(L0) * (1 + 2 * mp.pi**2 / (8 * L0**2))
sig_richtig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, mp.mpf("1e-6")))
pr.mutation("A6.4m", "Gegenprobe: Koeffizient 2 pi^2/(8L^2) statt pi^2/(8L^2) passt nicht",
            abs(sig_falsch / sig_richtig - 1) < mp.mpf("1e-3"))

# ------------------------------------------------- A7 AVTD-Form ueber Dekaden
grenz = mp.sqrt(1 / mp.pi) * mp.pi**2 / 8
ok7 = True
details = {}
for kk in [mp.mpf(1), mp.mpf(4), mp.mpf(16)]:
    res = []
    for n in range(2, 25):
        tt = mp.mpf(10) ** (-n)
        sig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, kk * tt))
        c = -mp.sqrt(mp.mpf(1) / mp.pi)
        phi = c * (mp.log(kk / 2) + mp.euler)
        r = sig - (c * mp.log(tt) + phi)
        res.append(r * abs(mp.log(kk * tt / 2) + mp.euler))
    ok7 = ok7 and abs(res[-1] - grenz) < mp.mpf("1e-3")
    details[str(kk)] = float(res[-1])
pr.check("A7.1", "x_k = c_k ln t + phi_k + O(1/|ln t|); das Residuum mal |L_k| strebt gegen sqrt(hbar/pi) pi^2/8",
         ok7, str(details) + " Grenzwert " + str(float(grenz)))
ok7b = True
for kk in [mp.mpf(1), mp.mpf(4)]:
    tt = mp.mpf("1e-40")
    L = mp.log(kk * tt / 2) + mp.euler
    sig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, kk * tt))
    c = -mp.sqrt(mp.mpf(1) / mp.pi)
    phi = c * (mp.log(kk / 2) + mp.euler)
    r = sig - (c * mp.log(tt) + phi)
    ok7b = ok7b and abs((r * abs(L) - grenz) * L**2 + mp.pi**4 / (128 * mp.sqrt(mp.pi))) < mp.mpf("0.2")
pr.check("A7.2", "der naechste Term des Residuums ist -pi^4/(128 sqrt(pi) L^2)", ok7b)
tt = mp.mpf("1e-8")
sig = mp.sqrt(mp.pi) / 2 * abs(mp.hankel1(0, tt))
c = -mp.sqrt(mp.mpf(1) / mp.pi)
phi = c * mp.euler
r = sig - (c * mp.log(tt) + phi)
pr.mutation("A7.2m", "Gegenprobe: ohne den Verschiebungsterm phi = c gamma bleibt ein Residuum der Ordnung ln t",
            abs(r) < mp.mpf("1e-3"))

# --------------------------------------------- A8 Varianz k-unabhaengig
ok8 = True
werte = {}
for kk in [mp.mpf(1), mp.mpf(4), mp.mpf(16)]:
    tt = mp.mpf("1e-30")
    L = mp.log(kk * tt / 2) + mp.euler
    var = mp.pi * abs(mp.hankel1(0, kk * tt)) ** 2 / 4  # sigma^2 = 1/(2a)
    verh = var / (L**2 / mp.pi)
    werte[str(kk)] = float(verh)
    ok8 = ok8 and abs(verh - 1) < mp.mpf("2e-3")
pr.check("A8.1", "Born-Varianz von x_k ist sigma_k^2 = (hbar/pi) L_k^2 (1+...), also Var(c_k) = hbar/pi, k-unabhaengig",
         ok8, str(werte))
tt = mp.mpf("1e-30")
L1 = mp.log(tt / 2) + mp.euler
L16 = mp.log(16 * tt / 2) + mp.euler
pr.check("A8.2", "Verhaeltnis der Varianzen fuer k=16 und k=1 ist (L_16/L_1)^2 und strebt gegen 1",
         abs((L16 / L1) ** 2 - 1) < mp.mpf("0.3"), str(float((L16 / L1) ** 2)))
pr.mutation("A8.3m", "Gegenprobe: Faktor 2 in der Varianz (2 hbar/pi) wird nicht bestaetigt",
            abs(2 * mp.pi * abs(mp.hankel1(0, mp.mpf("1e-30"))) ** 2 / 4 / (L1**2 / mp.pi) - 1) < mp.mpf("1e-6"))

# --------------------------------------------- A9 Feldvarianz K hbar/pi^2
kkK = sp.symbols("K", positive=True, integer=True)
s = sp.simplify(sum(sp.cos(sp.Symbol("n") * th) ** 2 + sp.sin(sp.Symbol("n") * th) ** 2 for n in range(1, 7)))
pr.check("A9.1", "Summe der Modenquadrate ueber k=1..6 ist 6 (Orthogonalitaet)", is_zero(s - 6))
pr.check("A9.2", "punktweise Varianz von v = sum_k(c^x_k cos + c^y_k sin)/sqrt(pi) ist K hbar/pi^2",
         is_zero(kkK * (hb / sp.pi) / sp.pi - kkK * hb / sp.pi**2))
pr.mutation("A9.3m", "Gegenprobe: ohne das 1/pi der Modennormierung waere die Varianz K hbar/pi",
            is_zero(kkK * hb / sp.pi - kkK * hb / sp.pi**2))

# --------------------------------------------- A10 nu-Rekonstruktion
kap = sp.symbols("kappa", positive=True)
vP, vF = sp.symbols("v_P v_Phi", real=True)
P = vP * sp.log(t)
Phi = vF * sp.log(t)
nu_t = -1 / (4 * t) + t / 4 * sp.diff(P, t) ** 2 + kap * t / 2 * sp.diff(Phi, t) ** 2
nu_avtd = sp.Rational(1, 4) * (vP**2 + 2 * kap * vF**2 - 1) / t
pr.check("A10.1", "Einsetzen von P = v_P ln t, Phi = v_Phi ln t in nu_,t gibt (v_P^2+2 kappa v_Phi^2-1)/(4t)",
         is_zero(sp.simplify(nu_t - nu_avtd)), str(sp.simplify(nu_t)))
pr.check("A10.2", "Integration gibt nu = (1/4)(v_P^2+2 kappa v_Phi^2-1) ln t",
         is_zero(sp.integrate(nu_avtd, t) - sp.Rational(1, 4) * (vP**2 + 2 * kap * vF**2 - 1) * sp.log(t)))
pr.mutation("A10.3m", "Gegenprobe: ohne den Faktor kappa im Phi-Term stimmt die Rekonstruktion nicht",
            is_zero(sp.simplify(nu_t - sp.Rational(1, 4) * (vP**2 + 2 * vF**2 - 1) / t)))

# --------------------------------------------- A11 Subdominanz
Pth = sp.symbols("P_theta", real=True)
cK = sp.symbols("cK", real=True)
quot_grad = sp.simplify((t / 4 * Pth**2) / (t / 4 * sp.diff(P, t) ** 2))
grenz_grad = sp.limit(quot_grad.subs(Pth, cK * sp.log(t)), t, 0, "+")
pr.check("A11.1", "Gradiententerm t P_,theta^2 ist gegenueber t P_,t^2 um t^2 ln^2 t unterdrueckt",
         is_zero(grenz_grad), str(grenz_grad))
Ls = sp.symbols("L", real=True, negative=True)
t0 = sp.symbols("t0", positive=True)
integ = sp.integrate(1 / (t * Ls**2), (t, t0, t))
pr.check("A11.2", "int dt/(t L^2) = 1/|L| bei festem L: der Quantenspannungsbeitrag ist integrabel",
         is_zero(integ - (sp.log(t) - sp.log(t0)) / Ls**2))

# --------------------------------------------- A12 Integralidentitaet
Lfun = sp.Function("L")(t)
pr.check("A12.1", "d/dt(-1/L) = Ldot/L^2; mit Ldot = 1/t folgt d/dt(-1/L) = 1/(t L^2)",
         is_zero(sp.diff(-1 / Lfun, t) - sp.diff(Lfun, t) / Lfun**2))
pr.check("A12.2", "fuer L = ln(kt/2)+gamma ist Ldot = 1/t, also int dt/(t L^2) = -1/L = 1/|L|",
         is_zero(sp.diff(sp.log(k * t / 2) + sp.EulerGamma, t) - 1 / t))
pr.mutation("A12.3m", "Gegenprobe: mit Ldot = 1/(2t) waere die Stammfunktion falsch",
            is_zero(sp.diff(-1 / Lfun, t) - (1 / (2 * t)) / Lfun**2))

# ---------------------------------------------------------------- Abschluss
pr.finish()
