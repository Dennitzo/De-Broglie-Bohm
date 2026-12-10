# -*- coding: utf-8 -*-
"""Phase 27: Bohmsche Quantisierung im Gowdy-Traeger (Flaechenzeit, masseloses Skalarfeld).

Modenoperator (eine Definition fuer alle Gruppen):
    H_k = -hbar^2/(2t) d_x^2 + t k^2 x^2 / 2      (orthonormale Moden, je Feld q = P/sqrt(2 kappa) und Phi)
Zustand: Produkt verschobener Gaussfunktionen exp(-A (x-X)^2/2 + i Pc (x-X)/hbar + i gamma).
"""
import sympy as sp
import mpmath as mp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase27_gowdy_bohm")
t, hb = sp.symbols("t hbar", positive=True)
k = sp.symbols("k", positive=True)
x = sp.symbols("x", real=True)


def H_op(psi, var, kk, mass_factor=None):
    """Modenoperator; mass_factor nur fuer Gegenproben (Standard 1/t)."""
    mf = 1 / t if mass_factor is None else mass_factor
    return -hb**2 * mf / 2 * sp.diff(psi, var, 2) + t * kk**2 * var**2 / 2 * psi


A = sp.Function("A")(t); X = sp.Function("X")(t); Pc = sp.Function("Pc")(t); gam = sp.Function("gamma")(t)
Psi = sp.exp(-A * (x - X)**2 / 2 + sp.I * Pc * (x - X) / hb + sp.I * gam)


def koeffizienten(mass_factor=None):
    res = sp.expand(sp.simplify((sp.I * hb * sp.diff(Psi, t) - H_op(Psi, x, k, mass_factor)) / Psi))
    u = sp.symbols("u")
    res_u = sp.expand(res.subs(x, X + u))
    return [sp.simplify(res_u.coeff(u, n)) for n in (2, 1, 0)]


c2, c1, c0 = koeffizienten()
breite = -sp.I * hb / 2 * sp.diff(A, t) + hb**2 * A**2 / (2 * t) - t * k**2 / 2
pr.check("C1.1", "Breite: der Koeffizient von (x-X)^2 ist -(i hbar/2) A' + hbar^2 A^2/(2t) - t k^2/2",
         is_zero(c2 - breite), c2)
c2_alt, _, _ = koeffizienten(mass_factor=1)
pr.mutation("C1.1m", "Operator ohne 1/t (fruehere Fassung) liefert dieselbe Breitengleichung", is_zero(c2_alt - breite))
pr.check("C1.2", "Zentrum: der lineare Koeffizient verschwindet genau fuer X' = Pc/t und Pc' = -t k^2 X",
         is_zero(c1.subs({sp.Derivative(X, t): Pc / t, sp.Derivative(Pc, t): -t * k**2 * X})))
phase = c0.subs({sp.Derivative(X, t): Pc / t})
loes_g = sp.solve(sp.Eq(phase, 0), sp.Derivative(gam, t))[0]
pr.check("C1.3", "Phase: gamma' = -hbar A/(2t) + (Pc^2/(2t) ... klassische Wirkung)/hbar",
         is_zero(loes_g - (-hb * A / (2 * t) + (Pc**2 / (2 * t) - t * k**2 * X**2 / 2) / hb)), loes_g)

# ---------------------------------------------------------------- C2 Linearisierung
w0, w1, w2 = sp.symbols("w0 w1 w2")
A_w = -sp.I * t / hb * w1 / w0
Adot_w = -sp.I / hb * (w1 / w0 + t * w2 / w0 - t * w1**2 / w0**2)
ric = -sp.I * hb / 2 * Adot_w + hb**2 * A_w**2 / (2 * t) - t * k**2 / 2
pr.check("C2.1", "A = -(i t/hbar) w'/w: Breitengleichung = -(t w'' + w' + t k^2 w)/(2w)",
         is_zero(ric + (t * w2 + w1 + t * k**2 * w0) / (2 * w0)))
pr.mutation("C2.1m", "fruehere Fassung: Linearisierung fuehre auf w'' + t k^2 w = 0",
            is_zero(ric + (w2 + t * k**2 * w0) / (2 * w0)))
wf = sp.Function("w")(t)
Afun = -sp.I * t / hb * sp.diff(wf, t) / wf
pr.check("C2.2", "Ableitung von A(t) = -(i t/hbar) w'/w stimmt mit dem Jet Adot ueberein",
         is_zero(sp.diff(Afun, t) - Adot_w.subs({w2: sp.diff(wf, t, 2), w1: sp.diff(wf, t), w0: wf})))
B = sp.symbols("B", real=True)
absPsi = sp.simplify(sp.Abs(sp.exp(-sp.I * B * x**2 / 2)))
pr.check("C2.3", "fruehere Fassung A = iB (B reell) gibt |Psi| = 1, also keinen normierbaren Zustand", absPsi == 1)

# ---------------------------------------------------------------- C3 Realteil, Wronski, Hankel
wr, wi, w1r, w1i, w2r, w2i = sp.symbols("w_r w_i w1_r w1_i w2_r w2_i", real=True)
W0, W1, W2 = wr + sp.I * wi, w1r + sp.I * w1i, w2r + sp.I * w2i
Aw = A_w.subs({w0: W0, w1: W1})
cW = t * sp.im(sp.expand(W1 * sp.conjugate(W0)))
pr.check("C3.1", "Re A = c/(hbar |w|^2) mit c = t Im(w' conj w)",
         is_zero(sp.re(sp.expand(Aw * (wr**2 + wi**2))) - cW / hb))
dc = sp.im(sp.expand(W1 * sp.conjugate(W0))) + t * sp.im(sp.expand(W2 * sp.conjugate(W0))) + t * sp.im(sp.expand(W1 * sp.conjugate(W1)))
w2_loes = sp.solve(sp.Eq(t * W2 + W1 + t * k**2 * W0, 0), [w2r, w2i], dict=True)[0]
pr.check("C3.2", "Abel: d/dt [t Im(w' conj w)] = 0 auf Loesungen der Modengleichung", is_zero(dc.subs(w2_loes)))
pr.mutation("C3.2m", "Abel ohne Reibungsterm (w'' + k^2 w = 0) haelt t Im(w' conj w) nicht konstant",
            is_zero(dc.subs(sp.solve(sp.Eq(W2 + k**2 * W0, 0), [w2r, w2i], dict=True)[0])))
mp.mp.dps = 40
def hankel(kk, tt):
    return mp.besselj(0, kk * tt) + 1j * mp.bessely(0, kk * tt)
def hankel_d(kk, tt):
    return -kk * (mp.besselj(1, kk * tt) + 1j * mp.bessely(1, kk * tt))
cs = [tt * mp.im(hankel_d(kk, tt) * mp.conj(hankel(kk, tt))) for kk in (1, 2, 5) for tt in (mp.mpf("0.5"), mp.mpf(1), mp.mpf(4))]
pr.check("C3.3", "Kontrolle (numerisch): fuer w = H0^(1)(kt) ist c = 2/pi > 0 fuer alle k, t",
         max(abs(c - 2 / mp.pi) for c in cs) < mp.mpf(10)**-30, cs[0])
grossT = [(mp.mpf(2) / mp.pi) / abs(hankel(kk, mp.mpf(200)))**2 / (kk * 200) for kk in (1, 3)]
pr.check("C3.4", "Kontrolle (numerisch): fuer grosse kt gilt hbar Re A -> k t (adiabatischer Grundzustand)",
         max(abs(r - 1) for r in grossT) < mp.mpf("0.01"), grossT)

# ---------------------------------------------------------------- C4 Bohmsche Bahnen
pr.check("C4.1", "Bahnskalierung: -hbar Im A / t = Re(w'/w) = rho'/rho",
         is_zero(-hb * sp.im(sp.expand(Aw * (wr**2 + wi**2))) / t - sp.re(sp.expand(W1 * sp.conjugate(W0)))))
S_phase = -hb * sp.Symbol("ImA") * (x - X)**2 / 2 + Pc * (x - X)
v_bohm = sp.diff(S_phase, x) / t
rho = sp.Function("rho")(t)
rel = -hb * sp.Symbol("ImA") / t
pr.check("C4.2", "verschobener Gauss: Bohm-Geschwindigkeit = X' + (rho'/rho)(x - X) mit X' = Pc/t",
         is_zero(v_bohm.subs(sp.Symbol("ImA"), -t * sp.diff(rho, t) / (hb * rho)) - (Pc / t + sp.diff(rho, t) / rho * (x - X))))
x0, X0 = sp.symbols("x0 X0", real=True)
bahn = X + (x0 - X0) * rho / rho.subs(t, sp.Symbol("t0"))
pr.check("C4.3", "x(t) = X(t) + (x0 - X0) rho(t)/rho(t0) loest die Fuehrungsgleichung",
         is_zero(sp.diff(bahn, t) - (sp.diff(X, t) + sp.diff(rho, t) / rho * (bahn - X))))
pr.check("C4.4", "unverschobener Gauss: Geschwindigkeit -hbar Im(A) x/t ist nicht null (keine stationaere Bahn)",
         not is_zero(sp.diff(-hb * sp.Symbol("ImA") * x**2 / 2, x) / t))

# ---------------------------------------------------------------- C5 Ermakov und Quantenkraft
r, r1, r2, f1, f2, c = sp.symbols("rho rho1 rho2 phi1 phi2 c", positive=True)
WW0, WW1, WW2 = r, r1 + sp.I * r * f1, r2 + 2 * sp.I * r1 * f1 + sp.I * r * f2 - r * f1**2
M = sp.expand(t * WW2 + WW1 + t * k**2 * WW0)
pr.check("C5.1", "Polarform w = rho e^{i phi}: Re = (t rho')' + t k^2 rho - t rho phi'^2, rho Im = (t rho^2 phi')'",
         is_zero(sp.re(M) - (r1 + t * (r2 + k**2 * r - r * f1**2)))
         and is_zero(r * sp.im(M) - (r**2 * f1 + 2 * t * r * r1 * f1 + t * r**2 * f2)))
pr.check("C5.2", "mit t rho^2 phi' = c: Ermakov (t rho')' + t k^2 rho = c^2/(t rho^3)",
         is_zero((t * r * f1**2).subs(f1, c / (t * r**2)) - c**2 / (t * r**3)))
d = sp.symbols("delta", real=True)
a = sp.symbols("a", positive=True)
Qmode = hb**2 * a / (2 * t) - hb**2 * a**2 * d**2 / (2 * t)
R_amp = sp.exp(-a * d**2 / 2)
pr.check("C5.3", "Quantenpotential der Mode: -(hbar^2/2t) R''/R = hbar^2 a/(2t) - hbar^2 a^2 delta^2/(2t), a = Re A",
         is_zero(-hb**2 / (2 * t) * sp.diff(R_amp, d, 2) / R_amp - Qmode))
pr.mutation("C5.3m", "Quantenpotential ohne den Faktor 1/t", is_zero(-hb**2 / 2 * sp.diff(R_amp, d, 2) / R_amp - Qmode))
kraft = -sp.diff(Qmode, d)
pr.check("C5.4", "Quantenkraft -dQ/d delta = hbar^2 a^2 delta/t = c^2 delta/(t rho^4) fuer a = c/(hbar rho^2)",
         is_zero(kraft.subs(a, c / (hb * r**2)) - c**2 * d / (t * r**4)))
rr = sp.Function("rho")(t)
dl = sp.Symbol("delta0") * rr / sp.Symbol("rho0")
erm = sp.Eq(sp.diff(t * sp.diff(rr, t), t), -t * k**2 * rr + c**2 / (t * rr**3))
lhs = sp.diff(t * sp.diff(dl, t), t) + t * k**2 * dl - c**2 * dl / (t * rr**4)
pr.check("C5.5", "Abweichung delta = delta0 rho/rho0 erfuellt (t delta')' + t k^2 delta = Quantenkraft (mit Ermakov)",
         is_zero(lhs.subs(sp.Derivative(rr, (t, 2)), sp.solve(erm, sp.Derivative(rr, (t, 2)))[0])))
# Normerhaltung: d/dt ln( e^{-2 Im gamma} sqrt(pi/Re A) ) = hbar Im A/t - (ReA)'/(2 ReA) = 0
ImA_w = sp.im(sp.expand(Aw * (wr**2 + wi**2))) / (wr**2 + wi**2)
rho_sq = wr**2 + wi**2
rhodot_over_rho = sp.re(sp.expand(W1 * sp.conjugate(W0))) / rho_sq
pr.check("C5.6", "Normerhaltung der Koordinatennorm: hbar Im A/t + rho'/rho = 0 (aus Phasen- und Breitengleichung)",
         is_zero(hb * ImA_w / t + rhodot_over_rho))

# ---------------------------------------------------------------- C6 Feldebene: Quantenpotentialdichte
th = sp.symbols("theta", real=True)
Kc = 2
cx = sp.symbols("cx1:3", real=True); cy = sp.symbols("cy1:3", real=True)
av = sp.symbols("a1:3", positive=True)
basis = []
for i in range(Kc):
    basis.append((cx[i], av[i], sp.cos((i + 1) * th) / sp.sqrt(sp.pi)))
    basis.append((cy[i], av[i], sp.sin((i + 1) * th) / sp.sqrt(sp.pi)))
Rprod = sp.exp(-sum(aa * v**2 for v, aa, _ in basis) / 2)
fd2 = sum(e1 * e2 * sp.diff(Rprod, v1, v2) for v1, _, e1 in basis for v2, _, e2 in basis) / Rprod
F = sum(aa * v * e for v, aa, e in basis)
Qdichte = -hb**2 / (2 * t) * fd2
pr.check("C6.1", "Q(theta) = (hbar^2/2t)[sum_k a_k e_k(theta)^2 - F(theta)^2], F = sum_k a_k delta_k e_k",
         is_zero(sp.simplify(Qdichte - hb**2 / (2 * t) * (sum(aa * e**2 for _, aa, e in basis) - F**2))))
div = sp.simplify(sum(aa * e**2 for _, aa, e in basis))
pr.check("C6.2", "divergenter Anteil sum_k a_k e_k^2 = sum_k a_k/pi ist feld- und theta-unabhaengig",
         is_zero(div - sum(av) / sp.pi))
div_falsch = sp.simplify(av[0] * (sp.cos(th) / sp.sqrt(sp.pi))**2 + 2 * av[0] * (sp.sin(th) / sp.sqrt(sp.pi))**2)
pr.mutation("C6.2m", "verschiedene Breiten fuer cos- und sin-Mode machen den Anteil theta-abhaengig", is_zero(sp.diff(div_falsch, th)))
Qgesamt = sum(hb**2 * aa / (2 * t) - hb**2 * aa**2 * v**2 / (2 * t) for v, aa, _ in basis)
pr.check("C6.3", "int Q(theta) dtheta = Summe der Moden-Quantenpotentiale",
         is_zero(sp.integrate(sp.expand(Qdichte), (th, 0, 2 * sp.pi)) - Qgesamt))
asym = [sum((mp.mpf(2) / mp.pi) / abs(hankel(kk, mp.mpf(3)))**2 for kk in range(1, KK + 1)) / mp.pi for KK in (8, 16, 32)]
ratios = [asym[1] / asym[0], asym[2] / asym[1]]
pr.check("C6.4", "Kontrolle (numerisch): divergenter Anteil waechst wie K^2 (Verhaeltnisse bei Verdopplung gegen 4)",
         all(abs(rt - 4) < mp.mpf("0.3") for rt in ratios), ratios)

# ---------------------------------------------------------------- C7 globale Bedingung
x1, y1 = sp.symbols("x1 y1", real=True)
Ak = sp.symbols("A_k")
Psi_vak = sp.exp(-Ak * (x1**2 + y1**2) / 2)
Khat = lambda f, kk: kk * (x1 * (-sp.I * hb) * sp.diff(f, y1) - y1 * (-sp.I * hb) * sp.diff(f, x1))
pr.check("C7.1", "Vakuumprodukt (gleiche Breite fuer cos- und sin-Mode): K Psi = 0", is_zero(Khat(Psi_vak, 3)))
Psi_ver = sp.exp(-Ak * ((x1 - sp.Symbol("Xc"))**2 + y1**2) / 2)
pr.mutation("C7.1m", "verschobener Gauss erfuellt K Psi = 0", is_zero(Khat(Psi_ver, 3)))
S_vak = -hb * sp.Symbol("ImA") * (x1**2 + y1**2) / 2
L_bohm = 3 * (x1 * sp.diff(S_vak, y1) - y1 * sp.diff(S_vak, x1))
pr.check("C7.2", "fuer K Psi = 0 ist k L_k = k (x p_y - y p_x) mit p = dS identisch null, also entlang jeder Bahn erhalten",
         is_zero(L_bohm))
Qrot = hb**2 * Ak / (2 * t) - hb**2 * Ak**2 * (x1**2 + y1**2) / (2 * t)
pr.check("C7.3", "Drehinvarianz des Quantenpotentials: (x d_y - y d_x) Q = 0, daher dL/dt = 0 entlang der Bahn",
         is_zero(x1 * sp.diff(Qrot, y1) - y1 * sp.diff(Qrot, x1)))

# ---------------------------------------------------------------- C8 inhomogenes Bohm-Feld (numerische Kontrolle)
t0, t1 = mp.mpf(1), mp.mpf(3)
thetas = [2 * mp.pi * j / 64 for j in range(64)]
def bohm_feld(KK, tt):
    return [sum(mp.mpf(kk)**-4 * abs(hankel(kk, tt)) / abs(hankel(kk, t0)) * mp.cos(kk * th_) / mp.sqrt(mp.pi)
                for kk in range(1, KK + 1)) for th_ in thetas]
def klass_feld(KK, tt):
    vals = []
    for th_ in thetas:
        s = 0
        for kk in range(1, KK + 1):
            x_0 = mp.mpf(kk)**-4
            v0 = x_0 * mp.re(hankel_d(kk, t0) * mp.conj(hankel(kk, t0))) / abs(hankel(kk, t0))**2
            J, Y = mp.besselj(0, kk * t0), mp.bessely(0, kk * t0)
            dJ, dY = -kk * mp.besselj(1, kk * t0), -kk * mp.bessely(1, kk * t0)
            al, be = mp.lu_solve(mp.matrix([[J, Y], [dJ, dY]]), mp.matrix([x_0, v0]))
            s += (al * mp.besselj(0, kk * tt) + be * mp.bessely(0, kk * tt)) * mp.cos(kk * th_) / mp.sqrt(mp.pi)
        vals.append(s)
    return vals
f4, f8, f16 = (bohm_feld(K_, t1) for K_ in (4, 8, 16))
d48 = max(abs(a_ - b_) for a_, b_ in zip(f4, f8)); d816 = max(abs(a_ - b_) for a_, b_ in zip(f8, f16))
pr.check("C8.1", "Kontrolle (numerisch): Bohm-Feld P_B(t=3, theta) mit x_k(1) = k^-4 konvergiert in K (K = 4, 8, 16), Fehler faellt bei Verdopplung um mehr als 4",
         d816 < d48 / 4, (d48, d816, d48 / d816))
kl16 = klass_feld(16, t1)
abw = max(abs(a_ - b_) for a_, b_ in zip(f16, kl16))
pr.check("C8.2", "Kontrolle (numerisch): Bohm-Feld weicht vom klassischen Feld gleicher Anfangsdaten ab (Quantenkraft)",
         abw > mp.mpf(10)**-3, abw)

pr.finish()
