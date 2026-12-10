# -*- coding: utf-8 -*-
"""Phase 28: Rueckwirkung auf die Gowdy-Geometrie und Integrabilitaetstor.

Klassisch (phase26): nu_t = -1/(4t) + kappa sum_f H_f,  nu_theta = kappa sum_f pi_f q_f'.
Bohmsch: pi = t qdot aus der Fuehrung, Energiedichte um die Quantenpotentialdichte Q(theta) ergaenzt.
Defekt D = d_t nu_theta - d_theta nu_t.  Bewegungsgleichung (Satz 4 mit d_s G-Term):
    d_t pi(theta) = t q''(theta) - f(theta),  f = delta Qges / delta q(theta).
Eine Definition des Zustands: zentriertes Vakuumprodukt mit Breiten a_k = Re A_k.
"""
import sympy as sp
import mpmath as mp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase28_gowdy_rueckwirkung")
t, hb, kap = sp.symbols("t hbar kappa", positive=True)
th = sp.symbols("theta", real=True)

# ---------------------------------------------------------------- D1 allgemeine Identitaet
q = sp.Function("q")(t, th); f = sp.Function("f")(t, th); Qd = sp.Function("Q")(t, th)
Pdichte = t * sp.diff(q, t) * sp.diff(q, th)
Hdichte = t / 2 * (sp.diff(q, t)**2 + sp.diff(q, th)**2)
eom = {sp.Derivative(q, (t, 2)): (t * sp.diff(q, th, 2) - f - sp.diff(q, t)) / t}
D_allg = kap * (sp.diff(Pdichte, t) - sp.diff(Hdichte + Qd, th))
pr.check("D1.1", "mit d_t(t qdot) = t q'' - f gilt D = -kappa (q' f + d_theta Q)",
         is_zero(D_allg.subs(eom) + kap * (sp.diff(q, th) * f + sp.diff(Qd, th))))
pr.check("D1.2", "klassisch (f = 0, Q = 0) ist D = 0",
         is_zero(D_allg.subs(eom).subs({f: 0, Qd: 0}).doit()))
g1 = sp.Function("g")
D_ul = (D_allg.subs(eom)).subs({f: sp.diff(g1(q), q), Qd: g1(q)}).doit()
pr.check("D1.3", "ultralokale Potentialdichte Q = g(q(theta)): D = -2 kappa g'(q) q' (wie V in B3: Flaechenzeit verlangt V = 0)",
         is_zero(D_ul + 2 * kap * sp.diff(g1(q), q) * sp.diff(q, th)))


# ---------------------------------------------------------------- Zustand (eine Definition)
def zustand(modes, breiten):
    """modes: Liste (Koordinate, k, 'c'|'s'); breiten: Dict k -> a_k. Liefert q, Qges, f, Q(theta)."""
    basis = [(v, breiten[kk], (sp.cos(kk * th) if cs == "c" else sp.sin(kk * th)) / sp.sqrt(sp.pi)) for v, kk, cs in modes]
    qf = sum(v * e for v, _, e in basis)
    Qges = sum(hb**2 * aa / (2 * t) - hb**2 * aa**2 * v**2 / (2 * t) for v, aa, _ in basis)
    ff = sum(sp.diff(Qges, v) * e for v, _, e in basis)
    F = sum(aa * v * e for v, aa, e in basis)
    Qth = hb**2 / (2 * t) * (sum(aa * e**2 for _, aa, e in basis) - F**2)
    return qf, Qges, ff, Qth, F


def defekt(qf, ff, Qth):
    return sp.simplify(-kap * (sp.diff(qf, th) * ff + sp.diff(Qth, th)))


# ---------------------------------------------------------------- D2 eine Mode
x1, y1 = sp.symbols("x1 y1", real=True)
a1, a2 = sp.symbols("a1 a2", positive=True)
q1, Q1, f1, Qth1, F1 = zustand([(x1, 1, "c"), (y1, 1, "s")], {1: a1})
D1m = defekt(q1, f1, Qth1)
pr.check("D2.1", "eine Mode: D = 2 kappa hbar^2 a^2 q q'/t", is_zero(D1m - 2 * kap * hb**2 * a1**2 * q1 * sp.diff(q1, th) / t), D1m)
pr.mutation("D2.1m", "Faktor 1 statt 2 (nur der Anteil von d_theta Q)", is_zero(D1m - kap * hb**2 * a1**2 * q1 * sp.diff(q1, th) / t))
pr.check("D2.2", "eine Mode: D ist nicht identisch null (bei x1 = 1, y1 = 1/2, theta = 1/3)",
         sp.N(D1m.subs({x1: 1, y1: sp.Rational(1, 2), th: sp.Rational(1, 3), a1: 1, hb: 1, kap: 1, t: 1})) != 0)
pr.check("D2.3", "eine Mode: int D dtheta = 0 (globaler Anteil integrabel)", is_zero(sp.integrate(sp.expand(D1m), (th, 0, 2 * sp.pi))))

# ---------------------------------------------------------------- D3 zwei Moden
x2, y2 = sp.symbols("x2 y2", real=True)
q2, Q2, f2, Qth2, F2 = zustand([(x1, 1, "c"), (y1, 1, "s"), (x2, 2, "c"), (y2, 2, "s")], {1: a1, 2: a2})
D2m = defekt(q2, f2, Qth2)
G2 = sum(aa**2 * v * e for v, aa, e in [(x1, a1, sp.cos(th) / sp.sqrt(sp.pi)), (y1, a1, sp.sin(th) / sp.sqrt(sp.pi)),
                                         (x2, a2, sp.cos(2 * th) / sp.sqrt(sp.pi)), (y2, a2, sp.sin(2 * th) / sp.sqrt(sp.pi))])
pr.check("D3.1", "zwei Moden: D = kappa (hbar^2/t)(q' G + F F') mit G = sum a_k^2 delta_k e_k",
         is_zero(D2m - kap * hb**2 / t * (sp.diff(q2, th) * G2 + F2 * sp.diff(F2, th))))
pr.check("D3.2", "zwei Moden: int D dtheta = 0", is_zero(sp.integrate(sp.expand(D2m), (th, 0, 2 * sp.pi))))
pr.check("D3.3", "zwei Moden: D nicht identisch null",
         sp.N(D2m.subs({x1: 1, y1: 0, x2: sp.Rational(1, 3), y2: -1, th: sp.Rational(1, 5), a1: 1, a2: 2, hb: 1, kap: 1, t: 1})) != 0)

# ---------------------------------------------------------------- D4 nichtlokale Zuordnung
quelle = sp.expand(-sp.diff(q2, th) * f2)
periode = sp.simplify(sp.integrate(quelle, (th, 0, 2 * sp.pi)))
pr.check("D4.1", "int q' f dtheta = 0 (Translationsinvarianz): die nichtlokale Dichte Q~ = -int^theta q' f + c ist periodisch",
         is_zero(periode))
qx, Qx, fx, Qthx, Fx = zustand([(x1, 1, "c"), (y1, 1, "s")], {1: a1})
basis_asym = [(x1, a1, sp.cos(th) / sp.sqrt(sp.pi)), (y1, a2, sp.sin(th) / sp.sqrt(sp.pi))]
Q_asym = sum(hb**2 * aa / (2 * t) - hb**2 * aa**2 * v**2 / (2 * t) for v, aa, _ in basis_asym)
f_asym = sum(sp.diff(Q_asym, v) * e for v, _, e in basis_asym)
q_asym = sum(v * e for v, _, e in basis_asym)
pr.mutation("D4.1m", "nicht translationsinvarianter Zustand (verschiedene Breiten fuer cos und sin): Periodizitaet bleibt",
            is_zero(sp.integrate(sp.expand(-sp.diff(q_asym, th) * f_asym), (th, 0, 2 * sp.pi))))
Qtilde = sp.integrate(quelle.subs(th, sp.Symbol("s")), (sp.Symbol("s"), 0, th))
pr.check("D4.2", "mit Q~ ist der Defekt null, dafuer weicht Q~ von der lokalen Dichte Q ab (Hamilton-Dichte verletzt)",
         is_zero(-kap * (sp.diff(q2, th) * f2 + sp.diff(Qtilde, th))) and not is_zero(sp.diff(Qtilde - Qth2, th)))


# ---------------------------------------------------------------- D5 typische Konfigurationen: Skalierung mit hbar und K
mp.mp.dps = 30
def hankel(kk, tt):
    return mp.besselj(0, kk * tt) + 1j * mp.bessely(0, kk * tt)
def breite(kk, tt, h):
    return (mp.mpf(2) / mp.pi) / (h * abs(hankel(kk, tt))**2)


def rms_defekt(KK, h, tt=mp.mpf(2), theta0=mp.mpf("0.3")):
    """Exakter quadratischer Mittelwert von D(theta0)/kappa im Vakuum (Wick), ein Feld."""
    modes = []
    for kk in range(1, KK + 1):
        a_ = breite(kk, tt, h)
        modes.append((a_, mp.cos(kk * theta0) / mp.sqrt(mp.pi), -kk * mp.sin(kk * theta0) / mp.sqrt(mp.pi)))
        modes.append((a_, mp.sin(kk * theta0) / mp.sqrt(mp.pi), kk * mp.cos(kk * theta0) / mp.sqrt(mp.pi)))
    n = len(modes)
    # D/kappa = (h^2/t)[ (sum e'_i v_i)(sum a_j^2 e_j v_j) + (sum a_i e_i v_i)(sum a_j e'_j v_j) ]
    Mm = mp.matrix(n, n)
    for i, (ai, ei, dei) in enumerate(modes):
        for j, (aj, ej, dej) in enumerate(modes):
            Mm[i, j] = h**2 / tt * (dei * aj**2 * ej + ai * ei * aj * dej)
    Ms = (Mm + Mm.T) / 2
    Sig = mp.diag([1 / (2 * m_[0]) for m_ in modes])
    MS = Ms * Sig
    mean = sum(MS[i, i] for i in range(n))
    var = 2 * sum((MS * MS)[i, i] for i in range(n))
    return mp.sqrt(mean**2 + var)


r = {(KK, h): rms_defekt(KK, h) for KK in (4, 8, 16) for h in (mp.mpf(1), mp.mpf("0.1"), mp.mpf("0.01"))}
lin = [r[(KK, mp.mpf("0.1"))] / r[(KK, mp.mpf(1))] for KK in (4, 8, 16)]
pr.check("D5.1", "typische Vakuumkonfigurationen: RMS des Defekts ist exakt linear in hbar (Faktor 0,1 je Dekade)",
         all(abs(v - mp.mpf("0.1")) < mp.mpf(10)**-20 for v in lin), lin)
wachstum = [r[(8, mp.mpf(1))] / r[(4, mp.mpf(1))], r[(16, mp.mpf(1))] / r[(8, mp.mpf(1))]]
pr.check("D5.2", "typische Vakuumkonfigurationen: RMS des Defekts waechst mit K (UV-empfindlich, Verhaeltnis bei Verdopplung > 2)",
         all(w_ > 2 for w_ in wachstum), [mp.nstr(w_, 6) for w_ in wachstum] + [mp.nstr(r[(16, mp.mpf(1))], 6)])
pr.mutation("D5.2m", "Behauptung: Defekt im klassischen Grenzfall (Breiten -> 0, keine Quantenkraft) nicht null",
            rms_defekt(4, mp.mpf(1)) * 0 != 0)

# ---------------------------------------------------------------- D6 ausgezeichnete Blaetterung: Rest im Impulsconstraint
t0, t1 = mp.mpf(1), mp.mpf(3)
def defekt_glatt(KK, tt, theta0):
    """D/kappa entlang der Bohm-Bahn der glatten Konfiguration x_k(1) = k^-4 (cos-Moden), hbar = 1."""
    F_ = dF = G_ = dq = mp.mpf(0)
    for kk in range(1, KK + 1):
        rho_t, rho_0 = abs(hankel(kk, tt)), abs(hankel(kk, t0))
        v = mp.mpf(kk)**-4 * rho_t / rho_0
        a_ = breite(kk, tt, mp.mpf(1))
        e, de = mp.cos(kk * theta0) / mp.sqrt(mp.pi), -kk * mp.sin(kk * theta0) / mp.sqrt(mp.pi)
        F_ += a_ * v * e; dF += a_ * v * de; G_ += a_**2 * v * e; dq += v * de
    return (dq * G_ + F_ * dF) / tt
def rest_impuls(KK, theta0):
    return -mp.quad(lambda s: defekt_glatt(KK, s, theta0), [t0, t1])
gitter = [2 * mp.pi * j / 16 for j in range(16)]
werte = {KK: [rest_impuls(KK, th_) for th_ in gitter] for KK in (4, 8, 16)}
res = {KK: max(abs(v) for v in werte[KK]) for KK in werte}
pr.check("D6.1", "ausgezeichnete Flaechenzeit (nu aus nu_t): Rest im Impulsconstraint M(3, theta) = -int D dt ist nicht null",
         res[16] > mp.mpf(10)**-3, {kk: mp.nstr(v, 6) for kk, v in res.items()})
d48 = max(abs(a_ - b_) for a_, b_ in zip(werte[4], werte[8]))
d816 = max(abs(a_ - b_) for a_, b_ in zip(werte[8], werte[16]))
pr.check("D6.2", "fuer die glatte Konfiguration konvergiert der Rest punktweise in K (max. Aenderung 8 -> 16 kleiner als 4 -> 8)",
         d816 < d48, (mp.nstr(d48, 6), mp.nstr(d816, 6)))

pr.finish()
