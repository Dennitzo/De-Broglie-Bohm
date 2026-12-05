#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Phase 12 -- Verallgemeinertes Bohmsches Gleichungssystem (Publikation, Kapitel 22).

Symbolische Pruefung der Saetze des Kapitels auf einer pseudo-Riemannschen
Konfigurationsmannigfaltigkeit (Q, G) mit reellem Potential, reellem
Eichpotential und Kruemmungskopplung xi:

  T1  Stromidentitaet            div J = -(2/hbar) Im(conj(Psi) H Psi)
  T2  Polarzerlegung             Zustandsgleichung <=> HJ + Kontinuitaet
  T3  Aequivarianz               Transport des Dichtequotienten
  T4  Bewegungsgleichung         kovariante Beschleunigung = Kraefte
  T5  Energie-/Constraintbilanz  und mechanisches erstes Integral (E' = -3HE)
  T6  Konforme Kovarianz         Lapse-Reskalierung, Defekt fuer xi != xi_D,
                                 Anwendung auf M^(n) (gamma_n)
  T7  Lineare Constraints        Killing-Felder, Shift-Unabhaengigkeit, Impulsbilanz
  T9  Mehrkomponentiger Zustand  Stromidentitaet fuer C^2-wertiges Psi
  T10 Rueckfuehrungen            Teilchen, endliches Modell, Minisuperspace

Alle Pruefungen sind exakte symbolische Identitaeten (sympy); es gibt keine
numerische Toleranz. Ergebnispapier: phase12_verallgemeinertes_system.json.

Aufruf:  python work/phase12_verallgemeinertes_system.py
"""
import json
import os
import sys
import time

import sympy as sp

T0 = time.time()
CHECKS = []


def zero_rational(expr):
    """Exakter Nulltest fuer rationale (bzw. algebraische) Ausdruecke: Normalform per cancel."""
    return sp.cancel(sp.together(expr)) == 0


def zero(expr):
    """Exakter Nulltest: mehrere Normalformen, niemals numerisch."""
    e = sp.expand(expr)
    if e == 0:
        return True
    e = sp.powsimp(sp.expand(sp.together(e)), force=False)
    if e == 0:
        return True
    try:
        e2 = sp.cancel(sp.together(e))
        if e2 == 0:
            return True
    except Exception:
        pass
    e3 = sp.simplify(e)
    return e3 == 0


def check(name, ok, detail=""):
    ok = bool(ok)
    CHECKS.append({"name": name, "pass": ok, "detail": detail})
    print(("  ok   " if ok else "  FAIL ") + name + (("  [" + detail + "]") if detail else ""))
    sys.stdout.flush()


hbar = sp.Symbol("hbar", positive=True)
I = sp.I


def cnj(z):
    """Komplexkonjugation fuer Ausdruecke aus reellen Funktionen: I -> -I."""
    return z.subs(I, -I)


def imag(z):
    """Imaginaerteil fuer Ausdruecke aus reellen Funktionen (exakte Aufspaltung nach I)."""
    z = sp.expand(sp.powsimp(sp.expand(z)))
    return sp.expand((z - cnj(z)) / (2 * I))


# ---------------------------------------------------------------------------
# Geometrie
# ---------------------------------------------------------------------------
class Geom:
    """Pseudo-Riemannsche Metrik in Koordinaten; keine Annahme an die Signatur.

    Die Volumendichte rho = sqrt(|det g|) tritt nur ueber
    d_A ln rho = (d_A det g)/(2 det g) auf; das ist vorzeichenunabhaengig.
    """

    def __init__(self, coords, g):
        self.x = list(coords)
        self.D = len(self.x)
        self.g = sp.Matrix(g)
        self.det = sp.factor(self.g.det())
        self.ginv = (self.g.adjugate() / self.det).applyfunc(sp.together)
        self.dlnrho = [sp.diff(self.det, xi) / (2 * self.det) for xi in self.x]
        self._gamma = None

    def up(self, cov):
        return [sum(self.ginv[a, b] * cov[b] for b in range(self.D)) for a in range(self.D)]

    def grad(self, f):
        return self.up([sp.diff(f, xi) for xi in self.x])

    def div(self, V):
        return sum(sp.diff(V[a], self.x[a]) + self.dlnrho[a] * V[a] for a in range(self.D))

    def lap(self, f):
        return self.div(self.grad(f))

    def norm2(self, cov):
        return sum(self.ginv[a, b] * cov[a] * cov[b] for a in range(self.D) for b in range(self.D))

    def gauge_cov(self, f, Acov):
        """D_A f = d_A f - (i/hbar) A_A f (kovariante Komponenten)."""
        return [sp.diff(f, self.x[a]) - I / hbar * Acov[a] * f for a in range(self.D)]

    def gauge_lap(self, f, Acov):
        """D^A D_A f mit D_A = nabla_A - (i/hbar) A_A."""
        V = self.up(self.gauge_cov(f, Acov))
        return self.div(V) - I / hbar * sum(Acov[a] * V[a] for a in range(self.D))

    def christoffel(self):
        if self._gamma is None:
            D, x, g, gi = self.D, self.x, self.g, self.ginv
            G = [[[0] * D for _ in range(D)] for _ in range(D)]
            for a in range(D):
                for b in range(D):
                    for c in range(b, D):
                        val = sum(
                            gi[a, d] * (sp.diff(g[d, c], x[b]) + sp.diff(g[d, b], x[c]) - sp.diff(g[b, c], x[d]))
                            for d in range(D)
                        ) / 2
                        val = sp.together(val)
                        G[a][b][c] = val
                        G[a][c][b] = val
            self._gamma = G
        return self._gamma

    def scalar_curvature(self):
        """Konvention: R^a_{bcd} = d_c G^a_{bd} - d_d G^a_{bc} + G^a_{ce} G^e_{bd} - G^a_{de} G^e_{bc},
        R_{bd} = R^a_{bad}; die Einheitssphaere hat positive Skalarkruemmung."""
        D, x, gi = self.D, self.x, self.ginv
        G = self.christoffel()
        Ric = sp.zeros(D, D)
        for b in range(D):
            for d in range(D):
                s = 0
                for a in range(D):
                    s += sp.diff(G[a][b][d], x[a]) - sp.diff(G[a][b][a], x[d])
                    for e in range(D):
                        s += G[a][a][e] * G[e][b][d] - G[a][d][e] * G[e][b][a]
                Ric[b, d] = s
        return sum(gi[b, d] * Ric[b, d] for b in range(D) for d in range(D))


def rfun(name, *args):
    return sp.Function(name, real=True)(*args)


x, y, z, w, t, tau = sp.symbols("x y z w t tau", real=True)

# generische 2D-Metrik beliebiger Signatur
E2, F2, G2 = rfun("E", x, y), rfun("F", x, y), rfun("G", x, y)
geo2 = Geom([x, y], [[E2, F2], [F2, G2]])


# ---------------------------------------------------------------------------
print("T0  Konventionskontrollen")
th, ph = sp.symbols("theta phi", real=True)
sphere = Geom([th, ph], [[1, 0], [0, sp.sin(th) ** 2]])
check("T0.1 Einheitssphaere S^2 hat Skalarkruemmung +2", zero(sphere.scalar_curvature() - 2))
r3 = Geom([x, y, z], sp.diag(-1, 1, 1))
f3 = rfun("f", x, y, z)
check("T0.2 flache Lorentz-Metrik: Laplace-Beltrami = -d_x^2 + d_y^2 + d_z^2",
      zero(r3.lap(f3) - (-sp.diff(f3, x, 2) + sp.diff(f3, y, 2) + sp.diff(f3, z, 2))))


# ---------------------------------------------------------------------------
print("T1  Stromidentitaet (generische 2D-Metrik, generisches Eichpotential)")
u_, w_ = rfun("u", x, y), rfun("w", x, y)
Psi = u_ + I * w_
A2 = [rfun("A1", x, y), rfun("A2", x, y)]
V2 = rfun("V", x, y)  # reelles Gesamtpotential U + (hbar^2 xi/2) R


def Hop(geo, f, Acov, V):
    return -hbar ** 2 / 2 * geo.gauge_lap(f, Acov) + V * f


def current(geo, f, Acov):
    """J^A = hbar Im(conj(f) D^A f)."""
    Dup = geo.up(geo.gauge_cov(f, Acov))
    return [hbar * imag((cnj(f) * Dup[a])) for a in range(geo.D)]


J2 = current(geo2, Psi, A2)
lhs = geo2.div(J2)
rhs = -2 / hbar * imag((cnj(Psi) * Hop(geo2, Psi, A2, V2)))
check("T1.1 div J = -(2/hbar) Im(conj(Psi) H Psi), D=2 generisch", zero(lhs - rhs))
R2sq = sp.expand(cnj(Psi) * Psi)
Jalt = [hbar * sum(geo2.ginv[a, b] * (u_ * sp.diff(w_, [x, y][b]) - w_ * sp.diff(u_, [x, y][b])) for b in range(2))
        - R2sq * geo2.up(A2)[a] for a in range(2)]
check("T1.2 J^A = hbar G^{AB} Im(conj(Psi) d_B Psi) - |Psi|^2 A^A", all(zero(J2[a] - Jalt[a]) for a in range(2)))

# 3D, generische Diagonalmetrik mit Signatur (-,+,+)
a1, a2, a3 = rfun("a1", x, y, z), rfun("a2", x, y, z), rfun("a3", x, y, z)
geo3 = Geom([x, y, z], sp.diag(-a1, a2, a3))
u3, w3 = rfun("u", x, y, z), rfun("w", x, y, z)
Psi3 = u3 + I * w3
A3 = [rfun("A1", x, y, z), rfun("A2", x, y, z), rfun("A3", x, y, z)]
V3 = rfun("V", x, y, z)
J3 = current(geo3, Psi3, A3)
check("T1.3 Stromidentitaet, D=3, Signatur (-,+,+), generische Diagonalmetrik",
      zero(geo3.div(J3) + 2 / hbar * imag((cnj(Psi3) * Hop(geo3, Psi3, A3, V3)))))

# zeitabhaengige Fassung: d_t|Psi|^2 + N div J = (2/hbar) Im(conj(Psi) Res), Res = i hbar d_t Psi - N H Psi
ut, wt = rfun("u", x, y, t), rfun("w", x, y, t)
Psit = ut + I * wt
At = [rfun("A1", x, y, t), rfun("A2", x, y, t)]
Vt = rfun("V", x, y, t)
Nt = sp.Function("N", positive=True)(t)
Res = I * hbar * sp.diff(Psit, t) - Nt * Hop(geo2, Psit, At, Vt)
lhs = sp.diff(sp.expand(cnj(Psit) * Psit), t) + Nt * geo2.div(current(geo2, Psit, At))
rhs = 2 / hbar * imag((cnj(Psit) * Res))
check("T1.4 d_t|Psi|^2 + N div J = (2/hbar) Im(conj(Psi)(i hbar d_t - N H)Psi)", zero(lhs - rhs))


# ---------------------------------------------------------------------------
print("T2  Polarzerlegung (generische 2D-Metrik, Zeit, Lapse N(t), Eichpotential)")
r_ = rfun("r", x, y, t)
R_ = sp.exp(r_)  # R > 0
S_ = rfun("S", x, y, t)
PsiP = R_ * sp.exp(I * S_ / hbar)
P = [sp.diff(S_, [x, y][a]) - At[a] for a in range(2)]
Pup = geo2.up(P)
Q_ = -hbar ** 2 / 2 * geo2.lap(R_) / R_
HJ = sp.diff(S_, t) + Nt * (geo2.norm2(P) / 2 + Vt + Q_)
CONT = sp.diff(R_ ** 2, t) + Nt * geo2.div([R_ ** 2 * Pup[a] for a in range(2)])
lhs = sp.exp(-I * S_ / hbar) * (I * hbar * sp.diff(PsiP, t) - Nt * Hop(geo2, PsiP, At, Vt))
rhs = -R_ * HJ + I * hbar / (2 * R_) * CONT
check("T2.1 exp(-iS/hbar)(i hbar d_t - N H)Psi = -R*HJ + (i hbar/2R)*KONT", zero(sp.expand(lhs - rhs)))
Jpol = current(geo2, PsiP, At)
check("T2.2 J^A = R^2 G^{AB}(d_B S - A_B) in Polarform",
      all(zero(sp.simplify(Jpol[a] - R_ ** 2 * Pup[a])) for a in range(2)))


# ---------------------------------------------------------------------------
print("T3  Aequivarianz: Transport des Dichtequotienten")
f_ = rfun("f", x, y, t)
v = [rfun("v1", x, y, t), rfun("v2", x, y, t)]
rho2 = rfun("rho", x, y, t)  # steht fuer R^2
lhs = sp.diff(f_ * rho2, t) + geo2.div([f_ * rho2 * v[a] for a in range(2)])
rhs = rho2 * (sp.diff(f_, t) + sum(v[a] * sp.diff(f_, [x, y][a]) for a in range(2))) + f_ * (
    sp.diff(rho2, t) + geo2.div([rho2 * v[a] for a in range(2)]))
check("T3.1 d_t(f rho) + div(f rho v) = rho (d_t + v.grad) f + f (d_t rho + div(rho v))", zero(lhs - rhs))
wv = [rfun("w1", x, y, t), rfun("w2", x, y, t)]
lhs = geo2.div([rho2 * (v[a] + wv[a] / rho2) for a in range(2)]) - geo2.div([rho2 * v[a] for a in range(2)])
check("T3.2 Zusatzfeld w/rho aendert die Kontinuitaet genau um div w", zero(lhs - geo2.div(wv)))


# ---------------------------------------------------------------------------
print("T4  Bewegungsgleichung zweiter Ordnung (generische 2D-Metrik)")
S4 = rfun("S", x, y, tau)
A4 = [rfun("A1", x, y, tau), rfun("A2", x, y, tau)]
W4 = rfun("W", x, y, tau)  # W = U + (hbar^2 xi/2) R + Q
X2 = [x, y]
P4 = [sp.diff(S4, X2[a]) - A4[a] for a in range(2)]
u4 = geo2.up(P4)
h4 = sp.diff(S4, tau) + geo2.norm2(P4) / 2 + W4  # HJ-Rest
Gam = geo2.christoffel()
acc_cov = [sp.diff(P4[a], tau) + sum(u4[b] * (sp.diff(P4[a], X2[b]) - sum(Gam[c][b][a] * P4[c] for c in range(2)))
                                     for b in range(2)) for a in range(2)]
Fab = [[sp.diff(A4[b], X2[a]) - sp.diff(A4[a], X2[b]) for b in range(2)] for a in range(2)]
force = [-sp.diff(W4, X2[a]) - sp.diff(A4[a], tau) + sum(Fab[a][b] * u4[b] for b in range(2)) + sp.diff(h4, X2[a])
         for a in range(2)]
check("T4.1 D u_A/d tau = -d_A W - d_tau A_A + F_AB u^B + d_A(HJ-Rest)",
      all(zero(sp.simplify(acc_cov[a] - force[a])) for a in range(2)))
acc_con = [sp.diff(u4[a], tau) + sum(u4[b] * sp.diff(u4[a], X2[b]) for b in range(2))
           + sum(Gam[a][b][c] * u4[b] * u4[c] for b in range(2) for c in range(2)) for a in range(2)]
acc_up = geo2.up(acc_cov)
check("T4.2 d^2q^A/d tau^2 + Gamma^A_BC q'^B q'^C = G^{AB} (D u_B/d tau)",
      all(zero(sp.simplify(acc_con[a] - acc_up[a])) for a in range(2)))


# ---------------------------------------------------------------------------
print("T5  Energie- und Constraintbilanz")
E5 = geo2.norm2(P4) / 2 + W4
dE = sp.diff(E5, tau) + sum(u4[a] * sp.diff(E5, X2[a]) for a in range(2))
rhs = sp.diff(W4, tau) - sum(u4[a] * sp.diff(A4[a], tau) for a in range(2)) + sum(
    u4[a] * sp.diff(h4, X2[a]) for a in range(2))
check("T5.1 dE/d tau = d_tau W - u^A d_tau A_A + u^A d_A(HJ-Rest)", zero(sp.simplify(dE - rhs)))

# mechanisches erstes Integral: L = (1/2) G_AB q'^A q'^B - W(q), generische 2D-Metrik
v1, v2 = sp.symbols("v1 v2", real=True)
vv = [v1, v2]
Wm = rfun("W", x, y)
accm = [-sum(Gam[a][b][c] * vv[b] * vv[c] for b in range(2) for c in range(2)) - geo2.up(
    [sp.diff(Wm, x), sp.diff(Wm, y)])[a] for a in range(2)]
Cm = sum(geo2.g[a, b] * vv[a] * vv[b] for a in range(2) for b in range(2)) / 2 + Wm
dCm = sum(sp.diff(Cm, X2[a]) * vv[a] for a in range(2)) + sum(sp.diff(Cm, vv[a]) * accm[a] for a in range(2))
check("T5.2 C_mech = (1/2) G q'q' + W ist erstes Integral der Euler-Lagrange-Gleichungen", zero(sp.simplify(dCm)))

# Anschluss an Publikation 8.4/9.5: E = H^2 - sum v^2 - 2 beta U - 2 beta e^{-3 alpha} Q_M
beta = sp.Symbol("beta", positive=True)
al = sp.Symbol("alpha", real=True)
for n in (1, 2, 3):
    phis = sp.symbols("phi1:%d" % (n + 1), real=True)
    Hh = sp.Symbol("H", real=True)
    vs = sp.symbols("v1:%d" % (n + 1), real=True)
    Un = sp.Function("U", real=True)(*phis)
    Qn = sp.Function("Q", real=True)(al, *phis)
    # Euler-Lagrange zu L_Q = e^{3a}/(2 beta)(-a'^2 + sum phi'^2) - e^{3a} U - Q (N = 1)
    dH = -3 * Hh ** 2 + sp.Rational(3, 2) * (Hh ** 2 - sum(vi ** 2 for vi in vs)) + 3 * beta * Un + beta * sp.exp(
        -3 * al) * sp.diff(Qn, al)
    dv = [-3 * Hh * vs[i] - beta * sp.diff(Un, phis[i]) - beta * sp.exp(-3 * al) * sp.diff(Qn, phis[i]) for i in
          range(n)]
    Ep = Hh ** 2 - sum(vi ** 2 for vi in vs) - 2 * beta * Un - 2 * beta * sp.exp(-3 * al) * Qn
    Cmech = sp.exp(3 * al) / (2 * beta) * (-Hh ** 2 + sum(vi ** 2 for vi in vs)) + sp.exp(3 * al) * Un + Qn
    dEp = sp.diff(Ep, al) * Hh + sum(sp.diff(Ep, phis[i]) * vs[i] for i in range(n)) + sp.diff(Ep, Hh) * dH + sum(
        sp.diff(Ep, vs[i]) * dv[i] for i in range(n))
    check("T5.3 n=%d: E = -2 beta e^{-3 alpha} C_mech" % n, zero(Ep + 2 * beta * sp.exp(-3 * al) * Cmech))
    check("T5.4 n=%d: E' = -3 H E (Fortpflanzung des mechanischen Constraints)" % n, zero(sp.simplify(dEp + 3 * Hh * Ep)))


# ---------------------------------------------------------------------------
print("T6  Konforme Kovarianz und Lapse-Reskalierung")
xiD = lambda D: sp.Rational(D - 2, 4 * (D - 1))


def conf(geo, om):
    return Geom(geo.x, sp.exp(2 * om) * geo.g)


# (a) Transformationsregel des eichkovarianten Laplace-Operators
om2 = rfun("omega", x, y)
geo2c = conf(geo2, om2)
lhs = geo2c.gauge_lap(Psi, A2)
rhs = sp.exp(-2 * om2) * geo2.gauge_lap(Psi, A2)
check("T6.1 D=2: eichkovarianter Laplace-Beltrami ist konform kovariant (Gewicht -2)", zero(sp.simplify(lhs - rhs)))

om3 = rfun("omega", x, y, z)
geo3c = conf(geo3, om3)
D3 = 3
DPsi3 = geo3.gauge_cov(Psi3, A3)
gradom3 = [sp.diff(om3, xi) for xi in [x, y, z]]
lhs = geo3c.gauge_lap(Psi3, A3)
rhs = sp.exp(-2 * om3) * (geo3.gauge_lap(Psi3, A3) + (D3 - 2) * sum(
    geo3.ginv[a, b] * gradom3[a] * DPsi3[b] for a in range(3) for b in range(3)))
check("T6.2 D=3: Lap~ f = e^{-2 om}[Lap f + (D-2) G^{AB} d_A om D_B f] (generische Diagonalmetrik, Eichfeld)",
      zero(sp.simplify(sp.expand(lhs - rhs))))

b1, b2, b3, b4 = [rfun("b%d" % i, x, y, z, w) for i in range(1, 5)]
geo4 = Geom([x, y, z, w], sp.diag(-b1, b2, b3, b4))
om4 = rfun("omega", x, y, z, w)
geo4c = conf(geo4, om4)
f4 = rfun("f", x, y, z, w)
lhs = geo4c.lap(f4)
rhs = sp.exp(-2 * om4) * (geo4.lap(f4) + 2 * sum(geo4.ginv[a, a] * sp.diff(om4, geo4.x[a]) * sp.diff(f4, geo4.x[a])
                                                 for a in range(4)))
check("T6.3 D=4: Lap~ f = e^{-2 om}[Lap f + (D-2) G^{AB} d_A om d_B f] (generische Diagonalmetrik)",
      zero(sp.simplify(sp.expand(lhs - rhs))))


# (b) Transformationsregel der Skalarkruemmung (konkrete nichtflache Metriken, generisches omega)
def curv_rule(geo, om, label):
    D = geo.D
    Rg = geo.scalar_curvature()
    Rc = conf(geo, om).scalar_curvature()
    dom = [sp.diff(om, xi) for xi in geo.x]
    rule = sp.exp(-2 * om) * (Rg - 2 * (D - 1) * geo.lap(om) - (D - 2) * (D - 1) * geo.norm2(dom))
    check("T6.4 %s: R~ = e^{-2 om}[R - 2(D-1) Lap om - (D-2)(D-1)|grad om|^2]" % label,
          (zero_rational(Rc - rule) if geo.D > 2 else zero(Rc - rule)))
    return Rg, Rc


# D>=3: konkrete, nichtkonstante Konformfaktoren (exakte Rechnung, schneller als generisches omega)
oc3 = sp.log(1 + x ** 2 + y ** 2 * z ** 2) / 2   # ln Omega, Omega^2 rational und positiv
oc4 = sp.log(2 + x ** 2 * w ** 2 + y ** 2) / 2
geo2k = Geom([x, y], [[-(1 + y ** 2), x * y / 3], [x * y / 3, sp.exp(x) + y ** 2]])
Rg2, Rc2 = curv_rule(geo2k, om2, "D=2, nichtdiagonal, Signatur (-,+)")
geo3k = Geom([x, y, z], sp.diag(-(1 + y ** 2 * z ** 2), 1 + x ** 2 + z ** 2, 2 + x * y + y ** 2))
Rg3, Rc3 = curv_rule(geo3k, oc3, "D=3, Signatur (-,+,+)")
geo3r = Geom([x, y, z], [[1 + y ** 2, x / 4, 0], [x / 4, 2 + z ** 2, y / 5], [0, y / 5, 1 + x ** 2]])
Rg3r, Rc3r = curv_rule(geo3r, oc3, "D=3, nichtdiagonal, Riemannsch")
geo4k = Geom([x, y, z, w], sp.diag(-(1 + y ** 2), 1 + x ** 2 * w ** 2, 1 + z ** 2 * x ** 2, 2 + y * w))
Rg4, Rc4 = curv_rule(geo4k, oc4, "D=4, Signatur (-,+,+,+)")


# (c) Kovarianz des konformen Operators L_xi = -D^A D_A + xi R und Defekt fuer xi != xi_D
def conf_op_check(geo, om, f, Acov, Rg, Rc, label):
    D = geo.D
    xi = sp.Symbol("xi", real=True)
    gc = conf(geo, om)
    wgt = sp.Rational(D - 2, 2)
    ft = sp.exp(-wgt * om) * f
    Lt = -gc.gauge_lap(ft, Acov) + xi * Rc * ft
    L = -geo.gauge_lap(f, Acov) + xi * Rg * f
    defect = (xi - xiD(D)) * (Rc - sp.exp(-2 * om) * Rg) * ft
    expr = sp.exp(sp.Rational(D + 2, 2) * om) * (Lt - sp.exp(-sp.Rational(D + 2, 2) * om) * L - defect)
    check("T6.5 %s: L~_xi(Om^{-(D-2)/2} f) = Om^{-(D+2)/2} L_xi f + (xi - xi_D)(R~ - Om^{-2} R) Om^{-(D-2)/2} f" % label,
          (zero_rational(expr) if D > 2 else zero(expr)))


conf_op_check(geo2k, om2, Psi, A2, Rg2, Rc2, "D=2")
conf_op_check(geo3k, oc3, Psi3, A3, Rg3, Rc3, "D=3 (-,+,+)")
conf_op_check(geo3r, oc3, Psi3, A3, Rg3r, Rc3r, "D=3 Riemannsch")
u4_, w4_ = rfun("u", x, y, z, w), rfun("w", x, y, z, w)
A4g = [rfun("A%d" % i, x, y, z, w) for i in range(1, 5)]
conf_op_check(geo4k, oc4, u4_ + I * w4_, A4g, Rg4, Rc4, "D=4 (-,+,+,+)")

# (d) Invarianten: Stromdichte, Fuehrung, Gesamtquantenpotential
Dsym = sp.Symbol("D", positive=True)
check("T6.6 Gewichtsbilanz der Stromdichte: D - (D-2) - 2 = 0 (sqrt|G~| R~^2 G~^{AB} = sqrt|G| R^2 G^{AB})",
      zero(Dsym - (Dsym - 2) - 2))
r3_ = rfun("r", x, y, z)
Rr3 = sp.exp(r3_)


def Qtot(geo, Rf, Rcurv, xi):
    return hbar ** 2 / 2 * (-geo.lap(Rf) / Rf + xi * Rcurv)


Q0 = Qtot(geo3k, Rr3, Rg3, xiD(3))
Q1 = Qtot(conf(geo3k, oc3), sp.exp(-sp.Rational(1, 2) * oc3) * Rr3, Rc3, xiD(3))
check("T6.7 D=3: Gesamtquantenpotential Q_xi = (hbar^2/2)(-Lap R/R + xi_D R) transformiert als Q~ = Om^{-2} Q",
      zero_rational(Q1 - sp.exp(-2 * oc3) * Q0))

# (e) Anwendung auf die Minisuperspace-Metrik M^(n) = Om^2 eta, Om^2 = e^{3 alpha}/beta
kk = sp.Symbol("k", positive=True)
for n in (1, 2, 3, 4):
    D = n + 1
    phis = list(sp.symbols("phi1:%d" % (n + 1), real=True))
    co = [al] + phis
    eta = sp.diag(-1, *([1] * n))
    gM = Geom(co, sp.exp(3 * al) / beta * eta)
    gam = sp.Rational(3, 2) * (n - 1)
    fM = sp.Function("f", real=True)(*co)
    LB = beta * sp.exp(-3 * al) * (-sp.diff(fM, al, 2) - gam * sp.diff(fM, al) + sum(sp.diff(fM, p, 2) for p in phis))
    check("T6.8 n=%d: Laplace-Beltrami von M^(n) mit gamma_n = 3(n-1)/2" % n, zero(sp.simplify(gM.lap(fM) - LB)))
    RM = sp.simplify(gM.scalar_curvature())
    check("T6.9 n=%d: Skalarkruemmung R_M = (9/4) n (n-1) beta e^{-3 alpha}" % n,
          zero(sp.simplify(RM - sp.Rational(9, 4) * n * (n - 1) * beta * sp.exp(-3 * al))))
    if D > 1:
        check("T6.10 n=%d: xi_D R_M = (gamma_n^2/4) beta e^{-3 alpha}" % n,
              zero(sp.simplify(xiD(D) * RM - gam ** 2 / 4 * beta * sp.exp(-3 * al))))
    chi = sp.Function("chi")(*co)
    PsiM = sp.exp(-gam * al / 2) * chi
    lhs = -gM.lap(PsiM) + gam ** 2 / 4 * beta * sp.exp(-3 * al) * PsiM
    rhs = beta * sp.exp(-3 * al) * sp.exp(-gam * al / 2) * (sp.diff(chi, al, 2) - sum(sp.diff(chi, p, 2) for p in phis))
    check("T6.11 n=%d: (-Lap_M + xi_D R_M)(e^{-gamma alpha/2} chi) = beta e^{-3 alpha} e^{-gamma alpha/2} (d_alpha^2 - sum d_phi^2) chi" % n,
          zero(sp.simplify(sp.expand(lhs - rhs))))
    # ebene Referenzwelle
    ks = sp.symbols("k1:%d" % (n + 1), real=True)
    om_ = sp.Symbol("omega", real=True)
    plane = sp.exp(I * (sum(ks[i] * phis[i] for i in range(n)) - om_ * al))
    k2 = sum(ki ** 2 for ki in ks)
    resLB = sp.simplify(sp.expand(-gM.lap(sp.exp(-gam * al / 2) * plane) / (beta * sp.exp(-3 * al) * sp.exp(-gam * al / 2) * plane)))
    check("T6.12 n=%d: Laplace-Beltrami-Ordnung: Dispersion omega^2 = |k|^2 - gamma_n^2/4" % n,
          zero(sp.simplify(resLB - (-om_ ** 2 + k2 - gam ** 2 / 4))))
    resC = sp.simplify(sp.expand((-gM.lap(sp.exp(-gam * al / 2) * plane) + xiD(D) * RM * sp.exp(-gam * al / 2) * plane)
                                 / (beta * sp.exp(-3 * al) * sp.exp(-gam * al / 2) * plane))) if D > 1 else None
    check("T6.13 n=%d: konforme Ordnung: Dispersion omega^2 = |k|^2" % n, zero(sp.simplify(resC - (-om_ ** 2 + k2))))

# symbolisches gamma: Aehnlichkeitstransformation des alpha-Anteils
gsym = sp.Symbol("gamma", real=True)
chi1 = sp.Function("chi")(al)
Psi1 = sp.exp(-gsym * al / 2) * chi1
check("T6.14 symbolisches gamma: -Psi'' - gamma Psi' = e^{-gamma alpha/2}(-chi'' + gamma^2 chi/4)",
      zero(sp.simplify(-sp.diff(Psi1, al, 2) - gsym * sp.diff(Psi1, al) - sp.exp(-gsym * al / 2) * (
              -sp.diff(chi1, al, 2) + gsym ** 2 / 4 * chi1))))
nsym = sp.Symbol("n", positive=True)
check("T6.15 symbolisches n: xi_{n+1} * (9/4) n (n-1) = (3(n-1)/2)^2 / 4",
      zero(sp.simplify((nsym - 1) / (4 * nsym) * sp.Rational(9, 4) * nsym * (nsym - 1) - (sp.Rational(3, 2) * (nsym - 1)) ** 2 / 4)))


# ---------------------------------------------------------------------------
print("T7  Lineare Constraints aus Killing-Feldern")
# (a) Metrik mit Killing-Feld K = d_y: Komponenten haengen nur von x ab
Ek, Fk, Gk = rfun("E", x), rfun("F", x), rfun("G", x)
geoK = Geom([x, y], [[Ek, Fk], [Fk, Gk]])
Uk = rfun("U", x)
Psik = rfun("u", x, y) + I * rfun("w", x, y)
zeroA = [sp.Integer(0), sp.Integer(0)]
comm = sp.diff(Hop(geoK, Psik, zeroA, Uk), y) - Hop(geoK, sp.diff(Psik, y), zeroA, Uk)
check("T7.1 [K, H] = 0 fuer Killing-Feld K = d_y und K-invariantes Potential (generisches Psi)", zero(sp.simplify(comm)))
# Killing-Gleichung selbst: Lie-Ableitung der Metrik
check("T7.2 Lie_K G = 0 fuer K = d_y", all(zero(sp.diff(geoK.g[a, b], y)) for a in range(2) for b in range(2)))
# (b) invarianter Zustand R(x), S(x): Quantenpotential invariant, Vertauschung mit dem Fuehrungsfeld, Shift-Term
Rk = sp.exp(rfun("r", x))
Sk = rfun("S", x)
Qk = -hbar ** 2 / 2 * geoK.lap(Rk) / Rk
check("T7.3 K.grad Q = 0 fuer K-invariante Amplitude", zero(sp.diff(Qk, y)))
Vk = geoK.up([sp.diff(Sk, x), sp.diff(Sk, y)])
Kvec = [sp.Integer(0), sp.Integer(1)]
lie = [sum(Kvec[b] * sp.diff(Vk[a], [x, y][b]) - Vk[b] * sp.diff(Kvec[a], [x, y][b]) for b in range(2)) for a in range(2)]
check("T7.4 [K, V] = 0 fuer V^A = G^{AB} d_B S mit K.S = 0", all(zero(c) for c in lie))
lam = sp.Function("lambda", real=True)(t)
Nn = sp.Function("N", positive=True)(t)
lhs = geoK.div([Rk ** 2 * (Nn * Vk[a] + lam * Kvec[a]) for a in range(2)])
rhs = Nn * geoK.div([Rk ** 2 * Vk[a] for a in range(2)])
check("T7.5 div(R^2 (N V + lambda K)) = N div(R^2 V): Shift-Term ist divergenzfrei bzgl. R^2 eps", zero(sp.simplify(lhs - rhs)))
check("T7.6 G(K, V) = K.grad S = 0: Fuehrungsfeld steht G-senkrecht auf der Eichbahn",
      zero(sp.simplify(sum(geoK.g[a, b] * Kvec[a] * Vk[b] for a in range(2) for b in range(2)))))
# (c) Impulsbilanz entlang der Bahn: d/dtau (K^A P_A) = -K.grad W - K^A d_tau A_A + K^A F_AB u^B (+ HJ-Rest)
Sg = rfun("S", x, y, tau)
Ag = [rfun("A1", x, y, tau), rfun("A2", x, y, tau)]
Wg = rfun("W", x, y, tau)
Pg = [sp.diff(Sg, [x, y][a]) - Ag[a] for a in range(2)]
ug = geoK.up(Pg)
hg = sp.diff(Sg, tau) + geoK.norm2(Pg) / 2 + Wg
pK = Pg[1]
dpK = sp.diff(pK, tau) + sum(ug[b] * sp.diff(pK, [x, y][b]) for b in range(2))
FabK = [[sp.diff(Ag[b], [x, y][a]) - sp.diff(Ag[a], [x, y][b]) for b in range(2)] for a in range(2)]
rhs = -sp.diff(Wg, y) - sp.diff(Ag[1], tau) + sum(FabK[1][b] * ug[b] for b in range(2)) + sp.diff(hg, y)
check("T7.7 Impulsbilanz d(K.P)/d tau = -K.grad W - K.d_tau A + K^A F_AB u^B (Killing-Feld d_y)", zero(sp.simplify(dpK - rhs)))
# (d) so(3) auf dem flachen R^3: Abschluss und Vertauschung mit H bei zentralem Potential
flat3 = Geom([x, y, z], sp.eye(3))
Psif = rfun("u", x, y, z) + I * rfun("w", x, y, z)
rr = x ** 2 + y ** 2 + z ** 2
Uc = sp.Function("U", real=True)(rr)
Kx = lambda f: y * sp.diff(f, z) - z * sp.diff(f, y)
Ky = lambda f: z * sp.diff(f, x) - x * sp.diff(f, z)
Kz = lambda f: x * sp.diff(f, y) - y * sp.diff(f, x)
check("T7.8 so(3): [K_x, K_y] = -K_z (Abschluss der Constraintalgebra)", zero(sp.simplify(Kx(Ky(Psif)) - Ky(Kx(Psif)) + Kz(Psif))))
zero3 = [sp.Integer(0)] * 3
check("T7.9 so(3): [K_z, H] = 0 bei zentralem Potential",
      zero(sp.simplify(Kz(Hop(flat3, Psif, zero3, Uc)) - Hop(flat3, Kz(Psif), zero3, Uc))))
# (e) Killing-Felder der Minisuperspace-Metrik M^(2): Feldraumtranslationen und -drehung; d_alpha ist homothetisch
p1, p2 = sp.symbols("phi1 phi2", real=True)
gM2 = sp.exp(3 * al) / beta * sp.diag(-1, 1, 1)
coM = [al, p1, p2]


def lie_metric(Kv, g, co):
    Dn = len(co)
    L = sp.zeros(Dn, Dn)
    for a in range(Dn):
        for b in range(Dn):
            L[a, b] = sum(Kv[c] * sp.diff(g[a, b], co[c]) + g[c, b] * sp.diff(Kv[c], co[a]) + g[a, c] * sp.diff(Kv[c], co[b])
                          for c in range(Dn))
    return L


check("T7.10 M^(2): Feldraumdrehung phi1 d_phi2 - phi2 d_phi1 ist Killing-Feld",
      lie_metric([0, -p2, p1], gM2, coM).applyfunc(sp.simplify) == sp.zeros(3, 3))
check("T7.11 M^(2): Feldtranslation d_phi1 ist Killing-Feld", lie_metric([0, 1, 0], gM2, coM) == sp.zeros(3, 3))
check("T7.12 M^(2): d_alpha ist homothetisch, Lie M = 3 M (kein Killing-Feld)",
      (lie_metric([1, 0, 0], gM2, coM) - 3 * gM2).applyfunc(sp.simplify) == sp.zeros(3, 3))


# ---------------------------------------------------------------------------
print("T9  Mehrkomponentiger Zustand (C^2-wertig, hermitesches Matrixpotential)")
c1 = rfun("u1", x, y) + I * rfun("w1", x, y)
c2 = rfun("u2", x, y) + I * rfun("w2", x, y)
Wa, Wb, Wc, Wd = rfun("a", x, y), rfun("b", x, y), rfun("c", x, y), rfun("d", x, y)
Wm2 = sp.Matrix([[Wa, Wc + I * Wd], [Wc - I * Wd, Wb]])
comp = [c1, c2]
Hcomp = [-hbar ** 2 / 2 * geo2.gauge_lap(comp[i], A2) + sum(Wm2[i, j] * comp[j] for j in range(2)) for i in range(2)]
Jv = [sum(current(geo2, comp[i], A2)[a] for i in range(2)) for a in range(2)]
rhs = -2 / hbar * imag(sum(cnj(comp[i]) * Hcomp[i] for i in range(2)))
check("T9.1 div J = -(2/hbar) Im(Psi^dagger H Psi) fuer C^2-wertiges Psi", zero(geo2.div(Jv) - rhs))


# ---------------------------------------------------------------------------
print("T10 Rueckfuehrungen")
m1, m2 = sp.symbols("m1 m2", positive=True)
part = Geom([x, y, z], sp.diag(m1, m1, m2))
fp = rfun("f", x, y, z)
check("T10.1 Teilchen: G = diag(m_k) gibt -(hbar^2/2) Lap_G = -sum hbar^2/(2 m_k) d_k^2",
      zero(-hbar ** 2 / 2 * part.lap(fp) + hbar ** 2 / (2 * m1) * (sp.diff(fp, x, 2) + sp.diff(fp, y, 2)) + hbar ** 2 / (
              2 * m2) * sp.diff(fp, z, 2)))
ph_ = sp.Symbol("phi", real=True)
gM1 = Geom([al, ph_], sp.exp(3 * al) / beta * sp.diag(-1, 1))
f1 = rfun("f", al, ph_)
check("T10.2 Minisuperspace n=1: Lap_M = beta e^{-3 alpha}(-d_alpha^2 + d_phi^2), keine ersten Ableitungen",
      zero(sp.simplify(gM1.lap(f1) - beta * sp.exp(-3 * al) * (-sp.diff(f1, al, 2) + sp.diff(f1, ph_, 2)))))
check("T10.3 Minisuperspace n=1 ist flach und D=2: xi_2 = 0 und R_M = 0",
      xiD(2) == 0 and zero(sp.simplify(gM1.scalar_curvature())))
# Fuehrung im Minisuperspace: q'^A = N M^{AB} d_B S
Sms = rfun("S", al, ph_)
vel = gM1.up([sp.diff(Sms, al), sp.diff(Sms, ph_)])
check("T10.4 Fuehrung n=1: alpha' = -beta e^{-3 alpha} S_alpha, phi' = +beta e^{-3 alpha} S_phi",
      zero(vel[0] + beta * sp.exp(-3 * al) * sp.diff(Sms, al)) and zero(vel[1] - beta * sp.exp(-3 * al) * sp.diff(Sms, ph_)))


# ---------------------------------------------------------------------------
n_pass = sum(1 for c in CHECKS if c["pass"])
result = {
    "script": "work/phase12_verallgemeinertes_system.py",
    "sympy": sp.__version__,
    "python": sys.version.split()[0],
    "checks_total": len(CHECKS),
    "checks_passed": n_pass,
    "all_pass": n_pass == len(CHECKS),
    "runtime_seconds": round(time.time() - T0, 1),
    "checks": CHECKS,
}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phase12_verallgemeinertes_system.json")
with open(out, "w", encoding="utf-8") as fh:
    json.dump(result, fh, ensure_ascii=False, indent=2)
print("\n%d/%d Pruefungen bestanden, all_pass=%s, Laufzeit %.1f s" % (n_pass, len(CHECKS), result["all_pass"], result["runtime_seconds"]))
sys.exit(0 if result["all_pass"] else 1)
