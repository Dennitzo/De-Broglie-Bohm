# -*- coding: utf-8 -*-
"""Phase 25: Reparatur der Befunde 1-10 zu den Gowdy-Abschnitten, Paragraph 22.12, 22.13 und dem Block 22.9.

Jede Gruppe rechnet die berichtigte Aussage nach und enthaelt eine Gegenprobe mit der frueheren Fassung.
"""
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase25_reparatur")
t, hb, kap = sp.symbols("t hbar kappa", positive=True)
k = sp.symbols("k", positive=True)

# ---------------------------------------------------------------- R1 Lapse der frueheren Fassung (Befund 2)
N, a, Pb, Pc = sp.symbols("N a P_b P_c", real=True)
bdot = N * kap * sp.exp(-a) * Pb / 4; cdot = N * kap * sp.exp(-a) * Pc / 4
Nloes = sp.solve(sp.Eq(bdot + cdot, 1 / t), N)
pr.check("R1.1", "fruehere Dichte: Eicherhaltung b' + c' = 1/t verlangt N = 4 e^a/(kappa t (P_b + P_c))",
         len(Nloes) == 1 and is_zero(Nloes[0] - 4 * sp.exp(a) / (kap * t * (Pb + Pc))))
pr.check("R1.2", "mit P_b + P_c = 0 ist b' + c' = 0, unvertraeglich mit 1/t", is_zero((bdot + cdot).subs(Pc, -Pb)))
pr.mutation("R1.2m", "fruehere Behauptung N = e^a/P_a erhaelt die Eichung allgemein",
            is_zero((bdot + cdot).subs(N, sp.exp(a) / sp.Symbol("P_a")) - 1 / t))

# ---------------------------------------------------------------- R2 globale Bedingung (Befund 4)
K = 2
Pk = {kk: sp.Symbol(f"P_{kk}") for kk in range(-K, K + 1)}
qk = {kk: sp.Symbol(f"q_{kk}") for kk in range(-K, K + 1)}
pr.check("R2.1", "fruehere Summe sum_k k (P_k q_-k + P_-k q_k) ist identisch null (ungerader Summand)",
         sp.expand(sum(kk * (Pk[kk] * qk[-kk] + Pk[-kk] * qk[kk]) for kk in range(-K, K + 1))) == 0)
th = sp.symbols("theta", real=True)
x1, y1, px1, py1 = sp.symbols("x1 y1 px1 py1", real=True)
qf = (x1 * sp.cos(th) + y1 * sp.sin(th)) / sp.sqrt(sp.pi); pf = (px1 * sp.cos(th) + py1 * sp.sin(th)) / sp.sqrt(sp.pi)
pr.check("R2.2", "richtige Form: int p q' = k (p_x y - p_y x) (hier k = 1)",
         is_zero(sp.integrate(sp.expand(pf * sp.diff(qf, th)), (th, 0, 2 * sp.pi)) - (px1 * y1 - py1 * x1)))
pr.mutation("R2.2m", "gerade Wahl q_-k = q_k macht die fruehere Summe ungleich null",
            sp.expand(sum(kk * (Pk[kk] * qk[-kk] + Pk[-kk] * qk[kk]) for kk in range(-K, K + 1)).subs({qk[-1]: qk[1], qk[-2]: qk[2]})) != 0)

# ---------------------------------------------------------------- R3 Gausszustand (Befund 5, 6)
x = sp.symbols("x", real=True)
A = sp.Function("A")(t); g = sp.Function("g")(t)
Psi = sp.exp(-A * x**2 / 2 + sp.I * g)
res = sp.expand(sp.simplify((sp.I * hb * sp.diff(Psi, t) - (-hb**2 / (2 * t) * sp.diff(Psi, x, 2) + t * k**2 * x**2 / 2 * Psi)) / Psi))
pr.check("R3.1", "Breite: -(i hbar/2) A' + hbar^2 A^2/(2t) - t k^2/2; Phase: gamma' = -hbar A/(2t)",
         is_zero(res.coeff(x, 2) - (-sp.I * hb / 2 * sp.diff(A, t) + hb**2 * A**2 / (2 * t) - t * k**2 / 2))
         and is_zero(res.coeff(x, 0) + hb * sp.diff(g, t) + hb**2 * A / (2 * t)))
pr.mutation("R3.1m", "fruehere Fassung ohne 1/t: hbar^2 A^2/2",
            is_zero(res.coeff(x, 2) - (-sp.I * hb / 2 * sp.diff(A, t) + hb**2 * A**2 / 2 - t * k**2 / 2)))
ImA = sp.symbols("ImA", real=True)
pr.check("R3.2", "unverschobener Gauss: Bohm-Geschwindigkeit (1/t) d_x S = -hbar Im(A) x/t ist nicht null",
         not is_zero(sp.diff(-hb * ImA * x**2 / 2, x) / t))

# ---------------------------------------------------------------- R4 Satz 8a (Befund 7)
q1, q2, p1, p2 = sp.symbols("q1 q2 p1 p2", real=True)
S = sp.Function("S")(q1, q2); dS = sp.Matrix([sp.diff(S, q1), sp.diff(S, q2)]); pv = sp.Matrix([p1, p2])
def W(Gm):
    return (pv.T * Gm * pv)[0] / 2 - (dS.T * Gm * dS)[0] / 2
def pb(F, G):
    return sum(sp.diff(F, a_) * sp.diff(G, b_) - sp.diff(F, b_) * sp.diff(G, a_) for a_, b_ in [(q1, p1), (q2, p2)])
Gx, Gy = sp.diag(-1, 1), sp.diag(-1, sp.Rational(4, 3))
pr.check("R4.1", "volle quantenkorrigierte Klammer auf dem Graphen ist null", is_zero(pb(W(Gx), W(Gy)).subs({p1: dS[0], p2: dS[1]})))
pr.mutation("R4.1m", "Klammer ausserhalb des Graphen ebenfalls null", is_zero(pb(W(Gx), W(Gy))))

# ---------------------------------------------------------------- R5 Satz 4 mit zeitabhaengiger Metrik (Befund 8)
s = sp.symbols("s", positive=True)
qs = sp.Function("q")(s)
Ginv = 1 / s
P = sp.diff(qs, s) / Ginv
Pdot = -s * k**2 * qs
lhs = sp.diff(qs, s, 2)
rhs = Ginv * Pdot + sp.diff(Ginv, s) * P
pr.check("R5.1", "q'' = G Pdot + (d_s G) P ergibt mit G = 1/t die Modengleichung q'' + q'/t + k^2 q = 0",
         is_zero((rhs - (-sp.diff(qs, s) / s - k**2 * qs))))
pr.mutation("R5.1m", "ohne den Term (d_s G) P (fruehere Fassung von 22.12)",
            is_zero(Ginv * Pdot - (-sp.diff(qs, s) / s - k**2 * qs)))

# ---------------------------------------------------------------- R6 Halbdichte (Normfrage, Befund 8)
tau = sp.symbols("tau", real=True)
y = sp.symbols("y", real=True)
gfun = sp.Function("g", positive=True)(y, tau)          # G^{yy}(y, tau)
mu = 1 / sp.sqrt(gfun)                                   # mu = sqrt(G_yy)
Uf = sp.Function("U", real=True)(y, tau)
Nl = sp.Function("N", positive=True)(tau)
Rf = sp.Function("R", positive=True)(y, tau); Sf = sp.Function("S", real=True)(y, tau)
Psi2 = Rf * sp.exp(sp.I * Sf / hb)
C_op = lambda f: -hb**2 / 2 * sp.diff(mu * gfun * sp.diff(f, y), y) / mu + Uf * f
def zeitableitung(extra):
    return (Nl * C_op(Psi2) + extra * (-sp.I * hb / 2) * sp.diff(sp.log(mu), tau) * Psi2) / (sp.I * hb)
def konj(expr):
    # alle Funktionen und Symbole sind reell; komplexe Konjugation = Vorzeichenwechsel von i
    return expr.subs(sp.I, -sp.I)
def kontinuitaet(extra):
    dPsi = zeitableitung(extra)
    Psib = konj(Psi2)
    rho_t = sp.diff(mu, tau) * Rf**2 + mu * (Psib * dPsi + Psi2 * konj(dPsi))
    J = hb * gfun * (Psib * sp.diff(Psi2, y) - Psi2 * sp.diff(Psib, y)) / (2 * sp.I)
    return sp.simplify(sp.expand(sp.powsimp(sp.expand(rho_t + sp.diff(mu * Nl * J, y)))))
pr.check("R6.1", "mit Zusatzglied -(i hbar/2) d_tau ln mu: d_tau(mu |Psi|^2) + d_y(mu N J) = 0 (Halbdichte, unitaer in L^2(mu))",
         is_zero(kontinuitaet(1)))
pr.mutation("R6.1m", "ohne Zusatzglied bleibt die Masskontinuitaet erhalten", is_zero(kontinuitaet(0)))

pr.finish()
