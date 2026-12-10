# -*- coding: utf-8 -*-
"""Phase 29: Satz 8 als Integrabilitaet der Mehrzeitenfuehrung.

W_x(q,p) = (1/2) G_x^{AB}(q) p_A p_B + U_x(q), Graph L: p = dS, HJ-Identitaeten W_x(q, dS) = 0.
Poisson-Klammer {F,G} = sum_A (d_{q^A}F d_{p_A}G - d_{p_A}F d_{q^A}G), Fuehrungsfelder v_x = d_p W_x |_L.
"""
import sympy as sp
import mpmath as mp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase29_satz8_integrabilitaet")
q1, q2, p1, p2 = sp.symbols("q1 q2 p1 p2", real=True)
Q = [q1, q2]; Pm = [p1, p2]
S = sp.Function("S")(q1, q2)
dS = [sp.diff(S, a) for a in Q]


def klammer(F, G, qs=Q, ps=Pm):
    return sum(sp.diff(F, a) * sp.diff(G, b) - sp.diff(F, b) * sp.diff(G, a) for a, b in zip(qs, ps))


def constraint(Gm):
    """W = (1/2) p G p + U mit U aus der HJ-Identitaet U = -(1/2) dS G dS (eine Definition)."""
    pv = sp.Matrix(Pm); dv = sp.Matrix(dS)
    return (pv.T * Gm * pv)[0] / 2 - (dv.T * Gm * dv)[0] / 2


def fuehrung(Gm):
    return list(Gm * sp.Matrix(dS))


def kommutator(vx, vy):
    return [sum(vx[b] * sp.diff(vy[a], Q[b]) - vy[b] * sp.diff(vx[a], Q[b]) for b in range(2)) for a in range(2)]


graph = {p1: dS[0], p2: dS[1]}
# ---------------------------------------------------------------- E1 allgemeine Identitaet, q-abhaengige Metriken
gx = [[sp.Function("gx11")(q1, q2), sp.Function("gx12")(q1, q2)], [sp.Function("gx12")(q1, q2), sp.Function("gx22")(q1, q2)]]
gy = [[sp.Function("gy11")(q1, q2), sp.Function("gy12")(q1, q2)], [sp.Function("gy12")(q1, q2), sp.Function("gy22")(q1, q2)]]
Gx, Gy = sp.Matrix(gx), sp.Matrix(gy)
Wx, Wy = constraint(Gx), constraint(Gy)
kl = klammer(Wx, Wy)
pr.check("E1.1", "volle Klammer auf dem Graphen: {W_x, W_y}|_{p=dS} = 0 (beide HJ-Identitaeten, Symmetrie von S_AB)",
         is_zero(kl.subs(graph)))
komm = kommutator(fuehrung(Gx), fuehrung(Gy))
dp = [sp.diff(kl, pp).subs(graph) for pp in Pm]
pr.check("E1.2", "[v_x, v_y] = -d_p {W_x, W_y}|_{p=dS} fuer q-abhaengige Metriken (D = 2)",
         all(is_zero(komm[a] + dp[a]) for a in range(2)))
pr.mutation("E1.2m", "Vorzeichen +: [v_x, v_y] = +d_p{W_x,W_y}|_L", all(is_zero(komm[a] - dp[a]) for a in range(2)))
eps = sp.symbols("epsilon")
phi1, phi2 = sp.symbols("phi1 phi2", real=True)
entw = sp.diff(kl.subs({p1: dS[0] + eps * phi1, p2: dS[1] + eps * phi2}), eps).subs(eps, 0)
pr.check("E1.3", "Entwicklung p = dS + eps phi: linearer Koeffizient = -phi . [v_x, v_y] (Pinto-Neto-Santini Gl. (109))",
         is_zero(entw + phi1 * komm[0] + phi2 * komm[1]))

# ---------------------------------------------------------------- E2 klassische Klammer (fruehere Satz-8a-Formel)
Gxc = sp.diag(-1, 1); Gyc = sp.Matrix([[-1, 0], [0, sp.Symbol("lam")]])
Vx, Vy = sp.Function("Vx")(q1, q2), sp.Function("Vy")(q1, q2)
pv = sp.Matrix(Pm); dv = sp.Matrix(dS)
Cx = (pv.T * Gxc * pv)[0] / 2 + Vx; Cy = (pv.T * Gyc * pv)[0] / 2 + Vy
Qx = -(dv.T * Gxc * dv)[0] / 2 - Vx; Qy = -(dv.T * Gyc * dv)[0] / 2 - Vy
klC = klammer(Cx, Cy).subs(graph)
formel = sum(-(Gyc * dv)[a] * sp.diff(Qx, Q[a]) + (Gxc * dv)[a] * sp.diff(Qy, Q[a]) for a in range(2))
pr.check("E2.1", "fruehere Formel ist die Klammer der klassischen Constraints: {C_x, C_y}|_L = -G_y dS . dQ_x + G_x dS . dQ_y",
         is_zero(klC - formel))
pr.check("E2.2", "die quantenkorrigierte Klammer {C_x + Q_x, C_y + Q_y}|_L ist dagegen null",
         is_zero(klammer(Cx + Qx, Cy + Qy).subs(graph)))
G0 = sp.diag(-1, 1)
Ux = -(dv.T * G0 * dv)[0] / 2; Uy = -(dv.T * G0 * dv)[0] / 2
pr.check("E2.3", "gleiche Metrik und beide HJ-Identitaeten erzwingen U_x = U_y (frueheres Gegenbeispiel 1 widerspruechlich)",
         is_zero(Ux - Uy))

# ---------------------------------------------------------------- E3 Beispiel aus Befund 7
Gb = sp.Matrix([[-1, 0], [0, sp.Rational(4, 3)]])
kb = kommutator(fuehrung(sp.diag(-1, 1)), fuehrung(Gb))
S12 = sp.diff(S, q1, q2)
pr.check("E3.1", "G_x = diag(-1,1), G_y = diag(-1,4/3): [v_x, v_y] = (S_2 S_12/3, -S_1 S_12/3)",
         is_zero(kb[0] - dS[1] * S12 / 3) and is_zero(kb[1] + dS[0] * S12 / 3))
detv = sp.Matrix([fuehrung(sp.diag(-1, 1)), fuehrung(Gb)]).det()
pr.check("E3.2", "v_x, v_y sind fuer S_1 S_2 != 0 linear unabhaengig: Spann = R^2, Involutivitaet trivial, Kommutator trotzdem != 0",
         is_zero(detv + dS[0] * dS[1] / 3))

# ---------------------------------------------------------------- E4 Zweipunktmodell
G1 = sp.diag(1, 0); G2 = sp.diag(0, 1)
kz = kommutator(fuehrung(G1), fuehrung(G2))
pr.check("E4.1", "Zweipunktmodell: [v_1, v_2] = S_12 (-S_2, S_1)", is_zero(kz[0] + S12 * dS[1]) and is_zero(kz[1] - S12 * dS[0]))
s1, s2 = sp.Function("s1")(q1), sp.Function("s2")(q2)
kz_prod = [sp.simplify(e.subs(S, s1 + s2).doit()) for e in kz]
pr.check("E4.2", "Produktzustand S = s1(q1) + s2(q2): Fuehrung wegunabhaengig ([v_1, v_2] = 0)", all(is_zero(e) for e in kz_prod))
kz_ver = [sp.simplify(e.subs(S, q1 * q2).doit()) for e in kz]
pr.check("E4.3", "verschraenkte Phase S = q1 q2: [v_1, v_2] = (-q1, q2) != 0", is_zero(kz_ver[0] + q1) and is_zero(kz_ver[1] - q2))
pr.mutation("E4.3m", "Behauptung: auch die verschraenkte Phase gibt [v_1, v_2] = 0", all(is_zero(e) for e in kz_ver))

# ---------------------------------------------------------------- E5 Lapse-Reskalierung / homogener Sektor
lam = sp.Function("lam")(q1, q2)
vx5 = fuehrung(sp.diag(-1, 1)); vy5 = [lam * e for e in vx5]
k5 = kommutator(vx5, vy5)
proj = sum(vx5[b] * sp.diff(lam, Q[b]) for b in range(2))
pr.check("E5.1", "G_y = lam(q) G_x: [v_x, lam v_x] = (v_x . d lam) v_x liegt im Spann; kommutativ genau fuer v_x . d lam = 0",
         all(is_zero(k5[a] - proj * vx5[a]) for a in range(2)))

# ---------------------------------------------------------------- E6 Gowdy: Anomalie der lokalen Hamilton-Dichten
t, hb = sp.symbols("t hbar", positive=True)
th = sp.symbols("theta", real=True)
a1, a2 = sp.symbols("a1 a2", positive=True)
xv = sp.symbols("x1 y1 x2 y2", real=True); pv4 = sp.symbols("px1 py1 px2 py2", real=True)
ev = [sp.cos(th), sp.sin(th), sp.cos(2 * th), sp.sin(2 * th)]
ev = [e / sp.sqrt(sp.pi) for e in ev]
aa = [a1, a1, a2, a2]
qf = sum(v * e for v, e in zip(xv, ev)); pf = sum(p * e for p, e in zip(pv4, ev))


def W_smear(N, Qdens):
    integrand = sp.expand(N * (pf**2 / (2 * t) + t * sp.diff(qf, th)**2 / 2 + Qdens))
    return sp.integrate(integrand, (th, 0, 2 * sp.pi))


F = sum(a_ * v * e for a_, v, e in zip(aa, xv, ev))
Q_gauss = hb**2 / (2 * t) * (sum(a_ * e**2 for a_, e in zip(aa, ev)) - F**2)
klass = sp.integrate(sp.expand((sp.diff(sp.cos(th), th) - 0) * pf * sp.diff(qf, th)), (th, 0, 2 * sp.pi))
W1_ = W_smear(1, Q_gauss); Wc_ = W_smear(sp.cos(th), Q_gauss)
kl6 = sp.expand(klammer(W1_, Wc_, qs=list(xv), ps=list(pv4)))
anom = sp.expand(kl6 - klass)
W1k, Wck = W_smear(1, 0), W_smear(sp.cos(th), 0)
pr.check("E6.1", "klassisch: {H[1], H[cos]} = int (N M' - N' M) pi q' (Schliessung mit dem Impulsgenerator)",
         is_zero(sp.expand(klammer(W1k, Wck, qs=list(xv), ps=list(pv4))) - klass))
pr.check("E6.2", "Gauss-Quantenpotential: Anomalie {W[1], W[cos]} - klassischer Anteil ist linear in p und nicht null",
         (not is_zero(anom)) and all(is_zero(sp.diff(anom, a_, b_)) for a_ in pv4 for b_ in pv4))
lamb = sp.symbols("lambda_u", positive=True)
Q_ul = lamb * qf**2
anom_ul = sp.expand(klammer(W_smear(1, Q_ul), W_smear(sp.cos(th), Q_ul), qs=list(xv), ps=list(pv4)) - klass)
pr.check("E6.3", "ultralokale Dichte Q = lam q(theta)^2: keine Anomalie", is_zero(anom_ul))
pr.mutation("E6.3m", "Behauptung: auch das Gauss-Quantenpotential ist anomaliefrei", is_zero(anom))
# Anomalievektor liegt nicht im Spann der Fuehrungs- und Shiftfelder (numerische Stichprobe auf dem Vakuumgraphen)
werte = {a1: sp.Rational(3, 2), a2: sp.Rational(5, 2), hb: 1, t: 1}
imA = {xv[0]: sp.Rational(1, 7), xv[1]: sp.Rational(1, 7), xv[2]: sp.Rational(2, 9), xv[3]: sp.Rational(2, 9)}
pgraph = {pv4[i]: -imA[xv[i]] * xv[i] for i in range(4)}
punkt = {xv[0]: sp.Rational(3, 10), xv[1]: -sp.Rational(1, 2), xv[2]: sp.Rational(1, 5), xv[3]: sp.Rational(2, 5)}
A_vec = [sp.diff(anom, p) for p in pv4]
vN = [sp.diff(W1_, p) for p in pv4]; vM = [sp.diff(Wc_, p) for p in pv4]
shift = [sp.diff(sp.integrate(sp.expand(pf * sp.diff(qf, th)), (th, 0, 2 * sp.pi)), p) for p in pv4]
Mx = sp.Matrix([[e.subs(werte).subs(pgraph).subs(punkt) for e in vec] for vec in (vN, vM, shift, A_vec)])
pr.check("E6.4", "Stichprobe auf dem Vakuumgraphen: Anomalievektor liegt nicht im Spann von v_N, v_M und Shiftfeld (Rang 4)",
         Mx.rank() == 4, Mx)

pr.finish()
