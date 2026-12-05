# -*- coding: utf-8 -*-
"""Diagnose 2: P-Gleichung Koeffizienten und Drehimpuls-Gegenprobe."""
import sympy as sp

t = sp.symbols("t", positive=True)
th = sp.symbols("theta", real=True)
P = sp.Function("P")(t, th)
nu = sp.Function("nu")(t, th)
coords = (t, th, sp.symbols("x"), sp.symbols("y"))
N = 4

g = sp.zeros(N, N)
g[0, 0] = -sp.exp(2 * nu)
g[1, 1] = sp.exp(2 * nu)
g[2, 2] = t * sp.exp(P)
g[3, 3] = t * sp.exp(-P)
ginv = g.inv()

G = [[[sp.Integer(0)] * N for _ in range(N)] for _ in range(N)]
for a in range(N):
    for b in range(N):
        for c in range(N):
            s = sp.Integer(0)
            for d in range(N):
                s += ginv[a, d] * (sp.diff(g[d, c], coords[b]) + sp.diff(g[d, b], coords[c]) - sp.diff(g[b, c], coords[d]))
            G[a][b][c] = sp.expand(s / 2)

R = sp.zeros(N, N)
for b in range(N):
    for d in range(N):
        s = sp.Integer(0)
        for c in range(N):
            s += sp.diff(G[c][d][b], coords[c]) - sp.diff(G[c][b][c], coords[d])
            for e in range(N):
                s += G[c][c][e] * G[e][d][b] - G[c][d][e] * G[e][b][c]
        R[b, d] = sp.expand(s)

eq_xx_rein = sp.expand(R[2, 2])
c_tt_rein = sp.expand(sp.diff(eq_xx_rein, sp.diff(P, t, 2)))
print("c_tt_rein =", c_tt_rein)
eq_norm_rein = sp.expand(eq_xx_rein / c_tt_rein)
print("eq_norm_rein =", eq_norm_rein)
coef_dot_rein = sp.expand(sp.diff(eq_norm_rein, sp.diff(P, t)))
coef_pp_rein = sp.expand(sp.diff(eq_norm_rein, sp.diff(P, th, 2)))
print("coef_dot_rein =", coef_dot_rein)
print("coef_pp_rein =", coef_pp_rein)
print("coef_dot - 1/t =", sp.simplify(coef_dot_rein - 1 / t))
print("coef_dot - 1/t (cancel) =", sp.cancel(coef_dot_rein - 1 / t))
print("coef_pp + 1 =", sp.simplify(coef_pp_rein + 1))
print()

print("=== Drehimpuls Gegenprobe ===")
for kval in (1, 2, 3, 4):
    xx, yy, px, py = sp.symbols(f"x{ kval} y{kval} px{kval} py{kval}", real=True)
    q_expr = xx * sp.cos(kval * th) + yy * sp.sin(kval * th)
    p_expr = px * sp.cos(kval * th) + py * sp.sin(kval * th)
    lhs = sp.integrate(p_expr * sp.diff(q_expr, th), (th, 0, 2 * sp.pi))
    rhs = sp.pi * kval * (px * yy - py * xx)
    print(f"k={kval}: lhs-rhs =", sp.simplify(lhs - rhs), "| lhs+rhs =", sp.simplify(lhs + rhs))
