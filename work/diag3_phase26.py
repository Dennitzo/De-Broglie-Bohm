# -*- coding: utf-8 -*-
"""Diagnose 3: G_xx Struktur (Einstein-Tensor, reines Gowdy-Modell)."""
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

Ric = sp.expand((ginv * R).trace())
Gein = sp.simplify(R - sp.Rational(1, 2) * Ric * g)

print("G_xx (Einstein) =", sp.expand(Gein[2, 2]))
print()
eq = sp.expand(Gein[2, 2])
c_tt = sp.expand(sp.diff(eq, sp.diff(P, t, 2)))
print("Koeffizient P_ddot:", c_tt)
eq_norm = sp.expand(eq / c_tt)
print("normiert:", eq_norm)
coef_dot = sp.expand(sp.diff(eq_norm, sp.diff(P, t)))
coef_pp = sp.expand(sp.diff(eq_norm, sp.diff(P, th, 2)))
print("coef_dot:", coef_dot)
print("coef_pp:", coef_pp)
print("coef_dot - 1/t =", sp.simplify(coef_dot - 1 / t))
print("coef_pp + 1 =", sp.simplify(coef_pp + 1))
