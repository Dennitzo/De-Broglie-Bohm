# -*- coding: utf-8 -*-
"""Diagnose: Struktur der P-Gleichung, des D'Alembert-Operators und der Drehimpulsform."""
import sympy as sp

t, th, x, y = sp.symbols("t theta x y", real=True)
P = sp.Function("P")(t, th)
Phi = sp.Function("Phi")(t, th)
nu = sp.Function("nu")(t, th)
coords = (t, th, x, y)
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

print("=== R_xx ===")
print(sp.expand(R[2, 2]))
print()
print("Koeffizienten von R_xx:")
print("  P_ddot:", sp.expand(sp.diff(R[2, 2], sp.diff(P, t, 2))))
print("  P''   :", sp.expand(sp.diff(R[2, 2], sp.diff(P, th, 2))))
print("  P_dot :", sp.expand(sp.diff(R[2, 2], sp.diff(P, t))))
print("  P'    :", sp.expand(sp.diff(R[2, 2], sp.diff(P, th))))
print()

sqrt_g = sp.expand(sp.sqrt(-sp.expand(g.det())))
print("sqrt(-g) =", sqrt_g)
dPhi = sp.Matrix([sp.diff(Phi, c) for c in coords])
boxPhi = sp.expand(
    sum(sp.diff(sqrt_g * ginv[a, b] * sp.diff(Phi, coords[b]), coords[a]) for a in range(N) for b in range(N)) / sqrt_g
)
print()
print("=== Box Phi ===")
print(sp.simplify(boxPhi))
print()
print("Koeffizienten (multipliziert mit -e^{2nu} t):")
phi_wg = sp.expand(sp.cancel(boxPhi * (-sp.exp(2 * nu) * t)))
print("  Phi_ddot:", sp.expand(sp.diff(phi_wg, sp.diff(Phi, t, 2))))
print("  Phi''   :", sp.expand(sp.diff(phi_wg, sp.diff(Phi, th, 2))))
print("  Phi_dot :", sp.expand(sp.diff(phi_wg, sp.diff(Phi, t))))
print()

print("=== Drehimpulsform (korrekt: int p q' dtheta) ===")
kk = sp.symbols("k", positive=True)
xx, yy, px, py = sp.symbols("x_k y_k p_x_k p_y_k", real=True)
q_expr = xx * sp.cos(kk * th) + yy * sp.sin(kk * th)
p_expr = px * sp.cos(kk * th) + py * sp.sin(kk * th)
lhs = sp.integrate(p_expr * sp.diff(q_expr, th), (th, 0, 2 * sp.pi))
rhs = sp.pi * kk * (px * yy - py * xx)
print("  lhs =", sp.simplify(lhs))
print("  rhs =", sp.simplify(rhs))
print("  Differenz =", sp.simplify(lhs - rhs))
