# -*- coding: utf-8 -*-
"""Korrekte Hamilton-Constraint-Dichte des polarisierten Gowdy-T3-Modells aus der
Einstein-Hilbert-Wirkung + minimalem Skalarfeld, per 3+1-Zerlegung.

Metrik:
  ds^2 = -N^2 dt^2 + e^{2a} (dtheta + N^theta dt)^2 + e^{2b} dx^2 + e^{2c} dy^2
Felder a,b,c,Phi(t,theta); N, N^theta Lagrange-Multiplikatoren.

Konvention: Signatur (-+++), kappa = 8 pi G,
  S = int dt dtheta dxdy sqrt(-g) [ R/(2 kappa) - (1/2) g^{mu nu} dmu Phi dnu Phi - V ].

Ausgegeben: kanonische Impulse, Constraint-Dichte H (Koeffizient von N),
Diffeo-Dichte H_theta (Koeffizient von N^theta).
"""
import sympy as sp
import time

t0 = time.time()
t, th, xs, ys = sp.symbols("t theta x y", real=True)
N = sp.Function("N")(t, th)
Nth = sp.Function("Nth")(t, th)
a = sp.Function("a")(t, th)
b = sp.Function("b")(t, th)
c = sp.Function("c")(t, th)
Phi = sp.Function("Phi")(t, th)
kappa = sp.Symbol("kappa", positive=True)
V = sp.Symbol("V")
E = sp.exp

# ---------- 3-Metrik h = diag(e^{2a}, e^{2b}, e^{2c}) auf (theta,x,y) ----------
c3 = (th, xs, ys)
phi = [a, b, c]
n = 3
his = [E(-2*f) for f in phi]

def Gam(i, j, k):
    """Christoffel Gamma^i_{jk} fuer Diagonalmetrik h_i = e^{2 phi_i}."""
    if i == j == k:
        return sp.diff(phi[i], c3[i])
    if i != j and j == k:
        return -sp.diff(phi[j], c3[j])*E(2*(phi[j] - phi[i]))
    return sp.Integer(0)

def ricci_scal(diag_metric_log):
    """Ricci-Skalar fuer diagonale 3-Metrik; diag_metric_log = [phi0,phi1,phi2]."""
    global phi
    phi = diag_metric_log
    R = sp.Integer(0)
    for j in range(n):
        for k in range(n):
            if j != k:
                continue  # h^{jk} diagonal
            Rjk = sp.Integer(0)
            for i in range(n):
                Rjk += sp.diff(Gam(i, j, k), c3[i]) - sp.diff(Gam(i, i, k), c3[j])
                for l in range(n):
                    Rjk += Gam(i, i, l)*Gam(l, j, k) - Gam(i, j, l)*Gam(l, i, k)
            R += his[j]*sp.expand(Rjk)
    return sp.expand(sp.simplify(R))

R3 = ricci_scal(phi)
print("R3 =", R3, flush=True)
print("R3 Zeit:", round(time.time()-t0, 1), flush=True)

# ---------- Extrinsic curvature ----------
ad, bd, cd, Pd = [sp.diff(f, t) for f in (a, b, c, Phi)]
ap, bp, cp, Pp = [sp.diff(f, th) for f in (a, b, c, Phi)]
Nthp = sp.diff(Nth, th)
sqrt_h = E(a + b + c)

A = ad - Nth*ap - Nthp
B = bd - Nth*bp
C = cd - Nth*cp
hs = [E(2*f) for f in phi]
Kth = hs[0]*A/N; Kxx = hs[1]*B/N; Kyy = hs[2]*C/N
Kt = A/N; Kx = B/N; Ky = C/N
Ktr = Kt + Kx + Ky
K2 = Kth*Kt + Kxx*Kx + Kyy*Ky

# ---------- Lagrange-Dichten ----------
Lg = sqrt_h*N/(2*kappa)*(R3 + K2 - Ktr**2)
u = Pd - Nth*Pp
Lm = sqrt_h*(u**2/(2*N) - N*E(-2*a)/2*Pp**2 - N*V)
L = sp.expand(Lg + Lm)
print("L Knoten:", L.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

# ---------- Impulse ----------
Pa = sp.expand(sp.diff(L, ad))
Pb = sp.expand(sp.diff(L, bd))
Pc = sp.expand(sp.diff(L, cd))
pP = sp.expand(sp.diff(L, Pd))

# ---------- Legendre-Transformierte ----------
pa, pb, pc, pp = sp.symbols("pa pb pc pp")
sol = sp.solve([sp.Eq(Pa, pa), sp.Eq(Pb, pb), sp.Eq(Pc, pc), sp.Eq(pP, pp)],
               [ad, bd, cd, Pd], dict=True)
print("solve Zeit:", round(time.time()-t0, 1), "Loesungen:", len(sol), flush=True)
s0 = sol[0]
H = sp.expand(Pa*ad + Pb*bd + Pc*cd + pP*Pd - L).subs(s0)
H = sp.expand(H)
H_N = sp.expand(H.coeff(N, 1))
H_Nth = sp.expand(H.coeff(Nth, 1))

# Strukturierte Ausgabe: Gruppierung nach Sektoren
print("=== Constraint-Dichte H (Koeffizient von N), geordnet ===", flush=True)
# als Polynom in pa,pb,pc,pp,Pp sammeln
poly = sp.Poly(H_N, pa, pb, pc, pp, Pp)
print("Grad nach (pa,pb,pc,pp,Phip):", poly.total_degree(), flush=True)
for mono, coef in sorted(poly.terms(), key=lambda x: str(x[0])):
    cf = sp.simplify(coef)
    print(f"  {mono}: {cf}", flush=True)
print("=== Diffeo-Dichte H_theta ===", flush=True)
print(sp.expand(H_Nth), flush=True)
print("Gesamtzeit:", round(time.time()-t0, 1), flush=True)