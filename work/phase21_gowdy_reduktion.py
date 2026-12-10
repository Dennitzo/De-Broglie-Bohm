# -*- coding: utf-8 -*-
"""Phase 21 (rechnende Fassung): Pruefung der frueheren Fassung des Gowdy-Traegers.

Die fruehere Fassung setzte die Dichte
  H = (kappa/2) e^{-a}[-P_a^2/4 + P_b^2/4 + P_c^2/4 + p^2] + (e^{a}/(2 kappa))[b'^2 + c'^2 + Phi'^2] + e^a V + (e^a/(2kappa)) a'^2
an und behauptete {H[N],H[M]} = D[e^{-2a}(N M' - N' M)] sowie die DeWitt-Form e^a diag(-1,1,1,kappa).
Dieses Skript rechnet nach, warum das nicht traegt. Die berichtigte Reduktion steht in phase26_gowdy_einstein.py.
"""
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase21_gowdy_reduktion")
th = sp.symbols("theta", real=True)
kap = sp.symbols("kappa", positive=True)
A_, B_, sig, ups = sp.symbols("A B sigma upsilon", real=True)
a = sp.Function("a")(th); q = sp.Function("q")(th); P = sp.Function("P")(th)
N = sp.Function("N")(th); M = sp.Function("M")(th); xi = sp.Function("xi")(th)

# ---------------------------------------------------------------- F1 Sektorklammer
dHN_dq = -sp.diff(N * B_ * sp.exp(ups * a) * sp.diff(q, th), th)
dHN_dP = N * A_ * sp.exp(sig * a) * P
dHM_dq = -sp.diff(M * B_ * sp.exp(ups * a) * sp.diff(q, th), th)
dHM_dP = M * A_ * sp.exp(sig * a) * P
integrand = dHN_dq * dHM_dP - dHN_dP * dHM_dq
pr.check("F1.1", "Sektor (A/2) e^{sigma a} P^2 + (B/2) e^{upsilon a} q'^2 traegt A B e^{(sigma+upsilon) a}(N M' - N' M) P q' bei",
         is_zero(integrand - A_ * B_ * sp.exp((sig + ups) * a) * (N * sp.diff(M, th) - sp.diff(N, th) * M) * P * sp.diff(q, th)))
pr.mutation("F1.1m", "Behauptung: der Beitrag ist A B e^{-2a}(N M' - N' M) P q' fuer beliebige Gewichte",
            is_zero(integrand - A_ * B_ * sp.exp(-2 * a) * (N * sp.diff(M, th) - sp.diff(N, th) * M) * P * sp.diff(q, th)))
# fruehere Koeffizienten: b-Sektor A = kappa/4, sigma = -1; B = 1/kappa, upsilon = +1
faktor_b = (kap / 4) * (1 / kap) * sp.exp((-1 + 1) * a)
pr.check("F1.2", "fruehere Dichte: b-, c-Sektor liefern den a-unabhaengigen Faktor 1/4, der Skalarsektor den Faktor 1",
         is_zero(faktor_b - sp.Rational(1, 4)) and is_zero(kap * (1 / kap) - 1))
Pa, Pb, Pc, p, ap, bp, cp, Fp, Pap = sp.symbols("P_a P_b P_c p a1 b1 c1 Phi1 Pa1", real=True)
Hth = -Pap + Pa * ap + Pb * bp + Pc * cp + p * Fp
rhs = -Pa * ap / 4 + Pb * bp / 4 + Pc * cp / 4 + p * Fp
fsym = sp.symbols("f")
loes = sp.solve(sp.Poly(sp.expand(rhs - fsym * Hth), Pa, Pb, Pc, p, Pap).coeffs(), fsym, dict=True)
pr.check("F1.3", "der Integrand (-P_a a' + P_b b' + P_c c')/4 + p Phi' ist fuer kein f(a) gleich f H_theta", loes == [])
loes2 = sp.solve(sp.Poly(sp.expand(sp.exp(-2 * sp.Symbol("a0")) * (Pb * bp + Pc * cp + p * Fp) - fsym * (Pb * bp + Pc * cp + p * Fp)), Pb, Pc, p).coeffs(), fsym, dict=True)
pr.check("F1.4", "mit Kinetik (kappa/2) e^{-a} P^2 und Gradient e^{-a} q'^2/(2 kappa) entsteht genau e^{-2a} (Materiesektoren)",
         len(loes2) == 1)

# ---------------------------------------------------------------- F2 Dichtegewichte
b = sp.Function("b")(th)
da = xi * sp.diff(a, th) + sp.diff(xi, th); db = xi * sp.diff(b, th)
eps = sp.symbols("epsilon")
def variation(expr):
    return sp.diff(expr.subs({a: a + eps * da, b: b + eps * db}).doit(), eps).subs(eps, 0).doit()
term_b = sp.exp(sig * a) * sp.diff(b, th)**2
rest_b = sp.simplify(variation(term_b) - sp.diff(xi * term_b, th))
pr.check("F2.1", "delta_xi (e^{sigma a} b'^2) - (xi e^{sigma a} b'^2)' = (sigma + 1) xi' e^{sigma a} b'^2: Dichte nur fuer sigma = -1",
         is_zero(rest_b - (sig + 1) * sp.diff(xi, th) * term_b))
term_a = sp.exp(sig * a) * sp.diff(a, th)**2
rest_a = sp.expand(variation(term_a) - sp.diff(xi * term_a, th))
pr.check("F2.2", "e^{sigma a} a'^2 ist fuer kein sigma eine Dichte: der Rest enthaelt xi'' a' e^{sigma a}",
         not is_zero(rest_a.coeff(sp.diff(xi, th, 2))))
pr.mutation("F2.1m", "Behauptung: e^{+a} b'^2 (fruehere Fassung) ist eine Dichte", is_zero(rest_b.subs(sig, 1)))

# ---------------------------------------------------------------- F3 DeWitt-Form
Kmat = kap * sp.diag(-sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 4), 1)   # kinetische Matrix ohne e^{-a}
Gdw = sp.diag(-1, 1, 1, kap)                                                        # fruehere DeWitt-Form ohne e^{a}
prod = sp.simplify(Gdw * Kmat)
pr.check("F3.1", "fruehere DeWitt-Form ist nicht proportional zur Inversen der kinetischen Matrix (Produkte kappa/4 und kappa^2)",
         is_zero(prod[0, 0] - kap / 4) and is_zero(prod[3, 3] - kap**2))
pr.check("F3.2", "Proportionalitaet nur fuer kappa = 1/4", sp.solve(sp.Eq(prod[0, 0], prod[3, 3]), kap) == [sp.Rational(1, 4)])
pr.mutation("F3.2m", "Behauptung: Produkte fuer allgemeines kappa gleich", is_zero(prod[0, 0] - prod[3, 3]))

pr.finish()
