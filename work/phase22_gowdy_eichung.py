# -*- coding: utf-8 -*-
"""Phase 22 (rechnende Fassung): Flaechenzeit, Eichung und Killing-erhaltende Regularisierung im Gowdy-Traeger.

Traeger: g = e^{2nu}(-dt^2 + dtheta^2) + R(e^P dx^2 + e^{-P} dy^2), Flaechenzeit R = t, Lapse N = e^{nu}, Shift 0.
Feld q = P/sqrt(2 kappa) oder Phi mit H = int [pi^2/(2t) + t q'^2/2], orthonormale Moden.
"""
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase22_gowdy_eichung")
t = sp.symbols("t", positive=True)
th, xi = sp.symbols("theta xi", real=True)
k = sp.symbols("k", positive=True)

# ---------------------------------------------------------------- G1 Flaechenzeit und Lapse
nu = sp.Function("nu")(t, th)
g2 = sp.diag(-sp.exp(2 * nu), sp.exp(2 * nu))
pr.check("G1.1", "konforme Eichung: Lapse N = e^{nu}, Shift N^theta = 0 (g_tt = -N^2, g_t theta = 0, g_thth = e^{2nu})",
         is_zero(g2[0, 0] + sp.exp(nu)**2) and g2[0, 1] == 0)
Rf = sp.Function("R")(t, th)
pr.check("G1.2", "R = t ist harmonisch: R_tt - R_thth = 0 (Voraussetzung der Flaechenzeit, nur fuer V = 0, siehe phase26 B3)",
         is_zero((sp.diff(Rf, t, 2) - sp.diff(Rf, th, 2)).subs(Rf, t).doit()))
pr.mutation("G1.2m", "R = t^2 waere ebenfalls harmonisch", is_zero(sp.diff(t**2, t, 2) - sp.diff(t**2, th, 2)))

# ---------------------------------------------------------------- G2 Modengleichung und Besselreihe
def reihe(nenner):
    cs = [sp.Integer(1)]
    for m in range(7):
        cs.append(-k**2 * cs[-1] / nenner(m))
    return sum(cs[m] * t**(2 * m) for m in range(8))
ser = reihe(lambda m: 4 * (m + 1)**2)
rest = sp.expand(t * sp.diff(ser, t, 2) + sp.diff(ser, t) + t * k**2 * ser)
pr.check("G2.1", "Reihe c_{m+1} = -k^2 c_m/(4(m+1)^2), c_0 = 1, loest t q'' + q' + t k^2 q = 0 bis zur Ordnung t^13",
         all(is_zero(rest.coeff(t, 2 * m + 1)) for m in range(7)))
j0 = sp.series(sp.besselj(0, k * t), t, 0, 16).removeO()
pr.check("G2.2", "die Reihe ist die von J0(kt)", is_zero(sp.expand(ser - j0)))
ser_f = reihe(lambda m: 2 * (m + 1)**2)
rest_f = sp.expand(t * sp.diff(ser_f, t, 2) + sp.diff(ser_f, t) + t * k**2 * ser_f)
pr.mutation("G2.2m", "Rekursion mit Nenner 2(m+1)^2", all(is_zero(rest_f.coeff(t, 2 * m + 1)) for m in range(7)))

# ---------------------------------------------------------------- G3 Killing-Struktur der Abschneidung
xk, yk = sp.symbols("x_k y_k", real=True)
Rot = sp.Matrix([[sp.cos(k * xi), -sp.sin(k * xi)], [sp.sin(k * xi), sp.cos(k * xi)]])
Gk = t * sp.eye(2)
pr.check("G3.1", "abgeschnittene Konfigurationsmetrik G = t Id je Modenpaar: Drehung um k xi ist Isometrie fuer jedes k",
         all(is_zero(e) for e in sp.simplify(Rot.T * Gk * Rot - Gk)))
grad = t * k**2 * (xk**2 + yk**2) / 2
rv = Rot * sp.Matrix([xk, yk])
pr.check("G3.2", "Gradientenenergie t k^2 (x_k^2 + y_k^2)/2 ist drehinvariant (Killing-Feld laesst das Potential invariant)",
         is_zero(grad.subs({xk: rv[0], yk: rv[1]}, simultaneous=True) - grad))
Kmax, Kgross = 2, 3
xs = sp.symbols("x1:4", real=True); ys = sp.symbols("y1:4", real=True)
def feld(KK, xs_, ys_, arg):
    return sum(xs_[i] * sp.cos((i + 1) * arg) + ys_[i] * sp.sin((i + 1) * arg) for i in range(KK))
def projektion(f, KK):
    out = 0
    for kk in range(1, KK + 1):
        ck = sp.integrate(sp.expand(sp.expand_trig(f * sp.cos(kk * th))), (th, 0, 2 * sp.pi)) / sp.pi
        sk = sp.integrate(sp.expand(sp.expand_trig(f * sp.sin(kk * th))), (th, 0, 2 * sp.pi)) / sp.pi
        out += ck * sp.cos(kk * th) + sk * sp.sin(kk * th)
    return out
f_voll = feld(Kgross, xs, ys, th)
links = projektion(feld(Kgross, xs, ys, th - xi), Kmax)
rechts = projektion(f_voll, Kmax).subs(th, th - xi)
pr.check("G3.3", "Abschneidung |k| <= K und Translation vertauschen (K = 2 in einem Feld mit drei Moden)",
         is_zero(sp.expand(sp.expand_trig(links - rechts))))
pr.mutation("G3.3m", "Translation um xi auf Mode 2 als Drehung um xi (statt 2 xi)",
            is_zero(sp.expand_trig(sp.cos(2 * (th - xi)) - (sp.cos(xi) * sp.cos(2 * th) + sp.sin(xi) * sp.sin(2 * th)))))

# ---------------------------------------------------------------- G4 globale Bedingung
px, py = sp.symbols("px1:4", real=True), sp.symbols("py1:4", real=True)
q_ = feld(3, xs, ys, th) / sp.sqrt(sp.pi); p_ = feld(3, px, py, th) / sp.sqrt(sp.pi)
glob = sp.integrate(sp.expand(p_ * sp.diff(q_, th)), (th, 0, 2 * sp.pi))
pr.check("G4.1", "Null-Fourier-Anteil des Impulsconstraints: int p q' dtheta = sum_k k (p_{x,k} y_k - p_{y,k} x_k)",
         is_zero(glob - sum((i + 1) * (px[i] * ys[i] - py[i] * xs[i]) for i in range(3))))
pr.mutation("G4.1m", "Vorzeichen vertauscht: sum_k k (p_{y,k} x_k - p_{x,k} y_k)",
            is_zero(glob - sum((i + 1) * (py[i] * xs[i] - px[i] * ys[i]) for i in range(3))))

pr.finish()
