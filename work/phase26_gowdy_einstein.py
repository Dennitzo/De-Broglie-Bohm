# -*- coding: utf-8 -*-
"""Phase 26: polarisiertes Gowdy-T^3-Modell mit masselosem Skalarfeld aus den Einstein-Gleichungen.

Metrik g = e^{2 nu}(-dt^2 + dtheta^2) + R (e^P dx^2 + e^{-P} dy^2), Flaechenzeit R = t,
minimal gekoppeltes Skalarfeld Phi(t, theta), kappa = 8 pi G.
Ricci-Tensor, Einstein-Tensor und Energie-Impuls-Tensor werden aus der Metrik berechnet.
"""
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase26_gowdy_einstein")
t, th, x, y = sp.symbols("t theta x y", real=True)
kap = sp.symbols("kappa", positive=True)
co = [t, th, x, y]


def christoffel(g):
    gi = g.inv()
    n = g.shape[0]
    return [[[sp.simplify(sum(gi[a, d] * (sp.diff(g[d, b], co[c]) + sp.diff(g[d, c], co[b])
                                         - sp.diff(g[b, c], co[d])) for d in range(n)) / 2)
              for c in range(n)] for b in range(n)] for a in range(n)]


def ricci(g):
    n = g.shape[0]
    Gm = christoffel(g)
    def comp(b, c):
        r = 0
        for a in range(n):
            r += sp.diff(Gm[a][b][c], co[a]) - sp.diff(Gm[a][b][a], co[c])
            for d in range(n):
                r += Gm[a][a][d] * Gm[d][b][c] - Gm[a][c][d] * Gm[d][b][a]
        return sp.simplify(r)
    return sp.Matrix(n, n, lambda b, c: comp(b, c))


# ---------------------------------------------------------------- Metrik (eine Definition)
nu = sp.Function("nu")(t, th)
P = sp.Function("P")(t, th)
Phi = sp.Function("Phi")(t, th)
V = sp.Function("V")


def metrik(R):
    return sp.diag(-sp.exp(2 * nu), sp.exp(2 * nu), R * sp.exp(P), R * sp.exp(-P))


def tmunu(g, potential):
    gi = g.inv()
    d = [sp.diff(Phi, c) for c in co]
    kin = sum(gi[a, b] * d[a] * d[b] for a in range(4) for b in range(4))
    return sp.Matrix(4, 4, lambda a, b: d[a] * d[b] - g[a, b] * (kin / 2 + potential))


g = metrik(t)
gi = g.inv()
Ric = ricci(g)
Rs = sp.simplify(sum(gi[a, b] * Ric[a, b] for a in range(4) for b in range(4)))
Gt = sp.simplify(Ric - g * Rs / 2)
E = sp.simplify(Gt - kap * tmunu(g, 0))          # V = 0

Pt, Pth, Ft, Fth = sp.diff(P, t), sp.diff(P, th), sp.diff(Phi, t), sp.diff(Phi, th)
nu_t_formel = -1 / (4 * t) + t / 4 * (Pt**2 + Pth**2) + kap * t / 2 * (Ft**2 + Fth**2)
nu_th_formel = t / 2 * Pt * Pth + kap * t * Ft * Fth
welle = lambda f: sp.diff(f, t, 2) + sp.diff(f, t) / t - sp.diff(f, th, 2)

# ---------------------------------------------------------------- B1 Feldgleichungen
pr.check("B1.1", "E_{t theta} = 0 ist genau nu_theta = (t/2) P_t P_theta + kappa t Phi_t Phi_theta",
         is_zero(E[0, 1] - (sp.diff(nu, th) - nu_th_formel) / t), E[0, 1])
pr.mutation("B1.1m", "Faktor t/4 statt t/2 vor P_t P_theta",
            is_zero(E[0, 1] - (sp.diff(nu, th) - (t / 4 * Pt * Pth + kap * t * Ft * Fth)) / t))
pr.check("B1.2", "E_tt = 0 ist genau nu_t = -1/(4t) + (t/4)(P_t^2+P_th^2) + (kappa t/2)(Phi_t^2+Phi_th^2)",
         is_zero(E[0, 0] - (sp.diff(nu, t) - nu_t_formel) / t), E[0, 0])
pr.mutation("B1.2m", "ohne den Term -1/(4t)",
            is_zero(E[0, 0] - (sp.diff(nu, t) - (nu_t_formel + 1 / (4 * t))) / t))
pr.check("B1.3", "E_thth = E_tt (konforme Eichung, Spur der (t,theta)-Gleichungen)",
         is_zero(E[1, 1] - E[0, 0]))
diff_xy = sp.simplify(E[2, 2] * sp.exp(-P) / t - E[3, 3] * sp.exp(P) / t)
pr.check("B1.4", "E^x_x - E^y_y ist proportional zur Wellengleichung P_tt + P_t/t - P_thth",
         is_zero(diff_xy - welle(P) * sp.exp(-2 * nu)), diff_xy)
pr.mutation("B1.4m", "Wellengleichung ohne Reibungsterm P_t/t",
            is_zero(diff_xy - (sp.diff(P, t, 2) - sp.diff(P, th, 2)) * sp.exp(-2 * nu)))
sqrtg = sp.exp(2 * nu) * t
pr.check("B1.0", "det g = -e^{4 nu} t^2, also sqrt(-g) = e^{2nu} t", is_zero(g.det() + sqrtg**2))
box_phi = sp.simplify(sum(sp.diff(sqrtg * gi[a, b] * sp.diff(Phi, co[b]), co[a])
                          for a in range(4) for b in range(4)) / sqrtg)
pr.check("B1.5", "Skalarfeld: Box Phi = -e^{-2nu}(Phi_tt + Phi_t/t - Phi_thth)",
         is_zero(box_phi + sp.exp(-2 * nu) * welle(Phi)))
# zweite Ordnung fuer nu folgt aus erster Ordnung und Wellengleichungen
summe_xy = sp.simplify(E[2, 2] * sp.exp(-P) / t + E[3, 3] * sp.exp(P) / t)
ers = {sp.Derivative(nu, (t, 2)): sp.diff(nu_t_formel, t), sp.Derivative(nu, (th, 2)): sp.diff(nu_th_formel, th)}
rest = sp.simplify(summe_xy.subs(ers))
rest = rest.subs({sp.Derivative(P, (t, 2)): -sp.diff(P, t) / t + sp.diff(P, th, 2),
                  sp.Derivative(Phi, (t, 2)): -sp.diff(Phi, t) / t + sp.diff(Phi, th, 2)})
pr.check("B1.6", "E^x_x + E^y_y ist Folge der Gleichungen erster Ordnung fuer nu und der Wellengleichungen",
         is_zero(rest), rest)

# ---------------------------------------------------------------- B2 Integrabilitaet
integ = sp.simplify(sp.diff(nu_th_formel, t) - sp.diff(nu_t_formel, th))
pr.check("B2.1", "d_t nu_theta - d_theta nu_t = (P_th/2)(t P_tt + P_t - t P_thth) + kappa Phi_th (t Phi_tt + Phi_t - t Phi_thth)",
         is_zero(integ - (Pth / 2 * t * welle(P) + kap * Fth * t * welle(Phi))), integ)
pr.mutation("B2.1m", "falscher Koeffizient kappa/2 vor dem Skalarfeldanteil in nu_theta",
            is_zero(sp.diff(t / 2 * Pt * Pth + kap * t / 2 * Ft * Fth, t) - sp.diff(nu_t_formel, th)
                    - (Pth / 2 * t * welle(P) + kap * Fth * t * welle(Phi))))

# ---------------------------------------------------------------- B3 Flaechenfunktion und Potential
Rf = sp.Function("R")(t, th)
gR = metrik(Rf)
RicR = ricci(gR)
giR = gR.inv()
mix = sp.simplify(giR[2, 2] * RicR[2, 2] + giR[3, 3] * RicR[3, 3])
pr.check("B3.1", "R^x_x + R^y_y = e^{-2nu}(R_tt - R_thth)/R fuer allgemeines R(t,theta)",
         is_zero(mix - sp.exp(-2 * nu) * (sp.diff(Rf, t, 2) - sp.diff(Rf, th, 2)) / Rf), mix)
TV = tmunu(gR, V(Phi))
Tspur = sp.simplify(sum(giR[a, b] * TV[a, b] for a in range(4) for b in range(4)))
quelle = sp.simplify(giR[2, 2] * TV[2, 2] + giR[3, 3] * TV[3, 3] - Tspur)
pr.check("B3.2", "kappa(T^x_x + T^y_y - T) = 2 kappa V(Phi): R = t (harmonisch) verlangt V = 0",
         is_zero(kap * quelle - 2 * kap * V(Phi)), quelle)
pr.mutation("B3.2m", "Behauptung: Quelle verschwindet auch fuer V ungleich 0",
            is_zero(kap * quelle))
pr.check("B3.3", "R = t erfuellt R_tt - R_thth = 0", is_zero(sp.diff(t, t, 2) - sp.diff(t, th, 2)))

# ---------------------------------------------------------------- B4 Wirkung und kanonische Form
L = sp.expand(sp.simplify(sqrtg * Rs))
tot = sp.diff(2 * t * sp.diff(nu, t) - 2 * nu - sp.log(t) / 2, t) + sp.diff(-2 * t * sp.diff(nu, th), th)
pr.check("B4.1", "sqrt(-g) R = (t/2)(P_t^2 - P_th^2) + totale Ableitungen",
         is_zero(L - (t / 2 * (Pt**2 - Pth**2) + tot)), L)
q, qd, qp, pi_ = sp.symbols("q qdot qprime pi", real=True)
Lq = t / 2 * (qd**2 - qp**2)
pi_q = sp.diff(Lq, qd)
Hq = sp.simplify(pi_ * qd.subs(qd, pi_ / t) - Lq.subs(qd, pi_ / t))
pr.check("B4.2", "mit q = P/sqrt(2 kappa): L/(2 kappa) = (t/2)(qdot^2 - q'^2) und Hamiltondichte pi^2/(2t) + t q'^2/2",
         is_zero((t / 2 * (Pt**2 - Pth**2)) / (2 * kap) - Lq.subs({qd: Pt / sp.sqrt(2 * kap), qp: Pth / sp.sqrt(2 * kap)}))
         and is_zero(Hq - (pi_**2 / (2 * t) + t * qp**2 / 2)) and is_zero(pi_q - t * qd))
pr.mutation("B4.2m", "Hamiltondichte mit pi^2/2 statt pi^2/(2t)",
            is_zero(Hq - (pi_**2 / 2 + t * qp**2 / 2)))
qP = P / sp.sqrt(2 * kap)
dichte = lambda f: t / 2 * (sp.diff(f, t)**2 + sp.diff(f, th)**2)
impuls = lambda f: t * sp.diff(f, t) * sp.diff(f, th)
pr.check("B4.3", "nu_t = -1/(4t) + kappa (H_P + H_Phi), nu_theta = kappa (pi_P q_P' + pi_Phi Phi') mit pi = t qdot",
         is_zero(nu_t_formel - (-1 / (4 * t) + kap * (dichte(qP) + dichte(Phi))))
         and is_zero(nu_th_formel - kap * (impuls(qP) + impuls(Phi))))

# ---------------------------------------------------------------- B5 Moden, globale Bedingung, Killing
K = 3
xs = sp.symbols("x1:4", real=True); ys = sp.symbols("y1:4", real=True)
pxs = sp.symbols("px1:4", real=True); pys = sp.symbols("py1:4", real=True)
e_c = lambda k: sp.cos(k * th) / sp.sqrt(sp.pi)
e_s = lambda k: sp.sin(k * th) / sp.sqrt(sp.pi)
qf = sum(xs[i] * e_c(i + 1) + ys[i] * e_s(i + 1) for i in range(K))
pf = sum(pxs[i] * e_c(i + 1) + pys[i] * e_s(i + 1) for i in range(K))
glob = sp.simplify(sp.integrate(sp.expand(pf * sp.diff(qf, th)), (th, 0, 2 * sp.pi)))
erwartet = sum((i + 1) * (pxs[i] * ys[i] - pys[i] * xs[i]) for i in range(K))
pr.check("B5.1", "int p q' dtheta = sum_k k (p_{x,k} y_k - p_{y,k} x_k) (orthonormale Moden)",
         is_zero(glob - erwartet), glob)
Pk = {kk: sp.Symbol(f"P_{kk}") for kk in range(-K, K + 1)}
Qk = {kk: sp.Symbol(f"q_{kk}") for kk in range(-K, K + 1)}
alt = sp.expand(sum(kk * (Pk[kk] * Qk[-kk] + Pk[-kk] * Qk[kk]) for kk in range(-K, K + 1)))
pr.check("B5.2", "die frueher gedruckte Summe sum_k k(P_k q_{-k} + P_{-k} q_k) ist identisch null", alt == 0)
pr.mutation("B5.2m", "Gegenprobe: korrekte Drehimpulsform ist nicht identisch null", erwartet == 0)
period = sp.simplify(sp.integrate(sp.expand(kap * pf * sp.diff(qf, th)), (th, 0, 2 * sp.pi)) - kap * erwartet)
pr.check("B5.3", "Periodizitaet von nu: int nu_theta dtheta = kappa sum_k k L_k (je Feld)", is_zero(period))
kk_, xi = sp.symbols("k xi", real=True)
xk, yk, pxk, pyk = sp.symbols("x_k y_k p_xk p_yk", real=True)
Hk = (pxk**2 + pyk**2) / (2 * t) + t * kk_**2 * (xk**2 + yk**2) / 2
rot = {xk: xk * sp.cos(kk_ * xi) - yk * sp.sin(kk_ * xi), yk: xk * sp.sin(kk_ * xi) + yk * sp.cos(kk_ * xi),
       pxk: pxk * sp.cos(kk_ * xi) - pyk * sp.sin(kk_ * xi), pyk: pxk * sp.sin(kk_ * xi) + pyk * sp.cos(kk_ * xi)}
pr.check("B5.4", "Translation theta -> theta + xi dreht (x_k, y_k) um k xi und laesst H_k fuer jedes k invariant",
         is_zero(Hk.subs(rot, simultaneous=True) - Hk))
qtrans = (xk * sp.cos(kk_ * (th - xi)) + yk * sp.sin(kk_ * (th - xi)))
qrot = (xk * sp.cos(kk_ * xi) - yk * sp.sin(kk_ * xi)) * sp.cos(kk_ * th) + (xk * sp.sin(kk_ * xi) + yk * sp.cos(kk_ * xi)) * sp.sin(kk_ * th)
pr.check("B5.5", "die Drehung der Modenkoeffizienten ist genau die Translation q(theta - xi)",
         is_zero(sp.expand_trig(qtrans - qrot)))
pr.mutation("B5.5m", "Drehung mit Winkel xi statt k xi",
            is_zero(sp.expand_trig(qtrans.subs(kk_, 2) - ((xk * sp.cos(xi) - yk * sp.sin(xi)) * sp.cos(2 * th)
                                                       + (xk * sp.sin(xi) + yk * sp.cos(xi)) * sp.sin(2 * th)))))
Lk = xk * pyk - yk * pxk
pb = lambda F, G: sum(sp.diff(F, a) * sp.diff(G, b) - sp.diff(F, b) * sp.diff(G, a) for a, b in [(xk, pxk), (yk, pyk)])
pr.check("B5.6", "{L_k, H_k} = 0: der Drehimpuls jedes Modenpaares ist erhalten", is_zero(pb(Lk, Hk)))

# ---------------------------------------------------------------- B6 Homogener Grenzfall (Kasner)
a_, b_ = sp.symbols("a b", real=True)
Ph0, Phi0 = a_ * sp.log(t), b_ * sp.log(t)
pr.check("B6.1", "homogen: P = a ln t, Phi = b ln t loesen die Wellengleichungen",
         is_zero(welle(Ph0)) and is_zero(welle(Phi0)))
nu0 = sp.integrate(nu_t_formel.subs({P: Ph0, Phi: Phi0}).doit(), t)
pr.check("B6.2", "homogen: nu = (a^2/4 + kappa b^2/2 - 1/4) ln t, nu_theta = 0",
         is_zero(nu0 - (a_**2 / 4 + kap * b_**2 / 2 - sp.Rational(1, 4)) * sp.log(t))
         and is_zero(nu_th_formel.subs({P: Ph0, Phi: Phi0}).doit()))

nu_iso = nu0.subs({a_: 0}).subs(b_, sp.sqrt(sp.Rational(3, 2) / kap))
pr.check("B6.3", "isotrop: a = 0, kappa b^2 = 3/2 gibt e^{2nu} = t = R, also g = t(-dt^2 + dtheta^2 + dx^2 + dy^2) (FLRW, masseloses Skalarfeld)",
         is_zero(sp.exp(2 * nu_iso) - t))
pr.mutation("B6.3m", "isotrop schon fuer kappa b^2 = 1", is_zero(sp.exp(2 * nu0.subs({a_: 0}).subs(b_, sp.sqrt(1 / kap))) - t))

# ---------------------------------------------------------------- B7 Moden und Bessel (numerische Kontrolle)
import mpmath as mp
mp.mp.dps = 40
def ode_rest(f, k, tt):
    return mp.diff(f, tt, 2) + mp.diff(f, tt) / tt + k**2 * f(tt)
reste = [abs(ode_rest(lambda s: mp.besselj(0, k * s), k, tt)) for k in (1, 3) for tt in (mp.mpf("0.7"), mp.mpf(2))]
reste += [abs(ode_rest(lambda s: mp.bessely(0, k * s), k, tt)) for k in (1, 3) for tt in (mp.mpf("0.7"), mp.mpf(2))]
pr.check("B7.1", "Kontrolle (numerisch, 40 Stellen): J0(kt), Y0(kt) loesen tq'' + q' + t k^2 q = 0", max(reste) < mp.mpf(10)**-25, max(reste))
falsch = abs(mp.diff(lambda s: mp.besselj(0, s), 2, 2) + mp.diff(lambda s: mp.besselj(0, s), 2) / 2 + mp.besselj(0, 2) / 4)
pr.mutation("B7.1m", "Euler-Gleichung q'' + q'/t + k^2 q/t^2 = 0 wird von J0(kt) nicht geloest", falsch < mp.mpf(10)**-25)

pr.finish()
