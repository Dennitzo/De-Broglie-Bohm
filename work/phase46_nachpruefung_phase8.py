# -*- coding: utf-8 -*-
"""Phase 46: Nachpruefung von Phase 8 (Satz 9, Bilanzform des Tors, dynamische Lapse, Tore 1 und 2).

Eine Metrik:  g = e^{2 nu}(-lam^2 dt^2 + dtheta^2) + t (e^P dx^2 + e^{-P} dy^2);
die konforme Flaechenzeit ist lam = 1 (Substitution, keine zweite Definition).
Bohmsche Feldgleichung (Gowdy-Normierung):  t Phi_tt + Phi_t - t Phi_thth = -f.

N1  Satz 9 / Par. 22.14: Vorzeichen von f und D, Spurkomponente, Tensor (82) in Gowdy-Normierung,
    hinreichende Richtung in reduzierter Form (aus der Metrik, nicht aus den Bilanzformeln B1).
N2  Lapse-Metrik: nu- und lam-Gleichungen, erste Ordnung des Integrabilitaetsrests.
N3  Tor 1 numerisch entlang exakter Bohmscher Vakuumbahnen (Hankel), K = 4, 8, 16.
N4  Tor 2: Kdot(t0) = -kappa oint (Q - Qtilde) pi q' dtheta bei konstanter Anfangslapse;
    exakte Fourier-Algebra fuer zwei und drei Modenpaare, unabhaengige Quadratur, Born-Ensemble.
N5  Asymptotik der Phasenbreite b_k (Beschriftung im Journal).
Beschreibungen in ASCII (Konsolen-Encoding).
"""
from pathlib import Path
import sys

import numpy as np
import sympy as sp
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)

# =====================================================================================
# Eine Metrik-Definition
# =====================================================================================
t, th, x, y = sp.symbols("t theta x y", positive=True)
kap = sp.symbols("kappa", positive=True)
co = [t, th, x, y]
nu = sp.Function("nu")(t, th)
P = sp.Function("P")(t, th)
lam = sp.Function("lam")(t, th)
Phi = sp.Function("Phi")(t, th)
f = sp.Function("f")(t, th)
Q = sp.Function("Q")(t, th)
X = sp.Function("X")(t, th)
w = sp.Function("w")(t, th)

g_lam = sp.diag(-sp.exp(2 * nu) * lam ** 2, sp.exp(2 * nu), t * sp.exp(P), t * sp.exp(-P))


def christoffel(g):
    gi = g.inv()
    return [[[sp.simplify(sum(gi[a, d] * (sp.diff(g[d, b], co[c]) + sp.diff(g[d, c], co[b])
                                         - sp.diff(g[b, c], co[d])) for d in range(4)) / 2)
              for c in range(4)] for b in range(4)] for a in range(4)]


def ricci_einstein(g, Gm):
    gi = g.inv()

    def ric(b, c):
        r = 0
        for a in range(4):
            r += sp.diff(Gm[a][b][c], co[a]) - sp.diff(Gm[a][b][a], co[c])
            for d in range(4):
                r += Gm[a][a][d] * Gm[d][b][c] - Gm[a][c][d] * Gm[d][b][a]
        return sp.simplify(r)
    Ric = sp.Matrix(4, 4, lambda b, c: ric(b, c))
    Rs = sp.simplify(sum(gi[a, b] * Ric[a, b] for a in range(4) for b in range(4)))
    Rm = sp.simplify(gi * Ric)
    Gmix = sp.simplify(gi * (Ric - g * Rs / 2))
    return Rm, Gmix


def divergenz(Tm, Gm):
    """(nabla_mu T^mu_nu) fuer gemischte Komponenten Tm[mu, nu] = T^mu_nu."""
    out = []
    for n in range(4):
        s = 0
        for m in range(4):
            s += sp.diff(Tm[m, n], co[m])
            for a in range(4):
                s += Gm[m][m][a] * Tm[a, n] - Gm[a][m][n] * Tm[m, a]
        out.append(sp.simplify(s))
    return out


def skalar_T(g, F):
    gi = g.inv()
    dF = [sp.diff(F, c) for c in co]
    kin = sum(gi[a, b] * dF[a] * dF[b] for a in range(4) for b in range(4))
    return sp.Matrix(4, 4, lambda m, n: sum(gi[m, a] * dF[a] for a in range(4)) * dF[n]
                     - sp.Rational(1, 2) * sp.KroneckerDelta(m, n) * kin)


Gm_lam = christoffel(g_lam)
Rm_lam, G_lam = ricci_einstein(g_lam, Gm_lam)


def konform(e):
    return sp.simplify(e.subs(lam, 1).doit())


g_k = g_lam.subs(lam, 1)
Gm_k = [[[konform(Gm_lam[a][b][c]) for c in range(4)] for b in range(4)] for a in range(4)]
Rm_k = Rm_lam.applyfunc(konform)
G_k = G_lam.applyfunc(konform)
E2 = sp.exp(2 * nu)
bohm_ftt = sp.solve(sp.Eq(t * sp.diff(Phi, t, 2) + sp.diff(Phi, t) - t * sp.diff(Phi, th, 2), -f),
                    sp.diff(Phi, t, 2))[0]


def mit_bohm(e):
    return sp.simplify(e.subs(sp.Derivative(Phi, (t, 2)), bohm_ftt))


# ------------------------------------------------------------------ N1 Satz 9 / Par. 22.14
TPhi_k = skalar_T(g_k, Phi)
div_Phi = divergenz(TPhi_k, Gm_k)
f_richtig = -(t * sp.diff(Phi, t, 2) + sp.diff(Phi, t) - t * sp.diff(Phi, th, 2))
f_text = t * (sp.diff(Phi, t, 2) + sp.diff(Phi, t) / t - sp.diff(Phi, th, 2))
pr.check("N1.1", "t e^{2nu} nabla T^Phi_theta = f Phi_theta mit f = -(t Phi_tt + Phi_t - t Phi_thth) (aus der Metrik)",
         is_zero(t * E2 * div_Phi[1] - f_richtig * sp.diff(Phi, th)), sp.simplify(t * E2 * div_Phi[1]))
pr.mutation("N1.1m", "Textdefinition f = t(Phi_tt + Phi_t/t - Phi_thth) gibt NICHT f Phi_theta",
            is_zero(t * E2 * div_Phi[1] - f_text * sp.diff(Phi, th)))

spur = sp.simplify(Rm_k[2, 2] + Rm_k[3, 3])
pr.check("N1.2", "R^x_x + R^y_y = 0 in konformer Flaechenzeit, also rho = p_theta wegen R^x_x+R^y_y = -(G^t_t+G^th_th)",
         is_zero(spur) and is_zero(Rm_lam[2, 2] + Rm_lam[3, 3] + G_lam[0, 0] + G_lam[1, 1]), spur)
pr.mutation("N1.2m", "Textgleichung G^x_x + G^y_y = kappa(rho + p_theta) als Identitaet G^x_x+G^y_y = G^th_th - G^t_t",
            is_zero(G_k[2, 2] + G_k[3, 3] - (G_k[1, 1] - G_k[0, 0])))

rQ = sp.exp(-2 * nu) * Q / t
TQ82 = sp.diag(-rQ, rQ, rQ, rQ)
div_Q82 = divergenz(TQ82, Gm_k)
pr.check("N1.3", "Tensor (82) in Gowdy-Normierung rho=p_th=p_perp=e^{-2nu}Q/t: t e^{2nu} nabla T^Q_theta = Q_theta",
         is_zero(t * E2 * div_Q82[1] - sp.diff(Q, th)), sp.simplify(t * E2 * div_Q82[1]))
pr.check("N1.4", "Tensor (82): t nabla T^Q_t = -e^{-2nu}(Q_t + Q/t); gesamt mit Bohm-Gleichung e^{-2nu}(f Phi_t - Q_t - Q/t)",
         is_zero(t * div_Q82[0] + sp.exp(-2 * nu) * (sp.diff(Q, t) + Q / t))
         and is_zero(mit_bohm(t * (div_Phi[0] + div_Q82[0])) - sp.exp(-2 * nu) * (f * sp.diff(Phi, t) - sp.diff(Q, t) - Q / t)),
         sp.simplify(t * div_Q82[0]))
TQ_roh = sp.diag(-Q, Q, Q, Q)
div_roh = divergenz(TQ_roh, Gm_k)
pr.mutation("N1.3m", "Textformel t e^{2nu} nabla T^Q_theta = Q_theta + 2 nu_theta Q bei rho=p=Q (ohne Normierung)",
            is_zero(t * E2 * div_roh[1] - (sp.diff(Q, th) + 2 * sp.diff(nu, th) * Q)))

# nu-Gleichungen der konformen Flaechenzeit aus G^t_t = -kappa rho, G^t_theta = kappa m (P = 0)
rho_Phi = -TPhi_k[0, 0]
m_Phi = TPhi_k[0, 1]
nut_s, nuth_s = sp.symbols("nut nuth")
loes_k = sp.solve([sp.Eq(G_k[0, 0].subs(P, 0).doit().subs({sp.Derivative(nu, t): nut_s, sp.Derivative(nu, th): nuth_s}),
                         -kap * (rho_Phi + rQ)),
                   sp.Eq(G_k[0, 1].subs(P, 0).doit().subs({sp.Derivative(nu, t): nut_s, sp.Derivative(nu, th): nuth_s}),
                         kap * m_Phi)], [nut_s, nuth_s], dict=True)[0]
nut_k = sp.simplify(loes_k[nut_s])
nuth_k = sp.simplify(loes_k[nuth_s])
D_k = mit_bohm(sp.diff(nuth_k, t) - sp.diff(nut_k, th))
pr.check("N1.5", "Vorzeichen des Tors: D = d_t nu_theta - d_theta nu_t = -kappa (f Phi_theta + Q_theta) = -kappa t e^{2nu} nabla T_theta",
         is_zero(D_k + kap * (f * sp.diff(Phi, th) + sp.diff(Q, th)))
         and is_zero(D_k + kap * mit_bohm(t * E2 * (div_Phi[1] + div_Q82[1]))), D_k)
pr.mutation("N1.5m", "Textvorzeichen D = +kappa (f Phi_theta + Q_theta)",
            is_zero(D_k - kap * (f * sp.diff(Phi, th) + sp.diff(Q, th))))

# hinreichende Richtung in reduzierter Form: nur E^theta_theta = w uebrig
Ew = sp.diag(0, w, 0, 0)
div_w = divergenz(Ew, Gm_k)
pr.check("N1.6", "Rest E^th_th = w: nabla E_t = -nu_t w, nabla E_theta = w_theta + nu_theta w (also nu_t w = 0)",
         is_zero(div_w[0] + sp.diff(nu, t) * w) and is_zero(div_w[1] - sp.diff(w, th) - sp.diff(nu, th) * w),
         div_w[:2])

# ------------------------------------------------------------------ N2 Lapse-Metrik
TPhi_l = skalar_T(g_lam, Phi)
rho_l = -TPhi_l[0, 0]
m_l = TPhi_l[0, 1]
pr.check("N2.1", "R^x_x + R^y_y = -e^{-2nu} lam_t/(t lam^3) (Lapse-Metrik)",
         is_zero(Rm_lam[2, 2] + Rm_lam[3, 3] + sp.exp(-2 * nu) * sp.diff(lam, t) / (t * lam ** 3)))
rho_s, m_s = sp.symbols("rho_s m_s")
sub_nu = {sp.Derivative(nu, t): nut_s, sp.Derivative(nu, th): nuth_s}
loes_l = sp.solve([sp.Eq(G_lam[0, 0].subs(sub_nu), -kap * rho_s), sp.Eq(G_lam[0, 1].subs(sub_nu), kap * m_s)],
                  [nut_s, nuth_s], dict=True)[0]
nut_B3 = -1 / (4 * t) + t / 4 * (sp.diff(P, t) ** 2 + lam ** 2 * sp.diff(P, th) ** 2) + kap * t * lam ** 2 * E2 * rho_s
nuth_B3 = -sp.diff(lam, th) / lam + t / 2 * sp.diff(P, t) * sp.diff(P, th) - kap * t * lam ** 2 * E2 * m_s
pr.check("N2.2", "nu-Gleichungen der Lapse-Metrik aus G^t_t = -kappa rho, G^t_theta = kappa m (Befund B3)",
         is_zero(loes_l[nut_s] - nut_B3) and is_zero(loes_l[nuth_s] - nuth_B3))

# erste Ordnung: lam = 1 + kappa ell, P = 0, e^{2nu} t rho_Q = Q, X = e^{2nu} t p_theta^Q, m_Q = 0
ell = sp.Function("ell")(t, th)
nut_1 = nut_B3.subs(rho_s, rho_l + sp.exp(-2 * nu) * Q / t).subs(P, 0).doit()
nuth_1 = nuth_B3.subs(m_s, m_l).subs(P, 0).doit()
Dl = (sp.diff(nuth_1, t) - sp.diff(nut_1, th)).subs(lam, 1 + kap * ell).doit()
D1 = sp.simplify(sp.diff(Dl, kap).subs(kap, 0))
lam_gl = -kap * E2 * t * lam ** 3 * (sp.exp(-2 * nu) * (Q - X) / t)      # lam_t aus R^x_x+R^y_y = kappa(rho - p_theta)
ell_t = sp.simplify(sp.diff(lam_gl.subs(lam, 1 + kap * ell), kap).subs(kap, 0))
D1_ohne = mit_bohm(D1.subs(sp.Derivative(ell, t, th), 0))
D1_mit = mit_bohm(D1.subs(sp.Derivative(ell, t, th), sp.diff(ell_t, th)))
pr.check("N2.3", "erste Ordnung: D_lam = kappa(-ell_tth + d_t(pi Phi') - d_th(H + Q)) = -kappa(f Phi_theta + X_theta) mit ell_t = -(Q - X)",
         is_zero(ell_t + (Q - X)) and is_zero(D1_mit + f * sp.diff(Phi, th) + sp.diff(X, th)), D1_mit)
pr.check("N2.4", "ohne Lapse-Antwort (ell_t = 0) bleibt der Defekt -(f Phi_theta + Q_theta) des konformen Falls",
         is_zero(D1_ohne + f * sp.diff(Phi, th) + sp.diff(Q, th)), D1_ohne)
pr.mutation("N2.3m", "lokale Wahl X = Q wuerde den Rest erster Ordnung aufheben",
            is_zero(D1_mit.subs(X, Q).doit()))

# =====================================================================================
# Bohmsches Hankel-Vakuum (eine Definition fuer N3 und N4)
# =====================================================================================


def moden(kmax, tt, hb):
    """rho_k, rho_k', rho_k'', a_k, b_k fuer w_k = H_0^(1)(k t), k = 1..kmax."""
    ks = np.arange(1, kmax + 1, dtype=float)
    z = ks * tt
    wv = hankel1(0, z)
    wd = -ks * hankel1(1, z)
    wdd = -wd / tt - ks ** 2 * wv
    rho = np.abs(wv)
    rhod = np.real(np.conj(wv) * wd) / rho
    rhodd = (np.abs(wd) ** 2 + np.real(np.conj(wv) * wdd)) / rho - rhod ** 2 / rho
    alpha = tt * wd / (hb * wv)
    return ks, rho, rhod, rhodd, alpha.imag, -alpha.real


def felder(ks, xc, ys, n_gitter):
    thg = 2 * np.pi * np.arange(n_gitter) / n_gitter
    C = np.cos(np.outer(ks, thg)) / np.sqrt(np.pi)
    S = np.sin(np.outer(ks, thg)) / np.sqrt(np.pi)
    v = xc @ C + ys @ S
    d1 = (ks * ys) @ C - (ks * xc) @ S
    d2 = -(ks ** 2 * xc) @ C - (ks ** 2 * ys) @ S
    return v, d1, d2


def stammfunktion(s):
    n = len(s)
    sh = np.fft.fft(s)
    k = np.fft.fftfreq(n, d=1.0 / n)
    null = sh[0].real / n
    sh[0] = 0
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.real(np.fft.ifft(np.where(k != 0, sh / (1j * k), 0))), null


# ------------------------------------------------------------------ N3 Tor 1 entlang Bohmscher Bahnen
rng = np.random.default_rng(46)
hb1, t0, t1 = 1.0, 1.0, 1.7
erg_n3 = []
for K in (4, 8, 16):
    ks, r0, _, _, a0, _ = moden(K, t0, hb1)
    ks, r1, rd1, rdd1, a1, b1 = moden(K, t1, hb1)
    xc0 = rng.normal(0, np.sqrt(1 / (2 * a0)))
    ys0 = rng.normal(0, np.sqrt(1 / (2 * a0)))
    s = r1 / r0
    xc, ys = xc0 * s, ys0 * s                       # Bahn x_k(t) = x_k(t0) rho_k(t)/rho_k(t0)
    xct, yst = xc0 * rd1 / r0, ys0 * rd1 / r0
    xctt, ystt = xc0 * rdd1 / r0, ys0 * rdd1 / r0
    N = 8 * K + 8
    q, qth, qthth = felder(ks, xc, ys, N)
    qt, qtth, _ = felder(ks, xct, yst, N)
    qtt, _, _ = felder(ks, xctt, ystt, N)
    F, Fth, _ = felder(ks, a1 * xc, a1 * ys, N)
    G, _, _ = felder(ks, a1 ** 2 * xc, a1 ** 2 * ys, N)
    fq = -hb1 ** 2 / t1 * G
    Qth = -hb1 ** 2 / t1 * F * Fth
    bohm = t1 * qtt + qt - t1 * qthth + fq
    skala = np.max(np.abs(fq))
    dP_dH = (qt + t1 * qtt) * qth + t1 * qt * qtth - (t1 * qt * qtth + t1 * qth * qthth)
    Qtil_th = -fq * qth
    _, null = stammfunktion(Qtil_th)
    rest_mit = -(-(Qth - Qtil_th)) + dP_dH - Qth       # -ell_tth + (dP - dH) - Q_theta, ell_t = -(Q - Qtilde)
    rest_ohne = dP_dH - Qth
    D_form = hb1 ** 2 / t1 * (G * qth + F * Fth)      # Tor-Formel des Rueckwirkungsabschnitts (durch kappa)
    erg_n3.append((K, np.max(np.abs(bohm)) / skala, abs(null) / np.max(np.abs(Qtil_th)),
                   np.max(np.abs(rest_mit)) / np.max(np.abs(rest_ohne)),
                   np.max(np.abs(rest_ohne - D_form)) / np.max(np.abs(D_form)),
                   np.max(np.abs(rest_ohne)) / np.max(np.abs(dP_dH))))
pr.check("N3.1", "Bohmsche Vakuumbahnen erfuellen t q_tt + q_t - t q_thth = -f mit f = -(hbar^2/t) G (K=4,8,16; rel < 1e-10)",
         all(e[1] < 1e-10 for e in erg_n3), [(e[0], f"{e[1]:.1e}") for e in erg_n3])
pr.check("N3.2", "Nullmode oint f q' = 0, also Qtilde periodisch (K=4,8,16; rel < 1e-12)",
         all(e[2] < 1e-12 for e in erg_n3), [(e[0], f"{e[2]:.1e}") for e in erg_n3])
pr.check("N3.3", "mit Schliessung X = Qtilde verschwindet der Rest erster Ordnung punktweise (rel < 1e-10)",
         all(e[3] < 1e-10 for e in erg_n3), [(e[0], f"{e[3]:.1e}") for e in erg_n3])
pr.check("N3.4", "ohne Schliessung ist der Rest gleich dem Tor D/kappa = (hbar^2/t)(G q' + F F') und nicht klein",
         all(e[4] < 1e-10 and e[5] > 1e-3 for e in erg_n3), [(e[0], f"{e[4]:.1e}", f"{e[5]:.2f}") for e in erg_n3])
pr.mutation("N3.4m", "lokale Wahl X = Q liesse keinen Rest (ohne Schliessung waere alles integrabel)",
            all(e[5] < 1e-10 for e in erg_n3))

# ------------------------------------------------------------------ N4 Tor 2: exakte Fourier-Algebra


def f_mul(A, B):
    Cc = {}
    for m_, u in A.items():
        for n_, v in B.items():
            Cc[m_ + n_] = Cc.get(m_ + n_, 0) + u * v
    return Cc


def f_add(*Fs):
    Cc = {}
    for Fx in Fs:
        for n_, u in Fx.items():
            Cc[n_] = Cc.get(n_, 0) + u
    return Cc


def f_scal(c, A):
    return {n_: c * u for n_, u in A.items()}


def f_abl(A):
    return {n_: sp.I * n_ * u for n_, u in A.items() if n_ != 0}


def f_stamm(A):
    assert sp.simplify(A.get(0, 0)) == 0
    return {n_: u / (sp.I * n_) for n_, u in A.items() if n_ != 0}


def f_feld(K, ac, as_):
    Fx = {}
    for k in range(1, K + 1):
        Fx[k] = Fx.get(k, 0) + (ac[k] - sp.I * as_[k]) / (2 * sp.sqrt(sp.pi))
        Fx[-k] = Fx.get(-k, 0) + (ac[k] + sp.I * as_[k]) / (2 * sp.sqrt(sp.pi))
    return Fx


hb_s, t_s = sp.symbols("hbar t0", positive=True)


def kdot_exakt(K):
    """Kdot^(1)(t0) = -oint (Q - Qtilde) pi q' dtheta, symbolisch in Amplituden und Breiten."""
    xs = {k: sp.Symbol(f"x{k}", real=True) for k in range(1, K + 1)}
    ys_ = {k: sp.Symbol(f"y{k}", real=True) for k in range(1, K + 1)}
    as_ = {k: sp.Symbol(f"a{k}", positive=True) for k in range(1, K + 1)}
    bs = {k: sp.Symbol(f"b{k}", real=True) for k in range(1, K + 1)}
    q_ = f_feld(K, xs, ys_)
    qp_ = f_abl(q_)
    F_ = f_feld(K, {k: as_[k] * xs[k] for k in xs}, {k: as_[k] * ys_[k] for k in ys_})
    G_ = f_feld(K, {k: as_[k] ** 2 * xs[k] for k in xs}, {k: as_[k] ** 2 * ys_[k] for k in ys_})
    pi_ = f_feld(K, {k: -hb_s * bs[k] * xs[k] for k in xs}, {k: -hb_s * bs[k] * ys_[k] for k in ys_})
    Q_ = f_add({0: hb_s ** 2 / (2 * t_s) * sum(as_.values()) / sp.pi}, f_scal(-hb_s ** 2 / (2 * t_s), f_mul(F_, F_)))
    fq_ = f_scal(-hb_s ** 2 / t_s, G_)
    s_ = {n_: sp.expand(u) for n_, u in f_scal(-1, f_mul(fq_, qp_)).items()}
    Qt_ = f_stamm(s_)
    Qt_[0] = Q_[0]
    Dd = f_add(Q_, f_scal(-1, Qt_))
    integrand = f_mul(Dd, f_mul(pi_, qp_))
    return sp.expand(-2 * sp.pi * integrand.get(0, 0)), xs, ys_, as_, bs


I2, *_ = kdot_exakt(2)
pr.check("N4.1", "zwei Modenpaare: Kdot^(1)(t0) = -oint (Q - Qtilde) pi q' verschwindet identisch (exakt)", is_zero(I2), I2)
I3, xs3, ys3, as3, bs3 = kdot_exakt(3)
nur = {v: 0 for v in list(xs3.values()) + list(ys3.values()) if v not in (xs3[1], ys3[3])}
I3_spez = sp.factor(I3.subs(nur))
geschlossen = -hb_s ** 3 * xs3[1] ** 3 * ys3[3] / (8 * sp.pi * t_s) * (
    bs3[1] * (3 * as3[1] ** 2 - 2 * as3[1] * as3[3] + as3[3] ** 2) - 2 * as3[1] ** 2 * bs3[3])
pr.check("N4.2", "drei Modenpaare: nicht identisch null; fuer (x1, y3) gilt -hbar^3 x1^3 y3/(8 pi t)[b1(3a1^2-2a1a3+a3^2) - 2a1^2 b3]",
         (not is_zero(I3)) and is_zero(I3_spez - geschlossen), I3_spez)
bb = sp.Symbol("bb", positive=True)
pr.check("N4.3", "bei gleichen Phasenbreiten b1 = b3 = b ist das -hbar^3 b x1^3 y3 (a1 - a3)^2/(8 pi t): Ursache ist die k-Abhaengigkeit der Breiten",
         is_zero(geschlossen.subs({bs3[1]: bb, bs3[3]: bb}) + hb_s ** 3 * bb * xs3[1] ** 3 * ys3[3] * (as3[1] - as3[3]) ** 2 / (8 * sp.pi * t_s)))
pr.mutation("N4.3m", "Entscheidungstor 2 positiv: Kdot^(1)(t0) = 0 auch fuer drei Modenpaare", is_zero(I3))

# unabhaengige Quadratur (Gitter, nicht Fourier-Algebra) mit Hankel-Breiten bei t0 = hbar = 1
ks3, _, _, _, a_h, b_h = moden(3, 1.0, 1.0)
x1v, y3v = 0.7, -0.4
N = 64
xc = np.array([x1v, 0.0, 0.0])
ys = np.array([0.0, 0.0, y3v])
q, qth, _ = felder(ks3, xc, ys, N)
F, Fth, _ = felder(ks3, a_h * xc, a_h * ys, N)
G, _, _ = felder(ks3, a_h ** 2 * xc, a_h ** 2 * ys, N)
pi_g, _, _ = felder(ks3, -b_h * xc, -b_h * ys, N)
Qg = 0.5 * (np.sum(a_h) / np.pi - F ** 2)
Qt_g, null = stammfunktion(G * qth)
Qt_g += np.mean(Qg) - np.mean(Qt_g)
I_quad = -(2 * np.pi / N) * np.sum((Qg - Qt_g) * pi_g * qth)
I_form = float(geschlossen.subs({hb_s: 1, t_s: 1, xs3[1]: x1v, ys3[3]: y3v, as3[1]: a_h[0], as3[3]: a_h[2],
                                 bs3[1]: b_h[0], bs3[3]: b_h[2]}))
pr.check("N4.4", "Gitterquadratur mit Hankel-Breiten (t0 = hbar = 1) bestaetigt die geschlossene Form und ist ungleich null",
         abs(I_quad - I_form) < 1e-10 * abs(I_form) and abs(I_form) > 1e-3, (I_quad, I_form))

# Born-Ensemble


def ensemble(K, hb, n=200, seed=7):
    rg = np.random.default_rng(seed)
    ks_, _, _, _, a_, b_ = moden(K, 1.0, hb)
    N_ = 8 * K + 8
    werte, null_max = [], 0.0
    for _ in range(n):
        z1 = rg.normal(size=K)
        z2 = rg.normal(size=K)
        xc_ = z1 * np.sqrt(1 / (2 * a_))
        ys_ = z2 * np.sqrt(1 / (2 * a_))
        q_, qth_, _ = felder(ks_, xc_, ys_, N_)
        F_, _, _ = felder(ks_, a_ * xc_, a_ * ys_, N_)
        G_, _, _ = felder(ks_, a_ ** 2 * xc_, a_ ** 2 * ys_, N_)
        pi_, _, _ = felder(ks_, -hb * b_ * xc_, -hb * b_ * ys_, N_)
        Q_ = hb ** 2 / 2 * (np.sum(a_) / np.pi - F_ ** 2)
        Qt_, nl = stammfunktion(hb ** 2 * G_ * qth_)
        null_max = max(null_max, abs(nl) / np.max(np.abs(G_ * qth_)))
        Qt_ += np.mean(Q_) - np.mean(Qt_)
        werte.append(-(2 * np.pi / N_) * np.sum((Q_ - Qt_) * pi_ * qth_))
    return np.sqrt(np.mean(np.square(werte))), null_max


rms = {K: ensemble(K, 1.0)[0] for K in (2, 4, 8, 16, 32)}
pr.check("N4.5", "Born-Ensemble (200 Konfigurationen, t0 = hbar = 1): rms Kdot^(1) ist 0 fuer K = 2 und waechst fuer K = 4, 8, 16, 32",
         rms[2] < 1e-12 and rms[4] > 1e-2 and rms[8] > rms[4] and rms[16] > rms[8] and rms[32] > rms[16],
         {K: f"{v:.4g}" for K, v in rms.items()})
r_half = ensemble(8, 0.5)[0] / ensemble(8, 1.0)[0]
pr.check("N4.6", "Skalierung: rms Kdot^(1) proportional hbar^2 (Verhaeltnis 1/4 bei halbem hbar)",
         abs(r_half - 0.25) < 1e-9, r_half)

# Kraftterm bei nichtkonstanter Lapse: oint ell f q' verschwindet NICHT
ks4, _, _, _, a4, b4 = moden(4, 1.0, 1.0)
rg = np.random.default_rng(3)
xc = rg.normal(size=4) * np.sqrt(1 / (2 * a4))
ys = rg.normal(size=4) * np.sqrt(1 / (2 * a4))
N = 40
q, qth, _ = felder(ks4, xc, ys, N)
F, _, _ = felder(ks4, a4 * xc, a4 * ys, N)
G, _, _ = felder(ks4, a4 ** 2 * xc, a4 ** 2 * ys, N)
Qg = 0.5 * (np.sum(a4) / np.pi - F ** 2)
Qt_g, _ = stammfunktion(G * qth)
ell_g = -(Qg - Qt_g)                               # ell(t0 + dt) ~ ell_t dt
kraft_konst = (2 * np.pi / N) * np.sum(-G * qth)
kraft_ell = (2 * np.pi / N) * np.sum(ell_g * (-G) * qth)
pr.check("N4.7", "oint f q' = 0, aber oint ell f q' != 0 fuer ell ~ -(Q - Qtilde): der Kraftterm verschwindet nur bei konstanter Lapse",
         abs(kraft_konst) < 1e-12 * np.max(np.abs(G * qth)) and abs(kraft_ell) > 1e-3, (kraft_konst, kraft_ell))
pr.mutation("N4.7m", "Text: oint lam F q' verschwindet translationsinvariant auch fuer lam = 1 + kappa ell(theta)",
            abs(kraft_ell) < 1e-10)

# Einzeit-Vergleich: lam = 1, oint nu_theta = kappa oint pi q' = 0 im Bohmschen Vakuum
ks16, r0, rd0, _, a16, b16 = moden(16, 1.0, 1.0)
rg = np.random.default_rng(11)
xc = rg.normal(size=16) * np.sqrt(1 / (2 * a16))
ys = rg.normal(size=16) * np.sqrt(1 / (2 * a16))
q, qth, _ = felder(ks16, xc, ys, 8 * 16 + 8)
pi_g, _, _ = felder(ks16, -b16 * xc, -b16 * ys, 8 * 16 + 8)
Kg = (2 * np.pi / len(q)) * np.sum(pi_g * qth)
pr.check("N4.8", "Einzeit-Fassung (lam = 1): oint pi q' = 0 im Bohmschen Vakuum (K = 16), also nu periodisch",
         abs(Kg) < 1e-12 * np.max(np.abs(pi_g * qth)), Kg)

# ------------------------------------------------------------------ N5 Phasenbreite
ks_b, _, _, _, a_b, b_b = moden(200, 2.0, 0.5)
pr.check("N5.1", "Phasenbreite: 2 hbar b_k -> 1 fuer k t -> oo (hbar = 1/2, t = 2), also b_k -> 1/(2 hbar)",
         abs(2 * 0.5 * b_b[-1] - 1) < 1e-4, 2 * 0.5 * b_b[-1])
pr.mutation("N5.1m", "Journal-Beschriftung b_k -> hbar/(2t)", abs(b_b[-1] - 0.5 / (2 * 2.0)) < 1e-2)

pr.finish()
