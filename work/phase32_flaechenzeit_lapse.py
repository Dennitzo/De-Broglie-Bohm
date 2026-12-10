# -*- coding: utf-8 -*-
"""Phase 32: Flaechenblaetterung mit dynamischem Lapse-Verhaeltnis (B3).

Metrik g = e^{2nu}(-lam^2 dt^2 + dtheta^2) + t(e^P dx^2 + e^{-P} dy^2), Flaechenzeit R = t,
dynamisches Lapse-Verhaeltnis lam(t,theta). Ricci- und Einstein-Tensor werden aus der Metrik
berechnet (eine Definition). Kern: R^x_x + R^y_y = -e^{-2nu} lam_t/(t lam^3); darueber die
Lapse-Gleichung lam_t = -kappa e^{2nu} t lam^3 (rho - p_theta). Die nu-Gleichungen folgen aus
G^t_t = -kappa rho und G^t_theta = kappa m. Gegenprobe: erzwungenes lam == 1 erzwingt V = 0.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase32_flaechenzeit_lapse")
t, th = sp.symbols("t theta", real=True)
x, y = sp.symbols("x y", real=True)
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
lam = sp.Function("lam")(t, th)
P = sp.Function("P")(t, th)
Phi = sp.Function("Phi")(t, th)


def metrik():
    return sp.diag(-sp.exp(2 * nu) * lam ** 2, sp.exp(2 * nu), t * sp.exp(P), t * sp.exp(-P))


g = metrik()
gi = g.inv()
Ric = ricci(g)
Rs = sp.simplify(sum(gi[a, b] * Ric[a, b] for a in range(4) for b in range(4)))
G = sp.simplify(Ric - g * Rs / 2)

nut, nuth, lamt, lamth = sp.diff(nu, t), sp.diff(nu, th), sp.diff(lam, t), sp.diff(lam, th)
Pt, Pth = sp.diff(P, t), sp.diff(P, th)
Rxx = sp.simplify(gi[2, 2] * Ric[2, 2] + gi[3, 3] * Ric[3, 3])

# ---------------------------------------------------------------- C1 R^x_x + R^y_y
vermutung = -sp.exp(-2 * nu) * lamt / (t * lam ** 3)
pr.check("C1.1", "R^x_x + R^y_y = -e^{-2nu} lam_t/(t lam^3) (geometrische Identität)",
         is_zero(Rxx - vermutung), sp.simplify(Rxx - vermutung))
pr.mutation("C1.1m", "falsches Vorzeichen: R^x_x + R^y_y = +e^{-2nu} lam_t/(t lam^3)",
            is_zero(Rxx - sp.exp(-2 * nu) * lamt / (t * lam ** 3)))
pr.mutation("C1.2m", "R^x_x + R^y_y haengt nicht von lam_t ab (Lapse starr)",
            is_zero(sp.diff(Rxx, lamt) == 0))

# ---------------------------------------------------------------- C2 Spur-Identität und Lapse-Gleichung
# Gemischte Einstein-Komponenten (diagonale Metrik): G^t_t = g^{tt}G_{tt}, G^theta_theta = g^{theta theta}G_{theta theta}
Gtt_mix = sp.simplify(gi[0, 0] * G[0, 0])
Gthth_mix = sp.simplify(gi[1, 1] * G[1, 1])
spurgera = sp.simplify(Gtt_mix + Gthth_mix + Rxx)
pr.check("C2.1", "G^t_t + G^theta_theta = -(R^x_x + R^y_y) (Spur-Identität)", is_zero(spurgera), spurgera)
# Lapse-Gleichung: Einsteins Gleichung (on-shell) gibt R^x_x+R^y_y = kappa(rho - p_theta); mit
# C1.1 (R^x_x+R^y_y = -e^{-2nu}lam_t/(t lam^3)) folgt lam_t = -kappa e^{2nu} t lam^3 (rho - p_theta).
# Kontrolle: Einsetzen der Lapse-Formel in -e^{-2nu}lam_t/(t lam^3) muss kappa(rho - p_theta) ergeben.
rho, ptheta = sp.symbols("rho p_theta")
lapse_form = -kap * sp.exp(2 * nu) * t * lam ** 3 * (rho - ptheta)
pr.check("C2.2", "Lapse-Gleichung lam_t = -kappa e^{2nu} t lam^3 (rho - p_theta) ist die Auflösung von R^x_x+R^y_y = kappa(rho-p_theta)",
         is_zero(sp.simplify(-sp.exp(-2 * nu) * lapse_form / (t * lam ** 3) - kap * (rho - ptheta))),
         sp.simplify(-sp.exp(-2 * nu) * lapse_form / (t * lam ** 3) - kap * (rho - ptheta)))

# ---------------------------------------------------------------- C3 rho - p_theta = 2V und Gegenprobe
# Skalarfeld Phi(t,theta) mit Potential V: T_{mu nu} = d_mu Phi d_nu Phi - g_{mu nu}(1/2 (dPhi)^2 + V)
V = sp.Function("V")(Phi)
d = [sp.diff(Phi, c) for c in co]
kin = sum(gi[a, b] * d[a] * d[b] for a in range(4) for b in range(4))
T = sp.Matrix(4, 4, lambda a, b: d[a] * d[b] - g[a, b] * (kin / 2 + V))
# diagonale Metrik: rho = -T^t_t = -g^{tt}T_{tt}, p_theta = T^theta_theta = g^{theta theta}T_{theta theta}
rho_feld = sp.simplify(-gi[0, 0] * T[0, 0])
ptheta_feld = sp.simplify(gi[1, 1] * T[1, 1])
diff_rho = sp.simplify(rho_feld - ptheta_feld - 2 * V)
pr.check("C3.1", "rho - p_theta = 2V fuer Phi(t,theta) (x,y-unabhaengiges Skalarfeld)",
         is_zero(diff_rho), diff_rho)
pr.mutation("C3.1m", "falscher Faktor: rho - p_theta = V statt 2V",
            is_zero(sp.simplify(rho_feld - ptheta_feld - V)))
# Gegenprobe: lam == 1 erzwingt lam_t = 0; Lapse-Gleichung (C2.2, kap != 0) gibt rho = p_theta;
# mit rho - p_theta = 2V (C3.1) folgt V = 0. Gelöst nach V: rho_feld - ptheta_feld = 0.
V_loesung = sp.solve(sp.Eq(rho_feld - ptheta_feld, 0), V)
pr.check("C3.2", "Gegenprobe: erzwungenes lam == 1 (lam_t = 0, also rho = p_theta) erzwingt V = 0",
         len(V_loesung) == 1 and is_zero(V_loesung[0]), V_loesung)

# ---------------------------------------------------------------- C4 nu-Gleichungen aus Einstein
# G^t_t = R^t_t - R/2, G^t_theta = R^t_theta (gemischt). Einstein: G^t_t = -kappa rho, G^t_theta = kappa m.
Gtt_mix = sp.simplify(gi[0, 0] * Ric[0, 0] - Rs / 2)
Gtth_mix = sp.simplify(gi[0, 0] * Ric[0, 1])
rho_s, m_s = sp.symbols("rho m")
loes = sp.solve([sp.Eq(Gtt_mix, -kap * rho_s), sp.Eq(Gtth_mix, kap * m_s)], [nut, nuth], dict=True)
pr.check("C4.0", "Einstein-Gleichungen nach nu_t, nu_theta gelöst", len(loes) == 1, loes)
lo = loes[0]
nu_t_B3 = -1 / (4 * t) + t / 4 * (Pt ** 2 + lam ** 2 * Pth ** 2) + kap * t * lam ** 2 * sp.exp(2 * nu) * rho_s
nu_th_B3 = -lamth / lam + t / 2 * Pt * Pth - kap * m_s * t * lam ** 2 * sp.exp(2 * nu)
pr.check("C4.1", "nu_t = -1/(4t) + (t/4)(P_t^2 + lam^2 P_theta^2) + kappa t lam^2 e^{2nu} rho (aus G^t_t = -kappa rho)",
         is_zero(sp.simplify(lo[nut] - nu_t_B3)), sp.simplify(lo[nut] - nu_t_B3))
pr.check("C4.2", "nu_theta = -lam_theta/lam + (t/2)P_tP_theta - kappa m t lam^2 e^{2nu} (aus G^t_theta = kappa m)",
         is_zero(sp.simplify(lo[nuth] - nu_th_B3)), sp.simplify(lo[nuth] - nu_th_B3))
pr.mutation("C4.2m", "falsches Vorzeichen des Lapse-Terms: nu_theta = +lam_theta/lam + (t/2)P_tP_theta - kappa m t lam^2 e^{2nu}",
            is_zero(sp.simplify(lo[nuth] - (lamth / lam + t / 2 * Pt * Pth - kap * m_s * t * lam ** 2 * sp.exp(2 * nu)))))

pr.finish()
