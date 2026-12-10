# -*- coding: utf-8 -*-
"""Phase 45 (Kapitel 23.5/23.6): Uhrenwahl und Nullmoden-Dirac-Sektor im Gowdy-Traeger.

Z1  Homogener Sektor aus der Einstein-Hilbert-Wirkung (Metrik e^{2nu}(-N^2 dt^2 + dtheta^2) + R(e^P dx^2 + e^{-P} dy^2)),
    Lagrangefunktion erster Ordnung, Impulse, Hamilton-Constraint mit gemischtem Term p_R p_nu.
Z2  Dirac-Quantisierung der Nullmoden-Bedingung: Eigenzustaende von p_nu ergeben exakt die Schroedinger-
    Gleichung in der Flaechenzeit R (Einzeit-Theorie als exakter Sektor); klassische Kontrolle der Deparametrisierung.
Z3  Mittlere Kruemmung der Flaechenschnitte K = e^{-nu}(nu_t + 1/t): Abweichung von CMC ist von Ordnung kappa.
"""
from pathlib import Path
import sys
import numpy as np
import sympy as sp
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)
t = sp.symbols("t", positive=True)
th, x, y = sp.symbols("theta x y", real=True)
kap = sp.symbols("kappa", positive=True)
co = [t, th, x, y]
nu, N, R, P, Phi = [sp.Function(n)(t) for n in ("nu", "N", "R", "P", "Phi")]

g = sp.diag(-sp.exp(2 * nu) * N**2, sp.exp(2 * nu), R * sp.exp(P), R * sp.exp(-P))
gi = g.inv()
Gm = [[[sp.simplify(sum(gi[a, d] * (sp.diff(g[d, b], co[c]) + sp.diff(g[d, c], co[b]) - sp.diff(g[b, c], co[d]))
                       for d in range(4)) / 2) for c in range(4)] for b in range(4)] for a in range(4)]


def ric(b, c):
    r = 0
    for a in range(4):
        r += sp.diff(Gm[a][b][c], co[a]) - sp.diff(Gm[a][b][a], co[c])
        for d in range(4):
            r += Gm[a][a][d] * Gm[d][b][c] - Gm[a][c][d] * Gm[d][b][a]
    return r


Rs = sp.simplify(sum(gi[a, a] * ric(a, a) for a in range(4)))
sqrtg = sp.exp(2 * nu) * N * R
L = sp.expand(sp.simplify(sqrtg * Rs / (2 * kap) + R * sp.diff(Phi, t)**2 / (2 * N)))
# zweite Ableitungen durch partielle Integration entfernen
d2 = {sp.Derivative(nu, (t, 2)): sp.Symbol("NUdd"), sp.Derivative(R, (t, 2)): sp.Symbol("Rdd"),
      sp.Derivative(P, (t, 2)): sp.Symbol("Pdd"), sp.Derivative(N, (t, 2)): sp.Symbol("Ndd")}
Lsym = L.xreplace(d2)
koef = {k: sp.simplify(sp.diff(Lsym, v)) for k, v in d2.items()}
L1 = L
for k, c in koef.items():
    var = k.args[0]
    L1 = L1 - c * k + 0           # c * f'' entfernen ...
    L1 = L1 - sp.diff(c, t) * sp.diff(var, t)   # ... und durch -c' f' ersetzen
L1 = sp.simplify(sp.expand(L1))
pr.check("Z1.0", "Einstein-Hilbert-Dichte ist linear in den zweiten Ableitungen (partielle Integration exakt)",
         all(is_zero(sp.diff(Lsym, v, 2)) for v in d2.values()))
nud, Rd, Pd, Phid = [sp.diff(f, t) for f in (nu, R, P, Phi)]
erwartet = (-Rd * nud / (kap * N) - Rd**2 / (4 * kap * N * R) + R * Pd**2 / (4 * kap * N)
            + R * Phid**2 / (2 * N))
pr.check("Z1.1", "L1 = -(R' nu')/(kappa N) - R'^2/(4 kappa N R) + R P'^2/(4 kappa N) + R Phi'^2/(2N) (bis auf totale Ableitung)",
         is_zero(L1 - erwartet), str(L1))
pr.mutation("Z1.1m", "Gegenprobe: Vorfaktor R P'^2/(2 kappa N)", is_zero(L1 - (erwartet + R * Pd**2 / (4 * kap * N))))

# Hamilton-Form
vR, vn, vP, vF = sp.symbols("vR vnu vP vPhi")
pR, pn, pP, pF, Ns = sp.symbols("p_R p_nu p_P p_Phi N", real=True)
Rs_, ns_, Ps_, Fs_ = sp.symbols("R_s nu_s P_s Phi_s", positive=True)
Lv = erwartet.subs({Rd: vR, nud: vn, Pd: vP, Phid: vF}).subs({R: Rs_, N: Ns})
imp = {pR: sp.diff(Lv, vR), pn: sp.diff(Lv, vn), pP: sp.diff(Lv, vP), pF: sp.diff(Lv, vF)}
sol = sp.solve([sp.Eq(k, v) for k, v in imp.items()], [vR, vn, vP, vF], dict=True)[0]
Hm = sp.simplify((pR * vR + pn * vn + pP * vP + pF * vF - Lv).subs(sol))
Cons = sp.simplify(Hm / Ns)
erwC = -kap * pR * pn + kap * pn**2 / (4 * Rs_) + kap * pP**2 / Rs_ + pF**2 / (2 * Rs_)
pr.check("Z1.2", "Hamiltonfunktion = N C mit C = -kappa p_R p_nu + kappa p_nu^2/(4R) + kappa p_P^2/R + p_Phi^2/(2R)",
         is_zero(Cons - erwC), str(Cons))

# Z2 Deparametrisierung: p_nu = eps, C = 0 nach p_R aufloesen
eps = sp.symbols("epsilon", real=True)
pR_sol = sp.solve(sp.Eq(erwC.subs(pn, eps), 0), pR)[0]
hdep = sp.simplify(-pR_sol)        # R-Zeit-Hamiltonfunktion: dP/dR = dh/dp_P
pr.check("Z2.1", "deparametrisierte Hamiltonfunktion h = -(kappa eps^2/4 + kappa p_P^2 + p_Phi^2/2)/(kappa eps R)",
         is_zero(hdep + (kap * eps**2 / 4 + kap * pP**2 + pF**2 / 2) / (kap * eps * Rs_)), str(hdep))
# klassische Kontrolle: Flaechenzeit-Loesung P = pP0 ln R aus Lagrange-Gleichung, Vergleich mit h
Rg = sp.symbols("Rg", positive=True)
dP_dR = sp.diff(hdep, pP)
# aus L1 in Flaechenzeit (R = t, N beliebig): p_P = R P'/(2 kappa N), Rdot = -kappa N p_nu = 1  =>  N = -1/(kappa eps)
N_fl = -1 / (kap * eps)
Pdot_aus_L = (2 * kap * N_fl * pP / Rs_)
pr.check("Z2.2", "klassisch: dP/dR aus h stimmt mit der Flaechenzeit-Dynamik (R = t, N = -1/(kappa eps)) ueberein",
         is_zero(dP_dR - Pdot_aus_L))

# Quantenversion: Psi = exp(i eps nu/hbar) psi(R, P, Phi), C-Operator mit p = -i hbar d
hb = sp.symbols("hbar", positive=True)
nuS, RS, PS, FS = sp.symbols("nu R P Phi", real=True)
psi = sp.Function("psi")(RS, PS, FS)
Psi = sp.exp(sp.I * eps * nuS / hb) * psi
def pop(f, v): return -sp.I * hb * sp.diff(f, v)
CPsi = (-kap * pop(pop(Psi, nuS), RS) + kap * pop(pop(Psi, nuS), nuS) / (4 * RS)
        + kap * pop(pop(Psi, PS), PS) / RS + pop(pop(Psi, FS), FS) / (2 * RS))
schr = sp.I * hb * sp.diff(psi, RS) - (-(kap * eps**2 / 4 * psi + kap * pop(pop(psi, PS), PS) + pop(pop(psi, FS), FS) / 2)
                                       / (kap * eps * RS))
pr.check("Z2.3", "Dirac-Bedingung C Psi = 0 fuer p_nu-Eigenzustaende ist exakt die Schroedinger-Gleichung in R",
         is_zero(sp.simplify(CPsi * sp.exp(-sp.I * eps * nuS / hb) - kap * eps * schr)), "")
pr.mutation("Z2.3m", "Gegenprobe: ohne den Faktor 1/(kappa eps) gilt die Gleichheit nicht",
            is_zero(sp.simplify(CPsi * sp.exp(-sp.I * eps * nuS / hb)
                                - kap * eps * (sp.I * hb * sp.diff(psi, RS) + (kap * eps**2 / 4 * psi + kap * pop(pop(psi, PS), PS)
                                                                               + pop(pop(psi, FS), FS) / 2) / RS))))

# Z2.4: konforme Flaechenzeit (N = 1, R = t) entspricht p_nu = -1/kappa; nu' = dH/dp_nu reproduziert nu0_t
Hfull = erwC
Rdot = sp.diff(Hfull, pR)          # R' = N dC/dp_R mit N = 1
nudot = sp.diff(Hfull, pn)         # nu' = N dC/dp_nu
Pdot, Fdot = sp.diff(Hfull, pP), sp.diff(Hfull, pF)
pR_auf = sp.solve(sp.Eq(Hfull.subs(pn, -1 / kap), 0), pR)[0]
nudot_s = sp.simplify(nudot.subs(pn, -1 / kap).subs(pR, pR_auf))
nu_t_gowdy = -1 / (4 * Rs_) + Rs_ / 4 * Pdot**2 + kap * Rs_ / 2 * Fdot**2
pr.check("Z2.4", "N = 1, p_nu = -1/kappa: R' = 1 und nu' = -1/(4t) + (t/4)P'^2 + (kappa t/2)Phi'^2 (homogene Gowdy-Gleichung)",
         is_zero(Rdot.subs(pn, -1 / kap) - 1) and is_zero(nudot_s - nu_t_gowdy.subs(pn, -1 / kap)), str(nudot_s))

# Z3 mittlere Kruemmung der Flaechenschnitte
tt, thh = sp.symbols("t theta", positive=True)
nuf = sp.Function("nu")(tt, thh)
Pf = sp.Function("P")(tt, thh)
g2 = sp.diag(-sp.exp(2 * nuf), sp.exp(2 * nuf), tt * sp.exp(Pf), tt * sp.exp(-Pf))
sq = sp.sqrt(-g2.det())
Kmean = sp.simplify(sp.diff(sp.simplify(sq) * sp.exp(-nuf), tt) / sp.simplify(sq))
pr.check("Z3.1", "mittlere Kruemmung der Flaechenschnitte K = nabla_mu n^mu = e^{-nu}(nu_t + 1/t)",
         is_zero(Kmean - sp.exp(-nuf) * (sp.diff(nuf, tt) + 1 / tt)), str(Kmean))


def cmc_abweichung(kn, K=12, NT=512, tt_=2.0, seed=11):
    """relative Inhomogenitaet rms(delta K)/K_mittel der Flaechenschnitte im Einzeit-Universum."""
    hbn = 1.0
    ks = np.arange(1, K + 1)
    thg = np.linspace(0, 2 * np.pi, NT, endpoint=False)
    C = np.cos(np.outer(thg, ks)) / np.sqrt(np.pi)
    S = np.sin(np.outer(thg, ks)) / np.sqrt(np.pi)
    rng = np.random.default_rng(seed)
    w = hankel1(0, ks * tt_)
    wd = -ks * hankel1(1, ks * tt_)
    A = -(1j * tt_ / hbn) * wd / w
    a, b = A.real, A.imag
    kk = np.fft.fftfreq(NT, d=1.0 / NT)
    nut = np.full(NT, -1 / (4 * tt_))
    nuth = np.zeros(NT)
    for _ in range(2):
        xs, ys = rng.normal(0, np.sqrt(1 / (2 * a))), rng.normal(0, np.sqrt(1 / (2 * a)))
        qp = (-S * ks) @ xs + (C * ks) @ ys
        pi = C @ (-hbn * b * xs) + S @ (-hbn * b * ys)
        F = C @ (a * xs) + S @ (a * ys)
        G = C @ (a**2 * xs) + S @ (a**2 * ys)
        Qd = -(hbn**2 / (2 * tt_)) * F**2
        src = (hbn**2 / tt_) * G * qp
        sh = np.fft.fft(src)
        sh[1:] /= (1j * kk[1:])
        sh[0] = 0
        Qt = np.real(np.fft.ifft(sh))
        Qt += Qd.mean() - Qt.mean()
        nut += kn * (pi**2 / (2 * tt_) + tt_ * qp**2 / 2 + Qt)
        nuth += kn * pi * qp
    sh = np.fft.fft(nuth)
    sh[1:] /= (1j * kk[1:])
    sh[0] = 0
    dnu = np.real(np.fft.ifft(sh))                # inhomogener Anteil von nu
    nu0 = -0.25 * np.log(tt_)
    Kth = np.exp(-(nu0 + dnu)) * (nut + 1 / tt_)
    return np.std(Kth) / np.mean(Kth)


abw = [cmc_abweichung(kn) for kn in (0.05, 0.1, 0.2)]
pr.check("Z3.2", "Flaechenschnitte sind fuer kappa -> 0 CMC; die relative Abweichung waechst linear in kappa",
         abs(abw[1] / abw[0] - 2) < 0.05 and abs(abw[2] / abw[1] - 2) < 0.1 and abw[0] > 0, f"{abw}")
pr.mutation("Z3.2m", "Gegenprobe: Abweichung quadratisch in kappa", abs(abw[1] / abw[0] - 4) < 0.2)

ok = pr.finish()
