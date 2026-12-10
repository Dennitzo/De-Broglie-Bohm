# -*- coding: utf-8 -*-
"""Phase 41 (Kapitel 23.3/23.4): Einzeit-Rekonstruktion im Gowdy-Traeger ist exakt konsistent.

Metrik g = e^{2 nu}(-dt^2 + dtheta^2) + t (e^P dx^2 + e^{-P} dy^2), masseloses Skalarfeld Phi.
Bohmsche Feldgleichungen  t P_tt + P_t - t P_thth = -F_P,  t Phi_tt + Phi_t - t Phi_thth = -f_Phi.
Einzeit-Rekonstruktion:  nu_t = -1/(4t) + (t/4)(P_t^2+P_th^2) + (kappa t/2)(Phi_t^2+Phi_th^2) + Z,
                         nu_th = (t/2) P_t P_th + kappa t Phi_t Phi_th,
Bilanz-Lokalisierung     Z_th = -(F_P P_th/2 + kappa f_Phi Phi_th).
Quantenspannung: rho_Q = p_theta^Q = e^{-2nu} Z/(kappa t), m_Q = 0, p_x^Q, p_y^Q aus den
transversalen Gleichungen; geprueft wird, dass damit ALLE Einstein-Gleichungen gelten.
Teil N: ein numerisch konstruiertes Bohmsches Gowdy-Universum (Hankel-Vakuum, zwei Felder).
"""
from pathlib import Path
import sys
import numpy as np
import sympy as sp
from scipy.special import hankel1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)
t, th, x, y = sp.symbols("t theta x y", positive=True)
kap = sp.symbols("kappa", positive=True)
co = [t, th, x, y]

nu = sp.Function("nu")(t, th)
P = sp.Function("P")(t, th)
Phi = sp.Function("Phi")(t, th)
Z = sp.Function("Z")(t, th)
FP = sp.Function("F_P")(t, th)
fPhi = sp.Function("f_Phi")(t, th)


def christoffel(g):
    gi = g.inv()
    return [[[sp.simplify(sum(gi[a, d] * (sp.diff(g[d, b], co[c]) + sp.diff(g[d, c], co[b])
                                         - sp.diff(g[b, c], co[d])) for d in range(4)) / 2)
              for c in range(4)] for b in range(4)] for a in range(4)]


def einstein_gemischt(g):
    gi = g.inv()
    Gm = christoffel(g)

    def ric(b, c):
        r = 0
        for a in range(4):
            r += sp.diff(Gm[a][b][c], co[a]) - sp.diff(Gm[a][b][a], co[c])
            for d in range(4):
                r += Gm[a][a][d] * Gm[d][b][c] - Gm[a][c][d] * Gm[d][b][a]
        return sp.simplify(r)
    Ric = sp.Matrix(4, 4, lambda b, c: ric(b, c))
    Rs = sp.simplify(sum(gi[a, b] * Ric[a, b] for a in range(4) for b in range(4)))
    Gco = Ric - g * Rs / 2
    return sp.simplify(gi * Gco), sp.simplify(gi * Ric)


g = sp.diag(-sp.exp(2 * nu), sp.exp(2 * nu), t * sp.exp(P), t * sp.exp(-P))
gi = g.inv()
Gmix, Rmix = einstein_gemischt(g)

# Energie-Impuls-Tensor des Skalarfeldes (gemischt)
dPhi = [sp.diff(Phi, c) for c in co]
kin = sum(gi[a, a] * dPhi[a]**2 for a in range(4))
TPhi = sp.Matrix(4, 4, lambda a, b: sum(gi[a, c] * dPhi[c] * dPhi[b] for c in range(4))
                 - (1 if a == b else 0) * kin / 2)

# ------------------------------------------------------------------ Einzeit-Definitionen
Pt, Pth, Ft, Fth = sp.diff(P, t), sp.diff(P, th), sp.diff(Phi, t), sp.diff(Phi, th)
N1 = -1 / (4 * t) + t / 4 * (Pt**2 + Pth**2) + kap * t / 2 * (Ft**2 + Fth**2) + Z
N2 = t / 2 * Pt * Pth + kap * t * Ft * Fth
Zth_einzeit = -(FP * Pth / 2 + kap * fPhi * Fth)
bohm = {sp.Derivative(P, (t, 2)): -Pt / t + sp.diff(P, th, 2) - FP / t,
        sp.Derivative(Phi, (t, 2)): -Ft / t + sp.diff(Phi, th, 2) - fPhi / t}


def auf_schale(expr, Zth=Zth_einzeit, n1=N1, n2=N2):
    """nu-Ableitungen durch die Rekonstruktion, P_tt, Phi_tt durch die Bohmschen Gleichungen,
    Z_theta durch die Bilanz-Lokalisierung ersetzen."""
    rep = {sp.Derivative(nu, (t, 2)): sp.diff(n1, t),
           sp.Derivative(nu, (th, 2)): sp.diff(n2, th),
           sp.Derivative(nu, t, th): sp.diff(n1, th),
           sp.Derivative(nu, t): n1,
           sp.Derivative(nu, th): n2}
    e = expr.xreplace({k: v for k, v in rep.items() if k.derivative_count == 2})
    e = e.xreplace({k: v for k, v in rep.items() if k.derivative_count == 1})
    e = e.subs(sp.Derivative(Z, th), Zth)
    e = e.xreplace(bohm)
    return sp.simplify(sp.expand(e))


rhoQ = sp.exp(-2 * nu) * Z / (kap * t)
TQ_tt, TQ_thth = -rhoQ, rhoQ                      # p_theta^Q = rho_Q
E_tt = auf_schale(Gmix[0, 0] - kap * (TPhi[0, 0] + TQ_tt))
E_tth = auf_schale(Gmix[0, 1] - kap * TPhi[0, 1])
E_thth = auf_schale(Gmix[1, 1] - kap * (TPhi[1, 1] + TQ_thth))
pr.check("G1.1", "G^t_t = kappa (T^Phi + T^Q)^t_t mit rho_Q = e^{-2nu} Z/(kappa t)", is_zero(E_tt), str(E_tt)[:200])
pr.check("G1.2", "G^t_theta = kappa T^Phi^t_theta (keine Quanten-Impulsdichte)", is_zero(E_tth), str(E_tth)[:200])
pr.check("G1.3", "G^theta_theta = kappa (T^Phi + T^Q)^theta_theta mit p_theta^Q = rho_Q", is_zero(E_thth), str(E_thth)[:200])
pr.mutation("G1.3m", "Gegenprobe: p_theta^Q = -rho_Q (Potentialform) verletzt die theta-theta-Gleichung",
            is_zero(auf_schale(Gmix[1, 1] - kap * (TPhi[1, 1] - rhoQ))))
pr.mutation("G1.1m", "Gegenprobe: nu_t ohne Quantenenergie Z verletzt die t-t-Gleichung",
            is_zero(auf_schale(Gmix[0, 0] - kap * (TPhi[0, 0] + TQ_tt), n1=N1 - Z)))

# Integrabilitaet der nu-Gleichungen
integ = sp.simplify(sp.expand((sp.diff(N1, th) - sp.diff(N2, t)).subs(sp.Derivative(Z, th), Zth_einzeit).xreplace(bohm)))
pr.check("G2.1", "Integrabilitaet: d_theta nu_t = d_t nu_theta mit der Bilanz-Lokalisierung", is_zero(integ), str(integ))
Qloc = sp.Function("Q")(t, th)
integ_lok = sp.simplify(sp.expand((sp.diff(N1, th) - sp.diff(N2, t)).subs(sp.Derivative(Z, th), kap * sp.diff(Qloc, th)).xreplace(bohm)))
defekt_lok = -integ_lok          # D = d_t nu_theta - d_theta nu_t
pr.check("G2.2", "mit lokaler Dichte (Z_theta = kappa Q_theta) bleibt D = -(F_P P_th/2 + kappa(f Phi_th + Q_th)) wie in Phase 7",
         is_zero(defekt_lok + (FP * Pth / 2 + kap * (fPhi * Fth + sp.diff(Qloc, th)))), str(defekt_lok))
pr.mutation("G2.2m", "Gegenprobe: lokale Dichte sei integrabel",
            is_zero(integ_lok))

# Transversale Spannungen aus den xx- und yy-Gleichungen, Bianchi-Kontrolle
TPx = auf_schale(TPhi[2, 2])
pxQ = auf_schale((Gmix[2, 2] - kap * TPhi[2, 2]) / kap)
pyQ = auf_schale((Gmix[3, 3] - kap * TPhi[3, 3]) / kap)
aniso = sp.simplify(pxQ - pyQ)
pr.check("G3.1", "anisotrope Quantenspannung p_x^Q - p_y^Q ist proportional zur P-Quantenkraft F_P",
         is_zero(aniso.subs(FP, 0)) and not is_zero(aniso), str(aniso))
pperp = sp.simplify((pxQ + pyQ) / 2)
# t-Bilanz der Quantenspannung (B1 aus phase30, R = t, m = 0): mit Kraftterm des Skalarfeldes und der P-Kraft
rho_s, pth_s = rhoQ, rhoQ
bil_t_Q = (-sp.diff(rho_s, t) - sp.diff(nu, t) * (rho_s + pth_s) - (1 / t) * (rho_s + pperp)
           - sp.diff(P, t) / 2 * aniso)
kraft_t = sp.exp(-2 * nu) * fPhi * Ft / t        # nabla T^Phi_t = Box Phi * Phi_t, Box Phi = e^{-2nu} f/t
bil_t = auf_schale(bil_t_Q + kraft_t)
pr.check("G3.2", "t-Bilanz der Gesamtspannung verschwindet (Bianchi-Kontrolle der transversalen Spannung)",
         is_zero(bil_t), str(bil_t)[:300])
bil_th_Q = (sp.diff(pth_s, th) + sp.diff(nu, th) * (rho_s + pth_s) - sp.diff(P, th) / 2 * aniso)
kraft_th = sp.exp(-2 * nu) * fPhi * Fth / t
bil_th = auf_schale(bil_th_Q + kraft_th)
pr.check("G3.3", "theta-Bilanz der Gesamtspannung verschwindet", is_zero(bil_th), str(bil_th)[:300])
pr.mutation("G3.3m", "Gegenprobe: ohne Anisotropie-Term verschwindet die theta-Bilanz nicht",
            is_zero(auf_schale(sp.diff(pth_s, th) + sp.diff(nu, th) * (rho_s + pth_s) + kraft_th)))
# R-Gleichung: R^x_x + R^y_y = kappa (rho - p_theta) = 0 fuer R = t
Rxy = auf_schale(Rmix[2, 2] + Rmix[3, 3])
pr.check("G3.4", "R-Gleichung: R^x_x + R^y_y = 0 = kappa(rho - p_theta) (Flaechenzeit bleibt zulaessig)",
         is_zero(Rxy), str(Rxy))
pr.check("G3.5", "klassischer Grenzfall: ohne Quantenkraefte und Z verschwinden alle Quantenspannungen",
         is_zero(pperp.subs({FP: 0, fPhi: 0}).subs(Z, 0).doit()) and is_zero(aniso.subs(FP, 0)))

# ------------------------------------------------------------------ Teil N: numerisches Bohmsches Gowdy-Universum
hb, kn = 1.0, 0.2          # hbar, kappa (numerisch)
K, NT = 12, 512
thg = np.linspace(0, 2 * np.pi, NT, endpoint=False)
ks = np.arange(1, K + 1)
rng = np.random.default_rng(20261208)


def modenbreiten(tt):
    w = hankel1(0, ks * tt)
    wd = -ks * hankel1(1, ks * tt)
    A = -(1j * tt / hb) * wd / w
    return A.real, A.imag, np.abs(w)


t0 = 1.0
a0, b0, r0 = modenbreiten(t0)
felder = []
for _ in range(2):         # zwei Felder: q_P = P/sqrt(2 kappa) und Phi
    xs = rng.normal(0, np.sqrt(1 / (2 * a0)))
    ys = rng.normal(0, np.sqrt(1 / (2 * a0)))
    felder.append((xs, ys))
C = np.cos(np.outer(thg, ks)) / np.sqrt(np.pi)
S = np.sin(np.outer(thg, ks)) / np.sqrt(np.pi)


def dichten(tt, lokal=False):
    a, b, r = modenbreiten(tt)
    nut = np.full(NT, -1 / (4 * tt))
    nuth = np.zeros(NT)
    for xs0, ys0 in felder:
        fak = r / r0                                     # Bohmsche Bahnen x_k(t) = x_k(t0) |w_k(t)|/|w_k(t0)|
        xs, ys = xs0 * fak, ys0 * fak
        px, py = -hb * b * xs, -hb * b * ys              # Bohmsche Impulse p = dS/dx
        q = C @ xs + S @ ys
        qp = (-S * ks) @ xs + (C * ks) @ ys
        pi = C @ px + S @ py
        H = pi**2 / (2 * tt) + tt * qp**2 / 2
        F = C @ (a * xs) + S @ (a * ys)
        G = C @ (a**2 * xs) + S @ (a**2 * ys)
        Qd = -(hb**2 / (2 * tt)) * F**2                   # renormierte lokale Dichte
        f = -(hb**2 / tt) * G                            # Quantenkraftdichte
        # Bilanz-Lokalisierung: d_theta Qt = -f q', Nullmode wie Q
        src = -f * qp
        sh = np.fft.fft(src)
        kk = np.fft.fftfreq(NT, d=1.0 / NT)
        sh[1:] = sh[1:] / (1j * kk[1:])
        sh[0] = 0
        Qt = np.real(np.fft.ifft(sh))
        Qt += Qd.mean() - Qt.mean()
        nut += kn * (H + (Qd if lokal else Qt))
        nuth += kn * pi * qp
        _ = q
    return nut, nuth


def dtheta(fun):
    kk = np.fft.fftfreq(NT, d=1.0 / NT)
    return np.real(np.fft.ifft(1j * kk * np.fft.fft(fun)))


h = 1e-4
res_e, res_l, glob = [], [], []
for tt in (1.3, 2.0, 2.7):
    nut, nuth = dichten(tt)
    nut_l, _ = dichten(tt, lokal=True)
    dt_nuth = (dichten(tt + h)[1] - dichten(tt - h)[1]) / (2 * h)
    res_e.append(np.max(np.abs(dt_nuth - dtheta(nut))) / np.max(np.abs(dt_nuth)))
    res_l.append(np.max(np.abs(dt_nuth - dtheta(nut_l))) / np.max(np.abs(dt_nuth)))
    glob.append(abs(np.mean(nuth)))
pr.check("N1.1", "globale Bedingung: Mittel von nu_theta verschwindet (nu periodisch) fuer alle Zeiten",
         max(glob) < 1e-12, f"{glob}")
pr.check("N1.2", "Bohmsches Universum: d_t nu_theta = d_theta nu_t mit Bilanz-Lokalisierung (relativ < 1e-6)",
         max(res_e) < 1e-6, f"relative Reste {res_e}")
pr.check("N1.3", "mit lokaler Dichte bleibt ein Rest der Ordnung 1 (Defekt D)", min(res_l) > 1e-2, f"{res_l}")
pr.mutation("N1.3m", "Gegenprobe: lokale Dichte sei ebenfalls integrabel (Rest < 1e-6)", max(res_l) < 1e-6)

ok = pr.finish()
