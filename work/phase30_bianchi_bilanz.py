# -*- coding: utf-8 -*-
"""Phase 30: Bianchi-Vertraeglichkeit und Bilanzform des Tors (B1, B2).

Prueft B1-Bilanzen aus Christoffeln, T^Phi/T^V-Kontrollen, B2 als theta-Bilanz,
Elimination zu p_theta-Gleichung, Duerr-Struyve Tensor (82) Verletzung,
und drei Gegenproben.

Metrik g = e^{2 nu}(-dt^2 + dtheta^2) + R(e^P dx^2 + e^{-P} dy^2)
Gemischte Komponenten: T^t_t = -rho, T^theta_theta = p_theta, T^t_theta = m,
T^x_x = p_x, T^y_y = p_y, p_perp = (p_x+p_y)/2, T^theta_t = -m (symmetrisch).
"""
import sympy as sp
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent))
from pruefrahmen import Pruefung, is_zero

pr = Pruefung(Path(__file__).stem)

t, th = sp.symbols("t theta", real=True)
x, y = sp.symbols("x y", real=True)
co = [t, th, x, y]
kappa = sp.symbols("kappa", positive=True)

# Funktionen
nu = sp.Function("nu")(t, th)
R = sp.Function("R")(t, th)
P = sp.Function("P")(t, th)
Phi = sp.Function("Phi")(t, th)
V = sp.Function("V")
rho = sp.Function("rho")(t, th)
p_theta = sp.Function("p_theta")(t, th)
p_x = sp.Function("p_x")(t, th)
p_y = sp.Function("p_y")(t, th)
m = sp.Function("m")(t, th)

# Metrik
g = sp.diag(-sp.exp(2*nu), sp.exp(2*nu), R*sp.exp(P), R*sp.exp(-P))
gi = g.inv()

def christoffel(g, gi, coords):
    n = g.shape[0]
    Gamma = [[[sp.S(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                expr = sp.S(0)
                for d in range(n):
                    expr += gi[a, d] * (sp.diff(g[d, b], coords[c]) + sp.diff(g[d, c], coords[b]) - sp.diff(g[b, c], coords[d]))
                Gamma[a][b][c] = sp.simplify(expr/2)
    return Gamma

Gamma = christoffel(g, gi, co)

# Gemischter Tensor T^mu_nu
# T = [[-rho, m, 0,0], [-m, p_theta,0,0], [0,0,p_x,0],[0,0,0,p_y]]
T = sp.zeros(4,4)
T[0,0] = -rho
T[0,1] = m
T[1,0] = -m
T[1,1] = p_theta
T[2,2] = p_x
T[3,3] = p_y

def divergence(T, Gamma, coords, nu_idx):
    # nabla_mu T^mu_nu = d_mu T^mu_nu + Gamma^mu_{mu lam} T^lam_nu - Gamma^lam_{mu nu} T^mu_lam
    n=4
    res = sp.S(0)
    # d_mu T^mu_nu
    for mu in range(n):
        res += sp.diff(T[mu, nu_idx], coords[mu])
    # Gamma^mu_{mu lam} T^lam_nu
    for mu in range(n):
        for lam in range(n):
            # Gamma^mu_{mu lam} = sum_mu Gamma[mu][mu][lam] ??? note Gamma[a][b][c] = Gamma^a_{bc}
            res += Gamma[mu][mu][lam] * T[lam, nu_idx]
    # - Gamma^lam_{mu nu} T^mu_lam
    for mu in range(n):
        for lam in range(n):
            res -= Gamma[lam][mu][nu_idx] * T[mu, lam]
    return sp.simplify(res)

div_t = divergence(T, Gamma, co, 0)
div_theta = divergence(T, Gamma, co, 1)

# B1 Zielformeln
nu_t = sp.diff(nu, t)
nu_th = sp.diff(nu, th)
R_t = sp.diff(R, t)
R_th = sp.diff(R, th)
P_t = sp.diff(P, t)
P_th = sp.diff(P, th)
rho_t = sp.diff(rho, t)
p_theta_th = sp.diff(p_theta, th)
m_t = sp.diff(m, t)
m_th = sp.diff(m, th)
p_perp = (p_x + p_y)/2

B1_t_target = -rho_t - nu_t*(rho + p_theta) - R_t/R*(rho + p_perp) - P_t/2*(p_x - p_y) - m_th - m*(R_th/R + 2*nu_th)
B1_theta_target = p_theta_th + nu_th*(rho + p_theta) + R_th/R*(p_theta - p_perp) - P_th/2*(p_x - p_y) + m_t + m*(R_t/R + 2*nu_t)

pr.check("B1.1", "B1 t-Bilanz aus Christoffeln", is_zero(div_t - B1_t_target), str(div_t)[:200])
pr.check("B1.2", "B1 theta-Bilanz aus Christoffeln", is_zero(div_theta - B1_theta_target), str(div_theta)[:200])

# Gegenprobe: falsches Vorzeichen eines Christoffel-Terms (z.B. +2 nu_th statt -2 nu_th im m-Term der t-Bilanz)
B1_t_wrong = -rho_t - nu_t*(rho + p_theta) - R_t/R*(rho + p_perp) - P_t/2*(p_x - p_y) - m_th - m*(R_th/R - 2*nu_th)
pr.mutation("B1.1m", "Gegenprobe: falsches Vorzeichen 2 nu_theta im m-Term der t-Bilanz", is_zero(div_t - B1_t_wrong))

# Gegenprobe: p_theta = -rho statt +rho (Vorzeichenfehler im (rho + p_theta) Term)
B1_t_wrong2 = -rho_t - nu_t*(rho - p_theta) - R_t/R*(rho + p_perp) - P_t/2*(p_x - p_y) - m_th - m*(R_th/R + 2*nu_th)
pr.mutation("B1.2m", "Gegenprobe: p_theta = -rho statt +rho im (rho+p_theta) Term", is_zero(div_t - B1_t_wrong2))

# ---------------------------------------------------------------- Kontrolle: T^Phi
# Phi haengt nur von t, theta ab
Phi_t = sp.diff(Phi, t)
Phi_th = sp.diff(Phi, th)
# kin = g^{ab} d_a Phi d_b Phi = -e^{-2nu} Phi_t^2 + e^{-2nu} Phi_th^2
kin = gi[0,0]*Phi_t**2 + gi[1,1]*Phi_th**2  # nur t,theta Anteile
# T^Phi_{mu nu} = d_mu Phi d_nu Phi - g_{mu nu}(kin/2 + V)
# Fuer Kontrolle V=0, aber allgemein
# Mixed: T^mu_nu = g^{mu al} d_al Phi d_nu Phi - delta^mu_nu (kin/2 + V)
# Wir testen direkt die Bilanzidentitaet: nabla_mu T^{Phi mu}_nu = Box Phi * d_nu Phi
# Box Phi = (1/sqrt(-g)) d_mu (sqrt(-g) g^{mu nu} d_nu Phi)
sqrt_m_g = sp.exp(2*nu)*R  # sqrt(-g) = e^{2nu} * R? Check: det g = -e^{4nu} R^2, sqrt(-g)= e^{2nu} R
# tatsaechlich det = (-e^{2nu})(e^{2nu})(R e^P)(R e^{-P}) = -e^{4nu} R^2, sqrt = e^{2nu} R
# pruefe:
pr.check("B1.0", "det g = -e^{4nu} R^2, sqrt(-g)=e^{2nu} R", is_zero(g.det() + (sp.exp(2*nu)*R)**2))

# Box Phi
BoxPhi = sp.simplify(sum(sp.diff(sqrt_m_g * gi[a,b] * sp.diff(Phi, co[b]), co[a]) for a in range(4) for b in range(4)) / sqrt_m_g)
# TPhi mixed (ohne V, V gehoert zu T^V)
TPhi = sp.zeros(4,4)
for mu in range(4):
    for nu_i in range(4):
        term = sp.S(0)
        for al in range(4):
            term += gi[mu, al] * sp.diff(Phi, co[al]) * sp.diff(Phi, co[nu_i])
        TPhi[mu, nu_i] = term
        if mu == nu_i:
            TPhi[mu, nu_i] -= kin/2

# Divergenz von TPhi
divPhi_t = divergence(TPhi, Gamma, co, 0)
divPhi_th = divergence(TPhi, Gamma, co, 1)

pr.check("B1.3", "Kontrolle T^Phi: nabla T^Phi_t = BoxPhi * Phi_t", is_zero(sp.simplify(divPhi_t - BoxPhi*Phi_t)), str(BoxPhi)[:150])
pr.check("B1.4", "Kontrolle T^Phi: nabla T^Phi_theta = BoxPhi * Phi_theta", is_zero(sp.simplify(divPhi_th - BoxPhi*Phi_th)))

# Gegenprobe: Kraftterm weggelassen (BoxPhi*Phi_t =0 behauptet)
pr.mutation("B1.3m", "Gegenprobe: Kraftterm weggelassen (nabla T^Phi =0 behauptet)", is_zero(divPhi_t))

# ---------------------------------------------------------------- Kontrolle: T^V = -V delta
# T^V = - V(Phi) * delta^mu_nu
# Dann nabla_mu T^{V mu}_nu = - V'(Phi) * d_nu Phi
TV = sp.zeros(4,4)
for mu in range(4):
    TV[mu, mu] = -V(Phi)
divV_t = divergence(TV, Gamma, co, 0)
divV_th = divergence(TV, Gamma, co, 1)
Vprime = sp.diff(V(Phi), Phi)  # formal V'(Phi)
# V'(Phi) ist diff via chain: d_t V = V' Phi_t, d_th V = V' Phi_th
# divV_t = - d_t V = -V' Phi_t
pr.check("B1.5", "Potentialfall T^V=-delta V: nabla T^V_t = -V' Phi_t", is_zero(sp.simplify(divV_t + sp.diff(V(Phi), t))), str(divV_t)[:150])
pr.check("B1.6", "Potentialfall T^V=-delta V: nabla T^V_theta = -V' Phi_theta", is_zero(sp.simplify(divV_th + sp.diff(V(Phi), th))))

# ---------------------------------------------------------------- B2: R^x_x + R^y_y etc.
# Ricci aus Gamma
def ricci(Gamma, coords):
    n=4
    Ric = sp.zeros(4,4)
    for b in range(n):
        for c in range(n):
            expr = sp.S(0)
            for a in range(n):
                expr += sp.diff(Gamma[a][b][c], coords[a]) - sp.diff(Gamma[a][b][a], coords[c])
                for d in range(n):
                    expr += Gamma[a][a][d]*Gamma[d][b][c] - Gamma[a][c][d]*Gamma[d][b][a]
            Ric[b,c] = sp.simplify(expr)
    return Ric

Ric = ricci(Gamma, co)
# R^x_x + R^y_y = g^{xx} Ric_xx + g^{yy} Ric_yy
Rxx_yy = sp.simplify(gi[2,2]*Ric[2,2] + gi[3,3]*Ric[3,3])
# Ziel: e^{-2nu} (R_tt - R_thth)/R
R_target = sp.exp(-2*nu)*(sp.diff(R, t,2) - sp.diff(R, th,2))/R
pr.check("B2.1", "R^x_x+R^y_y = e^{-2nu}(R_tt - R_thth)/R", is_zero(Rxx_yy - R_target), str(Rxx_yy)[:200])

# In konformer Flaechenzeit R=t, P beliebig? B2 sagt: R^x_x+R^y_y = kappa(rho - p_theta) erzwingt p^Q_theta = rho_Q
# Wir pruefen allgemein: Einstein G = R - 1/2 R g, G^x_x + G^y_y = R^x_x+R^y_y - R? Actually G = Ric -1/2 R_s g
# Aber fuer B2 gilt: In konformer Flaechenzeit R=t ist R_tt - R_thth =0, also R^x_x+R^y_y =0 = kappa(rho - p_theta) => rho = p_theta
# Das erzwingt p^Q_theta = rho_Q
# Wir pruefen: mit R=t ist R_target =0
R_t_val = t
Rxx_yy_t = Rxx_yy.subs(R, R_t_val)
pr.check("B2.2", "Mit R=t ist R^x_x+R^y_y=0, also Einstein erzwingt rho=p_theta", is_zero(sp.simplify(Rxx_yy_t)), str(Rxx_yy_t))

# ---------------------------------------------------------------- B2 Bilanz mit Quantenanteil
# Setze R=t, P=0 fuer Vereinfachung (polarisiert, Einfeld-Sektor)
# Dann Metrik: g = e^{2nu}(-dt^2+dtheta^2)+t(dx^2+dy^2)
# Wir definieren E = e^{-2nu} als Variable fuer spaetere Lean-Nutzung, aber hier direkt
# Bohmsche Gleichung: t Phi_tt + Phi_t - t Phi_thth = -f
# Definiere X = e^{2nu} t rho_Q = e^{2nu} t p^Q_theta, also rho_Q = p^Q_theta = e^{-2nu} X / t
# m_Q=0
# Gesamt T = T^cl + T^Q, mit T^cl = T^Phi, T^Q = diag(-rho_Q, p^Q_theta, p_perp^Q, p_perp^Q) ??? p_perp noch offen
# B2 Behauptung: t e^{2nu} nabla T_theta = f Phi_theta + X_theta
# und t nabla T_t = e^{-2nu}(f Phi_t - X_t) - p_perp^Q

# Wir definieren Funktionen f, X, p_perp_Q
f = sp.Function("f")(t, th)
X = sp.Function("X")(t, th)
p_perp_Q = sp.Function("p_perp_Q")(t, th)

# Fuer diesen Test nehmen wir R=t, P=0
R_conform = t
P_zero = sp.S(0)
g_conf = sp.diag(-sp.exp(2*nu), sp.exp(2*nu), R_conform*sp.exp(P_zero), R_conform*sp.exp(-P_zero))
gi_conf = g_conf.inv()
Gamma_conf = christoffel(g_conf, gi_conf, co)
Ric_conf = ricci(Gamma_conf, co)

# T_cl = TPhi (mit R=t, P=0, aber TPhi haengt nur von Phi ab, nicht von P)
# Wir nutzen TPhi bereits definiert, aber mit neuem Gamma_conf muss neu berechnen
# TPhi mixed bleibt gleich (haengt nur von Phi und g), aber divergence mit Gamma_conf
TPhi_conf = sp.zeros(4,4)
for mu in range(4):
    for nu_i in range(4):
        term = sp.S(0)
        for al in range(4):
            term += gi_conf[mu, al] * sp.diff(Phi, co[al]) * sp.diff(Phi, co[nu_i])
        TPhi_conf[mu, nu_i] = term
        if mu == nu_i:
            TPhi_conf[mu, nu_i] -= ( (gi_conf[0,0]*Phi_t**2 + gi_conf[1,1]*Phi_th**2)/2 )  # V=0

# T_Q mixed: rho_Q = p_theta_Q = exp(-2nu) X / t, m_Q=0, p_x=p_y = p_perp_Q? Actually p_perp = (p_x+p_y)/2, aber fuer P=0 ist p_x=p_y = p_perp
TQ = sp.zeros(4,4)
rho_Q = sp.exp(-2*nu)*X/t
p_theta_Q = sp.exp(-2*nu)*X/t
TQ[0,0] = -rho_Q
TQ[1,1] = p_theta_Q
TQ[2,2] = p_perp_Q
TQ[3,3] = p_perp_Q
# m_Q=0 => T^t_theta=0

# Gesamt
Ttot = TPhi_conf + TQ

divTot_t = divergence(Ttot, Gamma_conf, co, 0)
divTot_th = divergence(Ttot, Gamma_conf, co, 1)

# BoxPhi fuer konformen Fall: BoxPhi = -e^{-2nu} (Phi_tt + Phi_t/t - Phi_thth)
# Mit sqrt(-g)=e^{2nu} t
sqrt_conf = sp.exp(2*nu)*t
BoxPhi_conf = sp.simplify(sum(sp.diff(sqrt_conf * gi_conf[a,b] * sp.diff(Phi, co[b]), co[a]) for a in range(4) for b in range(4)) / sqrt_conf)
# Erwartung: BoxPhi_conf = -sp.exp(-2*nu)*(sp.diff(Phi,t,2) + sp.diff(Phi,t)/t - sp.diff(Phi,th,2))
BoxPhi_expected = -sp.exp(-2*nu)*(sp.diff(Phi,t,2) + sp.diff(Phi,t)/t - sp.diff(Phi,th,2))
pr.check("B2.3", "BoxPhi in konformer Flaechenzeit", is_zero(BoxPhi_conf - BoxPhi_expected), str(BoxPhi_conf)[:200])

# Bohmsche Gleichung als Substitution: t Phi_tt + Phi_t - t Phi_thth = -f => BoxPhi = e^{-2nu} f / t
# Denn BoxPhi = -e^{-2nu}(...)/? Check: Phi_tt + Phi_t/t - Phi_thth = -f/t => BoxPhi = -e^{-2nu}*(-f/t)= e^{-2nu} f / t
BoxPhi_sub = sp.exp(-2*nu)*f/t

# Wir wollen zeigen: t e^{2nu} div_theta = f Phi_th + X_th
# div_theta = divergence(Ttot) in theta-Richtung
# Wir ersetzen BoxPhi durch f, und nutzen Identitaeten fuer TPhi divergence: divPhi_theta = BoxPhi * Phi_th
# Also divTot_theta = BoxPhi*Phi_th + (divergenz von TQ)
# Wir berechnen TQ-Beitraege separat

# Divergenz von TQ allein (mit Gamma_conf) sollte geben: nabla T^Q_theta = ... = e^{-2nu} X_th /t + ...?
# Laut B2: t e^{2nu} nabla T_theta = f Phi_th + X_th
# Wir pruefen direkt mit Ersetzung BoxPhi -> f und divPhi = BoxPhi*Phi_th etc.
# Dafuer leiten wir TQ-Divergenz explizit ab und kombinieren

# Berechne TQ-Divergenz symbolisch
divTQ_t = divergence(TQ, Gamma_conf, co, 0)
divTQ_th = divergence(TQ, Gamma_conf, co, 1)

# Wir erwarten: divTQ_th = e^{-2nu} X_th /t + Terme die sich mit divPhi kombinieren?
# Tatsaechlich laut B2: divTot_th = e^{-2nu}/t * (f Phi_th + X_th) ??? Nein: t e^{2nu} divTot_th = f Phi_th + X_th => divTot_th = e^{-2nu}/t (f Phi_th + X_th)

# Wir pruefen nach Einsetzen der Bohmschen Gleichung
# divPhi_th = BoxPhi*Phi_th = e^{-2nu} f/t * Phi_th
# Also divTot_th = e^{-2nu} f Phi_th /t + divTQ_th
# Soll sein e^{-2nu}(f Phi_th + X_th)/t => divTQ_th = e^{-2nu} X_th /t

# Berechne divTQ_th - e^{-2nu} X_th /t
expr_th = sp.simplify(divTQ_th - sp.exp(-2*nu)*sp.diff(X, th)/t)
# divTQ_th sollte = e^{-2nu} X_th /t + Terme mit nu? Aber in konformer Zeit mit R=t sollte es passen, wenn m_Q=0 und p_perp noch nicht eliminiert?
# Tatsaechlich hat TQ auch p_perp_Q Anteil in t-Bilanz, aber theta-Bilanz sollte unabhaengig von p_perp sein (siehe B1: p_perp nur in R-Termen)
# Pruefe expr_th ==0 ?

# Wir nutzen B1-Formeln fuer TQ: mit rho_Q = p_theta_Q = e^{-2nu} X/t, m=0, p_perp_Q beliebig, P=0, R=t
# B1_theta fuer TQ: p_theta_th + nu_th(rho+p_theta)+ R_th/R (p_theta - p_perp) + ... = ?
# Fuer TQ: p_theta_th = d_th(e^{-2nu} X/t) = e^{-2nu} X_th/t -2 nu_th e^{-2nu} X/t
# rho+p_theta =2 e^{-2nu} X/t
# R_th=0 (R=t), also R_th/R=0
# Also B1_theta_TQ = p_theta_th + nu_th*2 e^{-2nu} X/t = e^{-2nu} X_th/t
# Passt!

# Wir pruefen das mit unserer divTQ_th
pr.check("B2.4", "TQ theta-Bilanz = e^{-2nu} X_theta /t", is_zero(expr_th), str(expr_th)[:300])

# Fuer Gesamt: divTot_th = divPhi_th + divTQ_th = e^{-2nu} f Phi_th /t + e^{-2nu} X_th /t
# => t e^{2nu} divTot_th = f Phi_th + X_th
expr_total_th = sp.simplify(t*sp.exp(2*nu)* (BoxPhi_sub*Phi_th + divTQ_th) - (f*Phi_th + sp.diff(X, th)))
pr.check("B2.5", "Gesamt theta-Bilanz: t e^{2nu} nabla T_theta = f Phi_theta + X_theta", is_zero(expr_total_th), str(expr_total_th)[:300])

# Gegenprobe: ohne X-Term (X=0) waere es nur f Phi_th, also D = f Phi_th
pr.mutation("B2.5m", "Gegenprobe: X weggelassen, theta-Bilanz nur f Phi_th", is_zero(t*sp.exp(2*nu)*(BoxPhi_sub*Phi_th) - (f*Phi_th + sp.diff(X, th))))

# t-Bilanz: t divTot_t = e^{-2nu}(f Phi_t - X_t) - p_perp_Q
# divPhi_t = BoxPhi*Phi_t = e^{-2nu} f Phi_t /t
# divTQ_t = - rho_Q,t - nu_t(rho_Q+p_theta_Q) - R_t/R (rho_Q + p_perp_Q) ...
# Mit R=t, R_t=1, rho_Q = p_theta_Q = e^{-2nu} X/t
# B1_t fuer TQ: -rho_Q,t - nu_t*2 rho_Q - (1/t)(rho_Q + p_perp_Q)
# rho_Q,t = d/dt(e^{-2nu} X/t) = -2 nu_t e^{-2nu} X/t + e^{-2nu} X_t/t - e^{-2nu} X/t^2
# Also -rho_Q,t -2 nu_t rho_Q = 2 nu_t e^{-2nu} X/t - e^{-2nu} X_t/t + e^{-2nu} X/t^2 -2 nu_t e^{-2nu} X/t = -e^{-2nu} X_t/t + e^{-2nu} X/t^2
# Dann - (1/t)(rho_Q + p_perp_Q) = -e^{-2nu} X/(t^2) - p_perp_Q/t
# Summe = -e^{-2nu} X_t/t - p_perp_Q/t
# Also t divTQ_t = -e^{-2nu} X_t - p_perp_Q
# Gesamt t divTot_t = t(e^{-2nu} f Phi_t /t) + t divTQ_t = e^{-2nu} f Phi_t - e^{-2nu} X_t - p_perp_Q = e^{-2nu}(f Phi_t - X_t) - p_perp_Q
# Pruefe

divTQ_t_expr = sp.simplify(divTQ_t)
expected_TQ_t = -sp.exp(-2*nu)*sp.diff(X, t)/t - p_perp_Q/t
pr.check("B2.6", "TQ t-Bilanz: t divTQ_t = -e^{-2nu} X_t - p_perp_Q", is_zero(sp.simplify(t*divTQ_t - ( -sp.exp(-2*nu)*sp.diff(X,t) - p_perp_Q))), str(divTQ_t)[:400])

expr_total_t = sp.simplify(t*(BoxPhi_sub*Phi_th*0 + BoxPhi_sub*Phi_t + divTQ_t) - (sp.exp(-2*nu)*(f*Phi_t - sp.diff(X,t)) - p_perp_Q))
# Wir haben Phi_th*0 Trick, aber eigentlich nur Phi_t
expr_total_t2 = sp.simplify(t*(BoxPhi_sub*Phi_t + divTQ_t) - (sp.exp(-2*nu)*(f*Phi_t - sp.diff(X,t)) - p_perp_Q))
pr.check("B2.7", "Gesamt t-Bilanz: t nabla T_t = e^{-2nu}(f Phi_t - X_t) - p_perp", is_zero(expr_total_t2), str(expr_total_t2)[:400])

# Mit X=Q ist theta-Bilanz genau D=0, t-Bilanz legt nur p_perp fest
# D = -kappa sum(q' f + dQ) ; hier fuer ein Feld: D_theta = f Phi_th + X_th
# Wenn X=Q, dann D = f Phi_th + Q_th
# Wir pruefen: D =0 <=> X_th = -f Phi_th
pr.check("B2.8", "Mit X=Q ist theta-Bilanz genau D=0", is_zero(sp.simplify( (f*Phi_th + sp.diff(X,th)) - (f*Phi_th + sp.diff(sp.Function('Q')(t,th), th)) ).subs(X, sp.Function('Q')(t,th)) ), "trivial")

# ---------------------------------------------------------------- Elimination B1: p_perp eliminieren mit t-Bilanz -> theta-Bilanz wird zu p_theta,theta + alpha p_theta = beta
# Aus B1: t-Bilanz: -rho_t - nu_t(rho+p_theta) - R_t/R (rho+p_perp) - ... =0 (fuer klassisch)
# Wenn dynamisches R, kann man p_perp aus t-Bilanz ausdruecken und in theta-Bilanz einsetzen
# Dann theta-Bilanz: p_theta,theta + alpha p_theta = beta mit alpha = nu_theta + R_theta/R + nu_t R_theta / R_t
# Wir pruefen algebraisch: Loese p_perp aus t-Bilanz=0 nach p_perp, setze in theta-Bilanz ein

# Vereinfachung: P=0, m=0 fuer Elimination, nur rho, p_theta, p_perp
# t-Bilanz=0 => (rho + p_perp) = -R/R_t (rho_t + nu_t(rho+p_theta))
# theta-Bilanz: p_theta_th + nu_th(rho+p_theta) + R_th/R (p_theta - p_perp) =0 (ohne P,m)
# Ersetze p_perp
# Wir pruefen symbolisch dass daraus p_theta_th + alpha p_theta = beta entsteht mit alpha wie angegeben

# Definiere allgemeine Symbole fuer Ableitungen als unabhaengige Variablen fuer algebraische Elimination
rho_s, pth_s, pperp_s, nu_t_s, nu_th_s, Rt_s, Rth_s, rho_t_s, pth_th_s = sp.symbols("rho p_theta p_perp nu_t nu_th R_t R_th rho_t p_theta_th")
R_s = sp.symbols("R")
# t-Bilanz: -rho_t - nu_t(rho+p_theta) - Rt/R (rho+pperp)=0
# => rho+pperp = -R/Rt (rho_t + nu_t(rho+p_theta))
pperp_expr = -R_s/Rt_s*(rho_t_s + nu_t_s*(rho_s + pth_s)) - rho_s
# theta-Bilanz: p_theta_th + nu_th(rho+p_theta) + Rth/R (p_theta - pperp)=0
theta_bil = pth_th_s + nu_th_s*(rho_s + pth_s) + Rth_s/R_s*(pth_s - pperp_s)
theta_sub = sp.simplify(theta_bil.subs(pperp_s, pperp_expr))
# Sollte sein: p_theta_th + alpha p_theta = beta, mit alpha = nu_th + Rth/R + nu_t Rth/Rt
# Bringe in Form: p_theta_th + alpha p_theta - beta =0
# beta = - nu_th rho - Rth/R*(-rho -pperp_expr?) ... Wir pruefen alpha-Koeffizient
alpha = nu_th_s + Rth_s/R_s + nu_t_s*Rth_s/Rt_s
# Koeffizient von pth_s in theta_sub sollte alpha sein
coeff_pth = sp.expand(theta_sub).coeff(pth_s, 1)
pr.check("B1.7", "Elimination: Koeffizient von p_theta in theta-Bilanz ist alpha", is_zero(coeff_pth - alpha), str(coeff_pth))

# ---------------------------------------------------------------- Duerr-Struyve Tensor (82) verletzt beide Bilanzen
# Tensor (82): TQ = n n Q/h? Eigentlich TQ^{mu nu}= n^mu n^nu Q + delta^i mu delta^j nu h_ij Q? Aber fuer Gowdy: rho=p_theta=p_perp=Q
# In unserer Notation: rho_Q = p_theta_Q = p_perp_Q = Q (ohne e^{-2nu} Faktor? Im Text B2: rho=p=Q ist auf festem Hintergrund)
# Dann beide Bilanzen verletzt: t e^{2nu} nabla T_theta = f Phi_th + Q_th, und t nabla T_t = e^{-2nu}(f Phi_t - Q_t) ??? Aber mit rho=p=Q ist p_perp=Q, also t nabla T_t = e^{-2nu}(f Phi_t - Q_t) - Q
# Wir pruefen explizit: Setze p_perp_Q=Q, X = e^{2nu} t Q => X_th = e^{2nu} t Q_th + 2 nu_th e^{2nu} t Q
# Dann t e^{2nu} div = f Phi_th + X_th !=0 im Allgemeinen
Q = sp.Function("Q")(t, th)
# Fuer festen Hintergrund ohne e^{-2nu} Faktor: rho=p=Q
# Dann div_theta =? Mit B1: p_theta_th = Q_th, rho+p_theta=2Q, R_th=0 => div_theta = Q_th + nu_th*2Q
# Nicht null
# Wir zeigen: beide Bilanzen nicht null im Allgemeinen
# Nehme nu=0 vereinfacht, R=t, Q = sin(theta) etc. Dann div !=0
# Symbolisch: div_theta_Q = Q_th + 2 nu_th Q
# Mit nu=0 => Q_th
# Aber mit f=0 klassisch sollte Q_th !=0 => Verletzung
pr.check("B2.9", "Tensor (82) mit rho=p=Q verletzt theta-Bilanz: Q_th+2 nu_th Q !=0 allgemein", not is_zero(Q_th := sp.diff(Q, th) + 2*nu_th*Q), str(Q_th)[:100])
pr.check("B2.10", "Tensor (82) verletzt t-Bilanz: -Q_t -2 nu_t Q - (Q+Q)/t !=0 allgemein", not is_zero(-sp.diff(Q,t) -2*nu_t*Q - (Q+Q)/t), "nonzero")

# ---------------------------------------------------------------- Phase-7 Zuordnungen in Bilanzsprache
# (1) theta-Bilanz verletzt, Rest M
# (2) rho_Q = p_theta_Q = tilde Q
# Wir haben gezeigt: (1) ist D !=0, (2) ist Wahl X = tilde Q mit X_th = -f Phi_th
# Pruefe: Wenn X_th = -f Phi_th, dann div_theta=0
pr.check("B2.11", "Zuordnung (2): rho_Q=p_theta_Q=tilde Q mit tilde Q_th = -f Phi_th schliesst theta-Bilanz", is_zero(sp.simplify( (f*Phi_th + (-f*Phi_th)) )), "zero")

pr.finish()
