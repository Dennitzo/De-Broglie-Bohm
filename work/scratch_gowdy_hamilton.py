# -*- coding: utf-8 -*-
"""Prototyp: Korrekte Hamilton-Dichte des polarisierten Gowdy-Modells aus der
Einstein-Hilbert-Wirkung + minimalem Skalarfeld, per ADM/Legendre symbolisch.

Metrik (Gowdy-Koordinaten, N Lapse, Nth Shift in theta-Richtung):
  ds^2 = -N^2 dt^2 + e^{2a} (dtheta + Nth dt)^2 + e^{2b} dx^2 + e^{2c} dy^2
Felder: a, b, c, Phi Funktion von (t,theta); N, Nth Multiplikatoren.

Wirkungsdichte (Konvention S = int dt dtheta dxdy L):
  L = sqrt(-g) [ R/(2 kappa) - (1/2) g^{mu nu} dmu Phi dnu Phi - V(Phi) ]

Ausgegeben werden:
  - kanonische Impulse P_a, P_b, P_c, p_Phi (Geschwindigkeits-Quadratform),
  - die Legendre-Transformierte H = P q' - L als Dichte,
  - Kontrolle: H muss ~ N * (Hamilton-Constraint-Dichte) sein.
"""
import sympy as sp
import time

t0 = time.time()

t, th = sp.symbols("t theta", real=True)
coords = (t, th)

N = sp.Function("N")(t, th)
Nth = sp.Function("Nth")(t, th)
a = sp.Function("a")(t, th)
b = sp.Function("b")(t, th)
c = sp.Function("c")(t, th)
Phi = sp.Function("Phi")(t, th)
kappa = sp.Symbol("kappa", positive=True)

# 4-Metrik in (t, theta, x, y)
# g_tt = -N^2 + e^{2a} Nth^2 ; g_ttheta = e^{2a} Nth ; g_thth = e^{2a}
# g_xx = e^{2b} ; g_yy = e^{2c}
g = sp.zeros(4, 4)
g[0, 0] = -N**2 + sp.exp(2*a)*Nth**2
g[0, 1] = g[1, 0] = sp.exp(2*a)*Nth
g[1, 1] = sp.exp(2*a)
g[2, 2] = sp.exp(2*b)
g[3, 3] = sp.exp(2*c)

ginv = g.inv()
sqrt_g = sp.sqrt(-sp.expand(g.det()))
print("sqrt(-g) =", sp.simplify(sqrt_g), flush=True)


def christoffel(gm):
    gi = gm.inv()
    Ch = [[[sp.Integer(0)]*4 for _ in range(4)] for _ in range(4)]
    for al in range(4):
        for be in range(4):
            for ga in range(4):
                s = sp.Integer(0)
                for de in range(4):
                    s += gi[al, de]*(sp.diff(gm[de, ga], coords[be])
                                     + sp.diff(gm[de, be], coords[ga])
                                     - sp.diff(gm[be, ga], coords[de]))
                Ch[al][be][ga] = sp.expand(s/2)
    return Ch


def ricci(Ch, gm):
    R = sp.zeros(4, 4)
    for be in range(4):
        for de in range(4):
            s = sp.Integer(0)
            for ci in range(4):
                s += sp.diff(Ch[ci][de][be], coords[ci]) - sp.diff(Ch[ci][be][ci], coords[de])
                for ei in range(4):
                    s += Ch[ci][ci][ei]*Ch[ei][de][be] - Ch[ci][de][ei]*Ch[ei][be][ci]
            R[be, de] = sp.expand(s)
    return R


Ch = christoffel(g)
R = ricci(Ch, g)
Rscal = sp.expand((ginv*R).trace())
Rscal = sp.simplify(Rscal)
print("R berechnet, Knoten:", Rscal.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

V = sp.Symbol("V", cls=sp.Symbol)  # Placeholder, wird durch V(Phi) ersetzt
# Materie-Lagrange-Dichte
kin = sp.expand(sum(ginv[al, be]*sp.diff(Phi, coords[al])*sp.diff(Phi, coords[be])
                    for al in range(2) for be in range(2)))
Lmat = sqrt_g*(-sp.Rational(1, 2)*kin)
Lgrav = sqrt_g*Rscal/(2*kappa)
L = sp.expand(Lgrav + Lmat)
print("L Knoten:", L.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

# Impulse: nur Terme mit Zeitableitungen von a,b,c,Phi interessieren
da, db, dc, dPhi = [sp.Symbol(s) for s in ("da", "db", "dc", "dPhi")]
# Geschwindigkeits-Quadratform von L in den Dot-Variablen extrahieren:
# L ist polynomial in den Dot-Variablen (Quadratform + lineare Terme via Shift).
# Strategie: L als Funktion der Dot-Variablen auswerten und differenzieren.
subs_dots = {}
for f, d in ((a, da), (b, db), (c, dc), (Phi, dPhi)):
    # Ersetzen wirliche Funktion durch Symbol-Abhaengigkeit nicht moeglich;
    # daher: L ist gebrochen-rational in den Dot-Variablen. Wir differenzieren
    # formal nach abstrakten Dot-Symbolen durch Substitute der Ableitungen.
    pass

# Sauberer Weg: Ableitungen als abstrakte Symbole behandeln.
# Sympy kann nicht direkt nach "dot a" differenzieren; daher substitute:
# Wir berechnen P_a = dL/d(adot) durch Ersetzen von diff(a,t) durch ein Symbol
# in einer "Jet"-Version von L. Dafuer bauen wir L Jet-Weise auf:
# Ersetze a(t,theta) -> A(t,theta) mit A als Value... das ist umstaendlich.
#
# Alternative: Direkte Extraktion der Koeffizienten.
# Da L quadratisch in (da, db, dc, dPhi) ist (keine hoeher), schreibe
# L = (1/2) V_AB qdot^A qdot^B + L_bes + L_0 und lies V_AB ab.
# Wir tun das numerisch-strukturell: L an einer Teststelle mit generischen
# Dot-Werten auswerten ist nicht exakt. Besser: L ist rational in den Dot-Variablen;
# wir extrahieren durch Polynomkoeffizienten nach Ersetzen der Ableitungen
# durch Symbole MUESSen die Abhaengigkeit erhalten bleiben.
#
# Loesung: Wir ersetzen diff(a,t) -> A1, diff(b,t) -> B1, ... und differenzieren
# dann nach A1 etc. Sympy erlaubt das, wenn wir die Funktion durch ein
# Multi-Index-Symbol mit Ableitungsstruktur ersetzen. Das geht NICHT direkt.
#
# Daher: wir gehen den ganzlichen Weg ueber die explizite K-Formel (Gauss-Codazzi),
# die wir hier separat implementieren.
print("Wechsle zu Gauss-Codazzi-Weg.", flush=True)

# --- Gauss-Codazzi -----------------------------------------------------------
# 3-Metrik h = diag(e^{2a}, e^{2b}, e^{2c}) auf (theta,x,y)
# Extrinsic curvature: K_ij = (1/(2N)) [ d_t h_ij - (L_{Nth dtheta} h)_ij ]
# (N_i = (Nth, 0, 0), N^i kontravariant)
# (L_X h)_ij = X^k d_k h_ij + h_kj d_i X^k + h_ik d_j X^k
hth = sp.exp(2*a); hxx = sp.exp(2*b); hyy = sp.exp(2*c)
h = sp.diag(hth, hxx, hyy)
hi = h.inv()
sp3 = sp.Symbol  # dummy

def d(f, var):
    return sp.diff(f, var)

# h_ab Zeitableitungen
h_dot = {
    (0, 0): 2*hth*d(a, t),
    (1, 1): 2*hxx*d(b, t),
    (2, 2): 2*hyy*d(c, t),
}
# Lie-Ableitung entlang X = Nth d/dtheta (nur X-Komponente in theta-Richtung = Index 0 der 3-Metrik)
# (L_X h)_00 = Nth h'_00 + 2 h_00 Nth'
# (L_X h)_11 = Nth h'_11  (h_11 haengt nicht von theta ueber X? doch: h'_11 = d(b,t?)...
#   ACHTUNG: h_11 = e^{2b(theta,x?)}... b ist Funktion von (t,theta): h'_11 = 2 e^{2b} b'
# (L_X h)_ij = Nth d_theta h_ij + h_0j d_i Nth + h_i0 d_j Nth
def Lx(i, j):
    base = Nth*sp.diff(h[i, j], th)
    t1 = h[0, j]*sp.diff(Nth, coords[i]) if i < 3 else 0
    t2 = h[i, 0]*sp.diff(Nth, coords[j]) if j < 3 else 0
    # coords[i]: 0->t, 1->theta, 2->x, 3->y; fuer 3-Metrik Indizes 0,1,2 = theta,x,y
    # h[i,j] mit i,j in {0,1,2} correspondenz: 0->theta (coords 1), 1->x (coords 2), 2->y (coords 3)
    return base + t1 + t2

# Korrektere Implementierung mit Koordinaten-Zuordnung theta->1, x->2, y->3
def Lie(i, j):
    ci = {0: th, 1: coords[2], 2: coords[3]}[i]
    cj = {0: th, 1: coords[2], 2: coords[3]}[j]
    cx = {0: th, 1: coords[2], 2: coords[3]}
    base = Nth*sp.diff(h[i, j], cx[i] if False else {0: th, 1: coords[2], 2: coords[3]}[0])
    # X hat nur theta-Komponente:
    base = Nth*sp.diff(h[i, j], th)
    t1 = 0
    t2 = 0
    if i == 0:
        t1 = h[0, j]*sp.diff(Nth, th)
    elif i == 1:
        t1 = 0
    else:
        t1 = 0
    # h_{k j} d_i X^k: X^theta = Nth, andere 0; also nur i-Komponente zaehlt wenn k=0
    # (L_X h)_{ij} = X^k d_k h_ij + h_{kj} d_i X^k + h_{ik} d_j X^k
    # X^k d_k h_ij = Nth d_theta h_ij
    # h_{kj} d_i X^k = h_{0j} d_i X^theta = h_{0j} * (d_i Nth) ; d_i X^theta = d_i Nth nur wenn i=theta? Nein:
    #   d_i X^theta ist die Ableitung von Nth nach der i-Richtung: i=theta -> Nth', i=x,y -> 0
    # ABER: X^theta ist als Funktion nur von (t,theta) abhaengig; d_x Nth = 0, d_y Nth = 0.
    return sp.expand(base + t1 + t2)

K = sp.zeros(3, 3)
for i in range(3):
    for j in range(3):
        K[i, j] = sp.expand((sp.diff(h[i, j], t) - Lie(i, j))/(2*N))

Kup = hi*K*hi
Ktr = (Kup.trace())
K2 = sp.expand((Kup*K).trace())

# 3-Ricci-Skalar fuer diagonale Metrik h = diag(e^{2a}, e^{2b}, e^{2c}) auf (theta,x,y)
# Formel: R = (2/(h1 h2 h3)) * [ ... ] ; wir rechnen mit der allgemeinen Diagonal-Formel
# oder direkt ueber Christoffel der 3-Metrik. Machen wir direkt (klein).
h3 = sp.diag(h[0, 0], h[1, 1], h[2, 2])
c3 = {0: th, 1: coords[2], 2: coords[3]}
hi3 = h3.inv()
Ch3 = [[[sp.Integer(0)]*3 for _ in range(3)] for _ in range(3)]
for al in range(3):
    for be in range(3):
        for ga in range(3):
            s = sp.Integer(0)
            for de in range(3):
                s += hi3[al, de]*(sp.diff(h3[de, ga], c3[be]) + sp.diff(h3[de, be], c3[ga])
                                  - sp.diff(h3[be, ga], c3[de]))
            Ch3[al][be][ga] = sp.expand(s/2)
R3 = sp.Integer(0)
for be in range(3):
    for de in range(3):
        for ci in range(3):
            term = sp.diff(Ch3[ci][de][be], c3[ci]) - sp.diff(Ch3[ci][be][ci], c3[de])
            for ei in range(3):
                term += Ch3[ci][ci][ei]*Ch3[ei][de][be] - Ch3[ci][de][ei]*Ch3[ei][be][ci]
            R3 += hi3[be, de]*term
R3 = sp.expand(sp.simplify(R3))
print("R3 Knoten:", R3.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

sqrt_h = sp.sqrt(sp.expand(h3.det()))
print("sqrt(h) =", sp.simplify(sqrt_h), flush=True)

# Gravitations-Hamilton-Dichte (vorlegendre): Lgrav_H = sqrt(h) N /(2 kappa) [R3 + K2 - Ktr^2]
# (Vorzeichen: mit (+--) Signatur und K_ij = (1/2N)(h_dot - Lie) ist
#  sqrt(-g) R = sqrt(h) N [R3 + K^2_ij K^... - K^2] + Randterm; hier direkt genommen.)
LgH = sp.expand(sqrt_h*N/(2*kappa)*(R3 + K2 - Ktr**2))
print("LgH Knoten:", LgH.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

# Impulse aus LgH (kinetischer Teil) + Materie
# Materie: Lmat_H = sqrt(h) N [ -(1/2) h^{tt}-Anteil ... ] - wir rechnen direkt:
# kin = g^{tt} Phit^2 + 2 g^{ttheta} Phit Phit' + g^{thth} Phip^2
# g^{tt} = -1/N^2 ; g^{ttheta} = Nth/N^2 ; g^{thth} = e^{-2a}
kinH = sp.expand(-sp.Rational(1, 2)*(1/N**2)*sp.diff(Phi, t)**2
                 + (Nth/N**2)*sp.diff(Phi, t)*sp.diff(Phi, th)
                 - sp.Rational(1, 2)*sp.exp(-2*a)*sp.diff(Phi, th)**2)
LmH = sp.expand(sqrt_h*kinH)
Vsym = sp.Symbol("Vphi")
LmH = sp.expand(LmH - sqrt_h*Vsym)

LH = sp.expand(LgH + LmH)
print("LH Knoten:", LH.count_ops(), "Zeit:", round(time.time()-t0, 1), flush=True)

# Impulse
Phit = sp.diff(Phi, t)
Phip = sp.diff(Phi, th)
adot = sp.diff(a, t); bdot = sp.diff(b, t); cdot = sp.diff(c, t)

Pa = sp.expand(sp.diff(LH, adot))
Pb = sp.expand(sp.diff(LH, bdot))
Pc = sp.expand(sp.diff(LH, cdot))
pPhi = sp.expand(sp.diff(LH, Phit))
print("Pa =", sp.factor(sp.simplify(Pa)), flush=True)
print("Pb =", sp.factor(sp.simplify(Pb)), flush=True)
print("Pc =", sp.factor(sp.simplify(Pc)), flush=True)
print("pPhi =", sp.factor(sp.simplify(pPhi)), flush=True)
print("Zeit:", round(time.time()-t0, 1), flush=True)

# Legendre: H = Pa*adot + Pb*bdot + Pc*cdot + pPhi*Phit - LH, expressed via momenta.
# Die Beziehung ist diagonal: Pa = f_a * adot etc. (pruefe Kreuzterme)
cross1 = sp.simplify(sp.diff(Pa, bdot))
cross2 = sp.simplify(sp.diff(Pa, cdot))
cross3 = sp.simplify(sp.diff(Pa, Phit))
print("Kreuzterme dPa/d(bdot), dPa/d(cdot), dPa/d(Phit):", cross1, cross2, cross3, flush=True)

# Inversion: adot = Pa / (dPa/dadot)
d2Paaa = sp.simplify(sp.diff(Pa, adot))
adot_sol = sp.solve(sp.Eq(Pa, Pa.subs(adot, sp.Symbol("x"))), sp.Symbol("x"))
print("adot aus Pa:", adot_sol, flush=True)

H = sp.expand(Pa*adot + Pb*bdot + Pc*cdot + pPhi*Phit - LH)
print("H vor Substitution Knoten:", H.count_ops(), flush=True)

# Substituieren
if adot_sol:
    Hsol = H.subs(adot, adot_sol[0])
    # aehnlich fuer b, c, Phi
    Pb_sol = sp.solve(sp.Eq(Pb.subs(bdot, sp.Symbol("y")), Pb.subs(bdot, sp.Symbol("y"))), sp.Symbol("y"))
print("Zeit:", round(time.time()-t0, 1), flush=True)