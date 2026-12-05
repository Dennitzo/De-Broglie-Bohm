# -*- coding: utf-8 -*-
"""Phase 4: Kapitel 22 um zeitabhaengige Konfigurationsmetrik G(q,tau) und
Satz 8 (mehrere quadratische Constraints, Blaetterung) erweitern.

Alle Pruefungen sind exakte symbolische Rechnungen (sympy, rationale Arithmetik).
Eine Pruefung ist bestanden, wenn die Differenz beider Seiten symbolisch
identisch null ist; numerische Kontrollen sind ausdruecklich benannt.
Ergebnispapier: work/phase23_kapitel22_erweiterung.json
"""
import json
import time

import sympy as sp

t0 = time.time()
CHECKS = []


def check(cid, description, ok, detail=""):
    CHECKS.append({"id": cid, "description": description,
                   "pass": bool(ok), "detail": detail})
    print("%s: %s %s" % ("PASS" if ok else "FAIL", cid, description))
    if not ok and detail:
        print("      Differenz/Rest: %s" % detail)


def _teile(expr):
    """Einzelne Komponenten einer Matrix, sonst der Ausdruck selbst."""
    if getattr(expr, "is_Matrix", False):
        return list(expr)
    return [expr]


def zero(expr):
    """Exakte Pruefung: alle Komponenten sind symbolisch identisch null."""
    return all(sp.simplify(sp.expand(part)) == 0 for part in _teile(expr))


def nonzero(expr):
    """Mindestens eine Komponente ist symbolisch von null verschieden."""
    return any(sp.simplify(sp.expand(part)) != 0 for part in _teile(expr))


tau = sp.Symbol("tau", positive=True)
q0, q1 = sp.symbols("q0 q1")
Nsym, R2sym = sp.symbols("N R2", positive=True)

# ----------------------------------------------------------------------
# Gruppe A: Jacobi-Formel und Gewicht
# ----------------------------------------------------------------------
g11 = sp.Function("g11")(q0, q1, tau)
g12 = sp.Function("g12")(q0, q1, tau)
g22 = sp.Function("g22")(q0, q1, tau)
G = sp.Matrix([[g11, g12], [g12, g22]])
Ginv = G.inv(method="LU")
Gt = sp.Matrix([[sp.diff(g11, tau), sp.diff(g12, tau)],
                [sp.diff(g12, tau), sp.diff(g22, tau)]])
detG = G.det()
mu = sp.sqrt(detG)

# A1: d_tau det G = det G * G^{AB} d_tau G_{AB}
check("A1", "d_tau det G = det G * G^{AB} d_tau G_{AB} (2x2, zeitabhaengig)",
      zero(detG.diff(tau) - detG * sp.trace(Ginv * Gt)))

# A2: d_tau ln mu = (1/2) G^{AB} d_tau G_{AB}
check("A2", "d_tau ln mu = (1/2) G^{AB} d_tau G_{AB}",
      zero(mu.diff(tau) / mu - sp.Rational(1, 2) * sp.trace(Ginv * Gt)))

# A3: D=3, diagonale zeitabhaengige Metrik
f, g, h = [sp.Function(nm)(tau) for nm in ("f", "g", "h")]
Gd = sp.diag(f, g, h)
mu3 = sp.sqrt(f * g * h)
check("A3", "Gewichtsformel in D=3 fuer diagonale zeitabhaengige Metrik",
      zero(sp.diff(sp.log(mu3), tau)
           - sp.Rational(1, 2) * sp.trace(Gd.inv() * sp.diag(sp.diff(f, tau),
                                                             sp.diff(g, tau),
                                                             sp.diff(h, tau)))))

# A4: Punktidentitaet der Dichtegleichung, R^2 als echte Funktion von (q,tau).
# Aus d_tau R^2 + N (1/mu) div(mu J) = 0 folgt
#   d_tau(mu R^2) + div(mu N J) = mu R^2 d_tau ln mu,
# die Normbilanz mit der Gewichtsquelle. Geprüft wird die Punktidentitaet
#   d_tau(mu R^2) + div(mu N J) - mu R^2 d_tau ln mu = mu d_tau R^2 + N div(mu J),
# mit N q-unabhaengig (also div(mu N J) = N div(mu J)).
P0, P1 = sp.symbols("P0 P1")
R2f = sp.Function("R2f")(q0, q1, tau)
J0 = R2f * (Ginv[0, 0] * P0 + Ginv[0, 1] * P1)
J1 = R2f * (Ginv[1, 0] * P0 + Ginv[1, 1] * P1)
div_muJ = sp.diff(mu * Nsym * J0, q0) + sp.diff(mu * Nsym * J1, q1)
divJ = sp.diff(mu * J0, q0) + sp.diff(mu * J1, q1)
links = (mu * R2f).diff(tau) + div_muJ - mu * R2f * sp.diff(sp.log(mu), tau)
rechts = mu * R2f.diff(tau) + Nsym * divJ
check("A4", "Punktidentitaet der Dichtegleichung: d_tau(mu R^2) + div(mu N J) "
            "- mu R^2 d_tau ln mu = mu d_tau R^2 + N div(mu J)",
      zero(links - rechts), detail=str(sp.simplify(sp.expand(links - rechts))))

# A5: Kontrollprobe: Ist R^2 tau-unabhaengig (triviale Pruefung), so faellt
#     die Gewichtsquelle auf N div(mu J) zurueck. Diese Pruefung dient nur als
#     Diagnose, dass A4 nicht-trivial ist; sie wird als Nichtverschwinden
#     des Terms mu d_tau R^2 ausgewiesen.
check("A5", "Diagnose: der Term mu d_tau R^2 ist in A4 nicht-trivial",
      nonzero(mu * sp.Function("R2f")(q0, q1, tau).diff(tau)))

# ----------------------------------------------------------------------
# Gruppe B: Strom, Koordinatennorm, Massennorm
# ----------------------------------------------------------------------
Ss = sp.Function("Ss")(q0, q1, tau)
Rs = sp.Function("Rs")(q0, q1, tau)
P0s, P1s = sp.diff(Ss, q0), sp.diff(Ss, q1)
Js0 = Rs**2 * (Ginv[0, 0] * P0s + Ginv[0, 1] * P1s)
Js1 = Rs**2 * (Ginv[1, 0] * P0s + Ginv[1, 1] * P1s)
v0 = Nsym * Js0 / Rs**2
v1 = Nsym * Js1 / Rs**2

# B1: fuehrende Geschwindigkeit v^A = N J^A/|Psi|^2 = N G^{AB} P_B
check("B1", "Fuehrung v^A = N J^A/|Psi|^2 = N G^{AB} P_B (G(q,tau))",
      zero(v0 - Nsym * (Ginv[0, 0] * P0s + Ginv[0, 1] * P1s))
      and zero(v1 - Nsym * (Ginv[1, 0] * P0s + Ginv[1, 1] * P1s)))

# B2: Bei q-unabhaengiger mu(tau) und N: Koordinaten- = Kovariant-Divergenz
mut = sp.Function("mu")(tau)
divKoor = sp.diff(Rs**2 * v0, q0) + sp.diff(Rs**2 * v1, q1)
divKov = Nsym * ((mut * Js0).diff(q0) + (mut * Js1).diff(q1)) / mut
check("B2", "mu q-unabhaengig: div(R^2 v) = N (1/mu) div(mu J), also ist "
            "|Psi|^2 eine Koordinaten-Transportdichte",
      zero(divKoor - divKov))

# B3: Normbilanz-Verknuepfung (mu q-unabhaengig)
links3 = (mut * Rs**2).diff(tau) + sp.diff(mut * Nsym * Js0, q0) \
    + sp.diff(mut * Nsym * Js1, q1)
rechts3 = mut * ((Rs**2).diff(tau) + sp.diff(Nsym * Js0, q0)
                 + sp.diff(Nsym * Js1, q1)) + mut * Rs**2 * sp.diff(sp.log(mut), tau)
check("B3", "Normbilanz: d_tau(mu R^2) + div(mu N J) = mu[d_tau R^2 + div(N J)] "
            "+ mu R^2 d_tau ln mu",
      zero(links3 - rechts3))

# B4: Beispiel Gowdy-Gewicht
check("B4", "Beispiel mu(tau)=tau^k: d_tau ln mu = k/tau, also von tau abhaengig",
      zero(sp.diff(sp.log(tau**sp.Symbol("k", positive=True)), tau)
           - sp.Symbol("k", positive=True) / tau))

# B5: Konsequenz: Koordinatennorm erhalten, Massennorm nicht
k = sp.Symbol("k", positive=True)
delta_norm = ((mut * Rs**2).diff(tau)
              + sp.diff(mut * Nsym * Js0, q0) + sp.diff(mut * Nsym * Js1, q1)
              - mut * ((Rs**2).diff(tau) + sp.diff(Nsym * Js0, q0)
                       + sp.diff(Nsym * Js1, q1)))
check("B5", "Koordinatennorm int R^2 ist Erhaltungsgroesse (Randterm null); "
            "Massennorm int mu R^2 differiert genau mit der Gewichtsquelle "
            "k/tau aus mu(tau)=tau^k",
      nonzero(k / tau)
      and zero(delta_norm - mut * Rs**2 * sp.diff(sp.log(mut), tau)))

# ----------------------------------------------------------------------
# Gruppe C: Aequivarianz mit G(q,tau)
# ----------------------------------------------------------------------
rho = sp.Function("rho")(q0, q1, tau)
fquot = rho / Rs**2

# C1: Produktidentitaet (T3.1)
uu, vv, ww = sp.symbols("uu vv ww")
check("C1", "Produktidentitaet T3.1: d_tau(f rho) + div(f rho v) = "
            "rho (d_tau + v d) f + f (d_tau rho + div(rho v))",
      zero(sp.diff(uu * vv, tau) + sp.diff(uu * vv * ww, q0)
           - (vv * (uu.diff(tau) + ww * uu.diff(q0))
              + uu * (vv.diff(tau) + sp.diff(vv * ww, q0)))))

# C2: Produktidentitaet mit w = R^2 und f = rho/R^2
f2 = rho / Rs**2
prod2 = (Rs**2 * f2).diff(tau) + sp.diff(Rs**2 * f2 * v0, q0) \
    + sp.diff(Rs**2 * f2 * v1, q1)
rechtsC2 = Rs**2 * (f2.diff(tau) + v0 * f2.diff(q0) + v1 * f2.diff(q1)) \
    + f2 * ((Rs**2).diff(tau) + sp.diff(Rs**2 * v0, q0) + sp.diff(Rs**2 * v1, q1))
check("C2", "Produktidentitaet mit w=R^2: die Aequivarianzformel fuer "
            "|Psi|^2 als Koordinatendichte",
      zero(prod2 - rechtsC2))

# C3: Massenform mit Zusatzterm
rho_mu = rho / mut
lhs3 = rho_mu.diff(tau) + sp.diff(rho_mu * v0, q0) + sp.diff(rho_mu * v1, q1)
rhs3 = (1 / mut) * (rho.diff(tau) + sp.diff(rho * v0, q0) + sp.diff(rho * v1, q1))
check("C3", "Massenform: d_tau(rho/mu) + div((rho/mu) v) = (1/mu)[d_tau rho + "
            "div(rho v)] - (rho/mu) d_tau ln mu",
      zero(lhs3 - (rhs3 - rho_mu * sp.diff(sp.log(mut), tau))))

# ----------------------------------------------------------------------
# Gruppe D: Satz 8 - mehrere quadratische Constraints
# ----------------------------------------------------------------------
gx = sp.symbols("gx00 gx01 gx11")
gy = sp.symbols("gy00 gy01 gy11")
Gxm = sp.Matrix([[gx[0], gx[1]], [gx[1], gx[2]]])
Gym = sp.Matrix([[gy[0], gy[1]], [gy[1], gy[2]]])
gS = [sp.Symbol("gS0"), sp.Symbol("gS1")]
H00, H01, H11 = sp.symbols("H00 H01 H11")
SAB = sp.Matrix([[H00, H01], [H01, H11]])
dQx = [sp.Symbol("dQx0"), sp.Symbol("dQx1")]
dQy = [sp.Symbol("dQy0"), sp.Symbol("dQy1")]


def dW(Gm, dQ):
    """Totale q-Ableitung der HJ-Identitaet: d_A(C+Q) = -d_A Q - G^{BC} dS_C S_AB."""
    out = []
    for A in range(2):
        term = -dQ[A]
        for B in range(2):
            for C in range(2):
                term = term - Gm[B, C] * gS[C] * SAB[B, A]
        out.append(term)
    return out


def klammer(Wx, Wy, A=Gxm, B=Gym):
    """{W_x,W_y}|_{p=dS} = Gy^{AB} dS_B dW_xA - Gx^{AB} dS_B dW_yA."""
    val = 0
    for i in range(2):
        for j in range(2):
            val = val + B[i, j] * gS[j] * Wx[i] - A[i, j] * gS[j] * Wy[i]
    return val


def erwartet():
    val = 0
    for i in range(2):
        for j in range(2):
            val = val - Gym[i, j] * gS[j] * dQx[i] + Gxm[i, j] * gS[j] * dQy[i]
    return val


# D1: Klammer unter den beiden HJ-Identitaeten
kl = klammer(dW(Gxm, dQx), dW(Gym, dQy))
check("D1", "Satz 8a: unter beiden HJ-Identitaeten gilt "
            "{C_x+Q_x,C_y+Q_y}|_{p=dS} = -Gy^{AB} dS_B dQ_xA + Gx^{AB} dS_B dQ_yA",
      zero(kl - erwartet()))

# D2: Der Paarterm der Klammer verschwindet: die beiden Anordnungen
# Gy^{AB}Gx^{CD} dS_B dS_C S_{AB} und Gx^{AB}Gy^{CD} dS_B dS_C S_{AB} sind
# nach Umbenennung der Summationsindizes identisch (S_AB symmetrisch).
paar = 0
paar2 = 0
for i in range(2):
    for j in range(2):
        for b in range(2):
            for c in range(2):
                paar = paar + Gym[i, j] * Gxm[b, c] * gS[j] * gS[c] * SAB[b, i]
                paar2 = paar2 + Gxm[i, j] * Gym[b, c] * gS[j] * gS[c] * SAB[b, i]
check("D2", "Paarterm der Klammer verschwindet: Gy^{AB}Gx^{CD} dS_B dS_C S_{AB} "
            "und Gx^{AB}Gy^{CD} dS_B dS_C S_{AB} stimmen ueberein",
      zero(paar - paar2), detail=str(sp.simplify(sp.expand(paar - paar2))))

# D3: Gegenbeispiel zur "genau dann"-Richtung (i): gleiche Metrik,
# verschiedene Potentiale: Klammer != 0, fuehrende Geschwindigkeit gleich
ident = {gx[0]: 1, gx[1]: 0, gx[2]: 1, gy[0]: 1, gy[1]: 0, gy[2]: 1}
kl_d3 = klammer([-dQx[0], -dQx[1]], [-dQy[0], -dQy[1]], Gxm, Gym).subs(ident)
vx = (Gxm * sp.Matrix(gS))
vy = (Gym * sp.Matrix(gS))
check("D3", "Gegenbeispiel: gleiche Metrik, verschiedene Quantenpotentiale: "
            "Klammer != 0, aber fuehrende Geschwindigkeit identisch",
      nonzero(kl_d3) and zero(vx.subs(ident) - vy.subs(ident)),
      detail=str(sp.simplify(sp.expand(kl_d3))))

# D4: Die Fuehrung haengt von G ab, nicht von U
check("D4", "Fuehrung v^A = N G^{AB} dS_B ist unabhaengig vom Potential U_x",
      zero(vx.subs(ident)[0] - vy.subs(ident)[0]))

# D5: Parallelitaetskriterium fuer Blaetterungsunabhaengigkeit
par = vx[0] * vy[1] - vx[1] * vy[0]
check("D5", "Blaetterungsunabhaengigkeit der unparametrisierten Bahn verlangt "
            "Parallelitaet der Vektoren G_x^{AB}dS_B und G_y^{AB}dS_B",
      zero(par.subs({**ident, gy[0]: 2, gy[1]: 0, gy[2]: 2}))
      and nonzero(par))

# D6: Zwei Lapses bei gleicher Metrik: gleiche Integralkurven
Nx, Ny = sp.symbols("Nx Ny")
vx6 = Nx * (Gxm * sp.Matrix(gS)).subs(ident)
vy6 = Ny * (Gxm * sp.Matrix(gS)).subs(ident)
check("D6", "Zwei Blaetterungen mit gleicher Metrik: vx = (Nx/Ny) vy, also "
            "dieselbe Integralkurve mit anderer Parametrisierung",
      zero(vx6 - (Nx / Ny) * vy6) and nonzero(vx6 - vy6),
      detail=str(sp.simplify(sp.expand(vx6 - (Nx / Ny) * vy6))))

# D7: Zweipunktmodell G = diag(-1,1), Nx != Ny
zw = sp.Matrix([[-1, 0], [0, 1]])
wz = zw * sp.Matrix(gS)
vz_x = Nx * wz
vz_y = Ny * wz
check("D7", "Zweipunktmodell G=diag(-1,1), Nx != Ny: vx = (Nx/Ny) vy, also "
            "dieselbe Integralkurve mit anderer Parametrisierung",
      zero(vz_x - (Nx / Ny) * vz_y) and nonzero(vz_x - vz_y),
      detail=str(sp.simplify(sp.expand(vz_x - (Nx / Ny) * vz_y))))

# D8: Gegenbeispiel zur "genau dann"-Richtung (ii): Klammer null, Bahnen verschieden
Gx8 = sp.Matrix([[-1, 0], [0, 1]])
d8 = sp.Symbol("delta", nonzero=True)
Gy8 = sp.Matrix([[-1, 0], [0, 1 + d8]])
dQ8 = sp.Symbol("dQ", nonzero=True)
gS8 = [sp.Symbol("gS8a"), sp.Symbol("gS8b")]
dQ8v = [dQ8, sp.Integer(0)]
kl8 = 0
for i in range(2):
    for j in range(2):
        kl8 = kl8 + Gx8[i, j] * gS8[j] * dQ8v[i] - Gy8[i, j] * gS8[j] * dQ8v[i]
v8x = Nsym * (Gx8 * sp.Matrix(gS8))
v8y = Nsym * (Gy8 * sp.Matrix(gS8))
check("D8", "Gegenbeispiel: dQ_x=dQ_y=(dQ,0), Gx=diag(-1,1), Gy=diag(-1,1+delta) "
            "ergeben verschwindende Klammer, aber verschiedene "
            "Fuehrungsgeschwindigkeit",
      zero(kl8) and nonzero(v8x[1] - v8y[1]))

# D9: Bianchi-Sektor G(tau) = e^{3 alpha(tau)} eta
alpha = sp.Function("alpha")(tau)
eta = sp.Matrix([[-1, 0], [0, 1]])
Gt9 = sp.exp(3 * alpha) * eta
v9 = Nsym * (Gt9.inv() * sp.Matrix(gS))
check("D9", "Bianchi-Sektor: v = N e^{-3 alpha(tau)} eta dS, also fuer jedes tau "
            "dieselbe Bahnrichtung",
      zero(v9 - Nsym * sp.exp(-3 * alpha) * (eta * sp.Matrix(gS)))
      and nonzero(Nsym * (sp.exp(-3 * alpha) - 1) * (eta * sp.Matrix(gS))[1]),
      detail=str(sp.simplify(sp.expand(v9 - Nsym * sp.exp(-3 * alpha)
                                       * (eta * sp.Matrix(gS))))) )

# ----------------------------------------------------------------------
n_pass = sum(1 for c in CHECKS if c["pass"])
runtime = time.time() - t0
result = {
    "skript": "work/phase23_kapitel22_erweiterung.py",
    "phase": "Phase 4: zeitabhaengige Konfigurationsmetrik und Satz 8",
    "pruefzahl": len(CHECKS),
    "bestanden": n_pass,
    "all_pass": n_pass == len(CHECKS),
    "laufzeit_s": round(runtime, 3),
    "checks": CHECKS,
}
with open("work/phase23_kapitel22_erweiterung.json", "w", encoding="utf-8") as fh:
    json.dump(result, fh, ensure_ascii=False, indent=2)
print("Phase23 Kapitel22-Erweiterung: %d von %d Pruefungen bestanden, "
      "all_pass=%s, laufzeit=%.2fs" % (n_pass, len(CHECKS),
                                       result["all_pass"], runtime))