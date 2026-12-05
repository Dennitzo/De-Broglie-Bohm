"""Phase 4: Quantisierung des auf den homogenen Zweig reduzierten K=1-Modells.

Ausgangspunkt ist der in Phase 3 geprüfte reduzierte Hamiltonian. Er wird
woertlich aus dem Ergebnispapier work/phase9_reduktion.json eingelesen und gegen
die lokale Fassung gerechnet, damit die Quantisierung nachweislich auf dem
geprueften Ausdruck aufsitzt.

Untersucht werden in dieser Datei:

1. Die kinetische Metrik des reduzierten Phasenraums: Determinante,
   Entartungslinie, Signatur, und die Frage, fur welche Materiemoden die
   Uhrfrequenz reell bleibt.
2. Die Operatorordnung: Laplace-Beltrami-Ordnung mit Maß, Unterschied zur
   naiven Ordnung, formale Selbstadjungiertheit als Flussidentitaet und als
   diskrete Detail-Balance-Kontrolle.
3. Kontinuitaetsgleichung, Strom, Fuehrungsregel und Hamilton-Jacobi-Form mit
   Quantenpotential.
4. Die Invarianz des Sektors, in dem das Fourierleck der Impulsconstraint
   verschwindet, und der klassische Fluss darauf.
5. Der Uhrsektor: instantane Eigenfunktionen, n-Unabhaengigkeit des Spektrums,
   Nichtexistenz einer exakten Produktloesung, Born-Oppenheimer-Kopplungen.
6. Die gefuehrte Dynamik der effektiven eindimensionalen Gleichung numerisch.

Alle Rechnungen sind exakt (sympy, rationale Koeffizienten) oder mit mpmath bei
30 Stellen; die Numerik der Wellengleichung ist Crank-Nicolson mit exakter
tridiagonaler Loesung. Ergebnis: work/phase10_quantisierung.json und
work/phase10_gefuehrt_daten.csv.
"""

import json
import math
import os
import time

import numpy as np
import sympy as sp

import mpmath as mp

mp.mp.dps = 30
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))

results = []


def check(name, ok, detail=""):
    results.append({"name": name, "pass": bool(ok), "detail": str(detail)[:400]})
    tag = "PASS  | " if ok else "FAIL  | "
    print(tag + name + (" | " + str(detail)[:130] if detail else ""), flush=True)


def step(title):
    print("\n--- %s  (%.1f s) ---" % (title, time.time() - T0), flush=True)


def MP(x):
    return mp.mpf(sp.N(x, 30))


# ---------------------------------------------------------------- Symbole
n, nc, nq, K, k0, kp = sp.symbols("n nc nq K k0 kp", real=True)
beta, m, hbar = sp.symbols("beta m hbar", positive=True)
c = sp.symbols("c", real=True)
t = sp.symbols("t", real=True)

# =========================================================== 0. Hamiltonian
step("0. Reduzierter Hamiltonian aus dem Ergebnispapier von Phase 3")

with open(os.path.join(HERE, "phase9_reduktion.json"), encoding="utf-8") as fh:
    papst = json.load(fh)

worterbuch = {"na0": n, "nc": nc, "nq": nq, "K0": K, "k0": k0, "kp": kp,
              "beta": beta, "m": m, "hbar": hbar}
H_paper = sp.parse_expr(papst["homogener_anschluss"]["H_homo"], local_dict=worterbuch)
H = (beta / 2 * sp.exp(-3 * n) * (-K ** 2 - sp.Rational(9, 2) * k0 ** 2 * nq ** 2
                                  + k0 ** 2 + 2 * kp ** 2)
     + sp.exp(n) * nq ** 2 / (4 * beta)
     + m ** 2 / (2 * beta) * sp.exp(3 * n) * (nc ** 2 + nq ** 2 / 2))

diff_H = sp.simplify(H - H_paper)
check("Hamiltonian ist wortidentisch zum Ergebnispapier von Phase 3",
      diff_H == 0, str(diff_H)[:120])

V = sp.simplify(H.subs({K: 0, k0: 0, kp: 0}))
check("Potentialanteil ist der Impuls-freie Teil",
      sp.simplify(V - (sp.exp(n) * nq ** 2 / (4 * beta)
                       + m ** 2 / (2 * beta) * sp.exp(3 * n) * (nc ** 2 + nq ** 2 / 2))) == 0)

# ================================================ 1. Kinetische Metrik
step("1. Kinetische Metrik, Determinante, Entartungslinie, Signatur")

P = [K, k0, kp]
Gcon = sp.Matrix([[sp.diff(H, P[i], P[j]) for j in range(3)] for i in range(3)])

ok_quad = True
bad = []
for i in range(3):
    for j in range(3):
        for k in range(3):
            if sp.simplify(sp.diff(H, P[i], P[j], P[k])) != 0:
                ok_quad = False
                bad.append((i, j, k))
check("Der Hamiltonian ist in allen Impulsen hoechstens quadratisch", ok_quad, bad[:4])

mixed = [sp.simplify(Gcon[0, 1]), sp.simplify(Gcon[0, 2]), sp.simplify(Gcon[1, 2])]
check("Die kinetische Metrik ist diagonal (keine gemischten Impuls Terme)",
      all(x == 0 for x in mixed), mixed)

Gnn, Gcc, Gqq = [sp.simplify(Gcon[i, i]) for i in range(3)]
check("G^{nn} = -beta e^{-3n}", sp.simplify(Gnn + beta * sp.exp(-3 * n)) == 0, Gnn)
check("G^{cc} = beta e^{-3n}(1 - 9 nq^2/2)",
      sp.simplify(Gcc - beta * sp.exp(-3 * n) * (1 - sp.Rational(9, 2) * nq ** 2)) == 0, Gcc)
check("G^{qq} = 2 beta e^{-3n}", sp.simplify(Gqq - 2 * beta * sp.exp(-3 * n)) == 0, Gqq)

det_con = sp.simplify(Gcon.det())
det_target = -2 * beta ** 3 * sp.exp(-9 * n) * (1 - sp.Rational(9, 2) * nq ** 2)
check("det G^{ij} = -2 beta^3 e^{-9n} (1 - 9 nq^2/2)",
      sp.simplify(det_con - det_target) == 0, det_con)

Gcov = Gcon.inv()
check("G_{nn} = -e^{3n}/beta", sp.simplify(Gcov[0, 0] + sp.exp(3 * n) / beta) == 0)
check("G_{cc} = e^{3n}/(beta(1 - 9nq^2/2))",
      sp.simplify(Gcov[1, 1] - sp.exp(3 * n) / (beta * (1 - sp.Rational(9, 2) * nq ** 2))) == 0)
check("G_{qq} = e^{3n}/(2 beta)", sp.simplify(Gcov[2, 2] - sp.exp(3 * n) / (2 * beta)) == 0)
check("G^{ij}G_{jk} = delta^i_k (numerisch an allgemeinen Punkten)",
      max(abs(MP(x)) for x in (Gcon * Gcov - sp.eye(3)).applyfunc(sp.simplify))
      < mp.mpf("1e-25"))

det_cov = sp.simplify(Gcov.det())
check("det G_{ij} = -e^{9n}/(2 beta^3 (1 - 9nq^2/2))",
      sp.simplify(det_cov + sp.exp(9 * n) / (2 * beta ** 3 * (1 - sp.Rational(9, 2) * nq ** 2))) == 0,
      det_cov)

los = sp.solve(sp.Eq(det_con, 0), nq)
check("Die Entartungslinie ist genau |nq| = sqrt(2)/3",
      sorted([sp.simplify(sp.nsimplify(x)) for x in los]) == sorted([sp.sqrt(2) / 3, -sp.sqrt(2) / 3]),
      los)
check("Zahlenwert der Entartungslinie |nq| = sqrt(2)/3",
      abs(abs(MP(los[0])) - mp.sqrt(2) / 3) < mp.mpf("1e-28"), mp.nstr(abs(MP(los[0])), 12))

# Signatur an allgemeinen Punkten, beta > 0
sig_innen = [(sp.sign(-beta * sp.exp(-3 * n)),
              sp.sign(beta * sp.exp(-3 * n) * (1 - sp.Rational(9, 2) * sp.Rational(1, 4))),
              sp.sign(2 * beta * sp.exp(-3 * n)))]
punkte = {
    "innen (nq=0)": {n: sp.Rational(1, 5), nq: sp.Integer(0), beta: sp.Rational(3, 2)},
    "innen (nq=2/5)": {n: sp.Rational(-1, 4), nq: sp.Rational(2, 5), beta: sp.Rational(7, 4)},
    "aussen (nq=3/5)": {n: sp.Rational(2, 7), nq: sp.Rational(3, 5), beta: sp.Rational(5, 3)},
}
zeilen = {}
for name, pt in punkte.items():
    zeilen[name] = tuple(mp.sign(MP(x.subs(pt))) for x in (Gnn, Gcc, Gqq))
check("Signatur innen (nq = 0 und nq = 2/5): (-, +, +)",
      all(zeilen[k] == (-1, 1, 1) for k in list(zeilen)[:2]),
      {k: zeilen[k] for k in list(zeilen)[:2]})
check("Signatur aussen (nq = 3/5): (-, -, +)",
      zeilen["aussen (nq=3/5)"] == (-1, -1, 1), zeilen["aussen (nq=3/5)"])
check("Vorzeichenwechsel der Determinante an der Entartungslinie",
      MP(det_con.subs({n: 0, beta: 1, nq: 0})) < 0
      and MP(det_con.subs({n: 0, beta: 1, nq: sp.Rational(3, 5)})) > 0,
      (mp.nstr(MP(det_con.subs({n: 0, beta: 1, nq: 0})), 8),
       mp.nstr(MP(det_con.subs({n: 0, beta: 1, nq: sp.Rational(3, 5)})), 8)))

# Uhrensektor: Koeffizienten von 1/2 p_c^2 und 1/2 c^2
alpha_c = Gcc
b_c = sp.simplify(sp.diff(H, nc, 2))
prod_c = sp.simplify(alpha_c * b_c)
check("a_c(n,nq) * b_c(n) = m^2 (1 - 9nq^2/2) ist unabhaengig von n",
      sp.simplify(sp.diff(prod_c, n)) == 0 and sp.simplify(prod_c - m ** 2 * (1 - sp.Rational(9, 2) * nq ** 2)) == 0,
      prod_c)
check("Die Uhrfrequenz omega_c = m sqrt(1 - 9nq^2/2) ist genau innerhalb des "
      "nicht entarteten Gebiets reell",
      sp.simplify(prod_c + det_con / (2 * beta ** 3 * sp.exp(-9 * n)) * m ** 2) == 0,
      mp.nstr(MP(sp.sqrt(prod_c.subs({n: 0, nq: 0, m: 1}))), 8))

# Materiemodus nq: a_q * b_q ist n-abhaengig
a_q = Gqq
b_q = sp.simplify(sp.diff(V, nq, 2))
prod_q = sp.simplify(a_q * b_q)
check("Der Materiemodus hat eine Geometrie-abhaengige Frequenz: d_n(a_q b_q) != 0",
      sp.simplify(sp.diff(prod_q, n)) != 0, prod_q)
check("Der Materiemodus ist zusaetzlich impulsabhaengig: d_k0 d_nq^2 H != 0",
      sp.simplify(sp.diff(sp.diff(H, nq, 2), k0)) != 0,
      sp.simplify(sp.diff(sp.diff(H, nq, 2), k0)))

# ====================================== 2. Maß, Operatorordnung, Selbstadjungiertheit
step("2. Laplace-Beltrami-Ordnung, Maß und Selbstadjungiertheit")

mu = sp.exp(sp.Rational(9, 2) * n) / (sp.sqrt(2) * beta ** sp.Rational(3, 2)
                                      * sp.sqrt(1 - sp.Rational(9, 2) * nq ** 2))
check("Maßdichte sqrt(|det G_ij|) ist korrekt",
      sp.simplify(mu ** 2 + det_cov) == 0, sp.simplify(mu ** 2 + det_cov))

psi = sp.Function("psi")(n, nc, nq)
LB = sp.simplify((1 / mu) * (sp.diff(mu * Gnn * sp.diff(psi, n), n)
                             + sp.diff(mu * Gcc * sp.diff(psi, nc), nc)
                             + sp.diff(mu * Gqq * sp.diff(psi, nq), nq)))

Delta = sp.expand(LB - (Gnn * sp.diff(psi, n, 2) + Gcc * sp.diff(psi, nc, 2)
                        + Gqq * sp.diff(psi, nq, 2)))
b_n = sp.simplify(Delta.coeff(sp.diff(psi, n)))
b_cq = sp.simplify(Delta.coeff(sp.diff(psi, nc)))
b_qq = sp.simplify(Delta.coeff(sp.diff(psi, nq)))
check("Driftterm der Ordnung: b^n = -(3/2) beta e^{-3n}",
      sp.simplify(b_n + sp.Rational(3, 2) * beta * sp.exp(-3 * n)) == 0, b_n)
check("Driftterm der Ordnung: b^c = 0", b_cq == 0, b_cq)
check("Driftterm der Ordnung: b^q = 9 beta e^{-3n} nq/(1 - 9nq^2/2)",
      sp.simplify(b_qq - 9 * beta * sp.exp(-3 * n) * nq / (1 - sp.Rational(9, 2) * nq ** 2)) == 0, b_qq)

H_naive = sp.simplify(-hbar ** 2 / 2 * (Gnn * sp.diff(psi, n, 2) + Gcc * sp.diff(psi, nc, 2)
                                        + Gqq * sp.diff(psi, nq, 2)) + V * psi)
H_LB = sp.simplify(-hbar ** 2 / 2 * LB + V * psi)
diff_ord = sp.simplify(H_naive - H_LB - hbar ** 2 / 2 * (b_n * sp.diff(psi, n) + b_qq * sp.diff(psi, nq)))
check("Operatorordnung: H_naiv - H_LB = (hbar^2/2)(b^n d_n + b^q d_q) exakt",
      diff_ord == 0, str(diff_ord)[:150])

# Formale Selbstadjungiertheit: (phi L psi - psi L phi) mu ist reine Divergenz
phi = sp.Function("phi")(n, nc, nq)
LB_phi = sp.simplify((1 / mu) * (sp.diff(mu * Gnn * sp.diff(phi, n), n)
                                 + sp.diff(mu * Gcc * sp.diff(phi, nc), nc)
                                 + sp.diff(mu * Gqq * sp.diff(phi, nq), nq)))
flux_n = mu * Gnn * (phi * sp.diff(psi, n) - psi * sp.diff(phi, n))
flux_c = mu * Gcc * (phi * sp.diff(psi, nc) - psi * sp.diff(phi, nc))
flux_q = mu * Gqq * (phi * sp.diff(psi, nq) - psi * sp.diff(phi, nq))
sa = sp.simplify((phi * LB - psi * LB_phi) * mu
                 - (sp.diff(flux_n, n) + sp.diff(flux_c, nc) + sp.diff(flux_q, nq)))
check("Formale Selbstadjungiertheit: (phi L psi - psi L phi) mu = div Flux exakt",
      sa == 0, str(sa)[:150])

# Diskrete Kontrolle der Selbstadjungiertheit: eine Zentraldifferenzen-Diskretisierung
# von G^{ii}(q) d_i^2 + b^i(q) d_i ist genau dann selbstadjungiert zum Gewebe mu_i,
# wenn mu_i G_i/h^2 + mu_i b_i/(2h) = mu_j G_j/h^2 - mu_j b_j/(2h) fuer j = i+1.
# Die Abweichung ist O(h^2); geprueft wird ihr Absolutwert und ihre Konvergenzordnung.
b_n_f = lambda x, z: -1.5 * mp.e ** (-3 * x)
b_c_f = lambda x, z: mp.mpf(0)
b_q_f = lambda x, z: 9 * mp.e ** (-3 * x) * z / (1 - mp.mpf("4.5") * z * z)
gnn_f = lambda x: -mp.e ** (-3 * x)
gcc_f = lambda x, z: mp.e ** (-3 * x) * (1 - mp.mpf("4.5") * z * z)
gqq_f = lambda x: 2 * mp.e ** (-3 * x)
mu_f = lambda x, z: mp.e ** (4.5 * x) / (mp.sqrt(2) * mp.sqrt(1 - mp.mpf("4.5") * z * z))
# Das Testgebiet muss strikt innerhalb der Entartungslinie |nq| = sqrt(2)/3 liegen.
Z_GRENZE = mp.mpf("0.35")


# Fuer die Gewichts-Symmetrie mu_i L_{ij} = mu_j L_{ji} der Zentraldifferenzen-
# Diskretisierung von G d^2 + b d mit b = (mu G)'/mu laesst sich der Defekt
# analytisch vorhersagen. Mit f = mu * G^{ii} gilt
#
#   links  = mu_i (G_i/h^2 + b_i/(2h)) = (f_i + f'_i h/2) / h^2
#   rechts = mu_j (G_j/h^2 - b_j/(2h)) = (f_j - f'_j h/2) / h^2
#
# und nach Taylorentwicklung von f_j und f'_j um Punkt i
#
#   links - rechts = f''' h/12 + f'''' h^2/24 + ...     mit Driftterm  -> O(h)
#   links - rechts = f'/h + f''/2 + ...                  ohne Driftterm -> O(1/h)
#
# Allgemein steht fuer die k-te Ableitung der Koeffizient (k-2)/(2 k!). Halbiert
# man h, muss der Defekt mit Driftterm auf die Haelfte fallen (Ordnung p = +1) und
# ohne Driftterm muss er sich verdoppeln (p = -1) fuer p = log2(d(h)/d(h/2)).
#
# Gemessen wird an festgehaltenen Ankern, nicht am Maximum ueber ein Gitter, das
# sich mit h aendert: sonst tragen beim Halbieren andere Punkte bei, und die
# Maßdichte wächst nahe der Entartungslinie |nq| = sqrt(2)/3 stark an. Wegen
# dieses Abstands braucht die q-Richtung feinere Stufen als die n-Richtung; die
# vollständige Reihe steht in work/phase10_probe_reihe.py.
X_ANKER = mp.mpf("0.1")
Z_ANKER = mp.mpf("0.2")


def G_von(achse, x, z):
    return {"n": gnn_f(x), "c": gcc_f(x, z), "q": gqq_f(x)}[achse]


def b_von(achse, x, z):
    return {"n": b_n_f(x, z), "c": b_c_f(x, z), "q": b_q_f(x, z)}[achse]


def anker_punkt(achse, t):
    """Punkt mit Achsenkoordinate t, die anderen Koordinaten fest und innen."""
    if achse == "n":
        return t, Z_ANKER
    if achse == "c":
        return X_ANKER, mp.mpf("0")
    return X_ANKER, t


def f_entlang(achse, t):
    """f = mu * G^{ii} entlang der gewaehlten Achse durch den Ankerpunkt."""
    x, z = anker_punkt(achse, t)
    return mu_f(x, z) * G_von(achse, x, z)


def balancen(achse, anker, h, mit_drift):
    """Betrags der Balance-Abweichung mu_i L_ij - mu_j L_ji beim Abstand h."""
    x0, z0 = anker_punkt(achse, anker)
    x1, z1 = anker_punkt(achse, anker + h)
    li = mu_f(x0, z0) * G_von(achse, x0, z0) / h ** 2
    lj = mu_f(x1, z1) * G_von(achse, x1, z1) / h ** 2
    if mit_drift:
        li = li + mu_f(x0, z0) * b_von(achse, x0, z0) / (2 * h)
        lj = lj - mu_f(x1, z1) * b_von(achse, x1, z1) / (2 * h)
    return abs(li - lj)


H0_BAL, STUFEN = mp.mpf("0.2"), 6
befunde = {}
for achse, anker in (("n", X_ANKER), ("c", X_ANKER), ("q", Z_ANKER)):
    hs = [H0_BAL / 2 ** k for k in range(STUFEN + 1)]
    d = [balancen(achse, anker, hh, True) for hh in hs]
    e = [balancen(achse, anker, hh, False) for hh in hs]
    if d[0] == 0 and e[0] == 0:
        # In Richtung c haengen weder G^{cc} noch die Maßdichte von nc ab, und
        # b^c = 0: die Balance ist hier identisch erfuellt, nicht nur asymptotisch.
        befunde[achse] = {"defekt": "exakt 0 fuer jede Gitterweite",
                          "bemerkung": "Balance identisch erfuellt, weil f = mu G^{cc} "
                                       "in nc konstant ist"}
        check("Diskrete Selbstadjungiertheit in Richtung %s: Defekt exakt null, weil "
              "weder G^cc noch die Maßdichte von nc abhaengen" % achse, True,
              "Defekt mit und ohne Driftterm exakt 0 fuer alle %d Gitterweiten von "
              "%s bis %s" % (len(hs), mp.nstr(hs[0], 3), mp.nstr(hs[-1], 4)))
        continue
    p_mit = mp.log(d[-2] / d[-1], 2)
    p_ohne = mp.log(e[-2] / e[-1], 2)
    vor = abs(mp.diff(lambda tt: f_entlang(achse, tt), anker, 3)) * hs[-1] / 12
    rel = abs(d[-1] - vor) / vor
    befunde[achse] = {"defekt_mit_drift_h=0.2": mp.nstr(d[0], 6),
                      "defekt_mit_drift_h_min": mp.nstr(d[-1], 6),
                      "ordnung_mit_drift": mp.nstr(p_mit, 6),
                      "vorhersage_f3h_durch_12": mp.nstr(vor, 6),
                      "relativ_zur_vorhersage": mp.nstr(rel, 4),
                      "defekt_ohne_drift_h=0.2": mp.nstr(e[0], 6),
                      "defekt_ohne_drift_h_min": mp.nstr(e[-1], 6),
                      "ordnung_ohne_drift": mp.nstr(p_ohne, 6)}
    check("Diskrete Selbstadjungiertheit in Richtung %s: mit der bestimmten Ordnung "
          "faellt der Defekt wie f'''h/12, ohne Driftterm waechst er wie 1/h" % achse,
          mp.mpf("0.95") < p_mit < mp.mpf("1.15")
          and mp.mpf("-1.10") < p_ohne < mp.mpf("-0.90") and rel < mp.mpf("0.15"),
          "mit Drift: %s -> %s (Ordnung %s, Vorhersage f'''h/12 = %s, relativ %s); "
          "ohne Drift: %s -> %s (Ordnung %s)"
          % (mp.nstr(d[0], 5), mp.nstr(d[-1], 5), mp.nstr(p_mit, 4), mp.nstr(vor, 5),
             mp.nstr(rel, 3), mp.nstr(e[0], 5), mp.nstr(e[-1], 5), mp.nstr(p_ohne, 4)))

# ========================================= 3. Strom, Fuehrung, Hamilton-Jacobi
step("3. Kontinuitaetsgleichung, Strom, Fuehrungsregel, Quantenpotential")

# 3.1 Kontinuitaetsgleichung in 3D: psi und psi_bar als unabhaengige Funktionen
psiT = sp.Function("psi")(n, nc, nq, t)
psicT = sp.Function("psic")(n, nc, nq, t)


def LB3(f):
    return sp.simplify((1 / mu) * (sp.diff(mu * Gnn * sp.diff(f, n), n)
                                   + sp.diff(mu * Gcc * sp.diff(f, nc), nc)
                                   + sp.diff(mu * Gqq * sp.diff(f, nq), nq)))


Hpsi = sp.simplify(-hbar ** 2 / 2 * LB3(psiT) + V * psiT)
Hpsic = sp.simplify(-hbar ** 2 / 2 * LB3(psicT) + V * psicT)

rho = sp.simplify(mu * psicT * psiT)
cur_n = sp.simplify(hbar / (2 * sp.I) * mu * Gnn * (psicT * sp.diff(psiT, n) - psiT * sp.diff(psicT, n)))
cur_c = sp.simplify(hbar / (2 * sp.I) * mu * Gcc * (psicT * sp.diff(psiT, nc) - psiT * sp.diff(psicT, nc)))
cur_q = sp.simplify(hbar / (2 * sp.I) * mu * Gqq * (psicT * sp.diff(psiT, nq) - psiT * sp.diff(psicT, nq)))

sub_dpsi = {sp.diff(psiT, t): Hpsi / (sp.I * hbar), sp.diff(psicT, t): -Hpsic / (sp.I * hbar)}
Kont = sp.simplify(sp.diff(rho, t) + sp.diff(cur_n, n) + sp.diff(cur_c, nc) + sp.diff(cur_q, nq))
Kont = sp.expand(Kont.xreplace(sub_dpsi))
Kont = sp.simplify(sp.factor(Kont))
check("Kontinuitaetsgleichung in 3D: d_t(mu|psi|^2) + div j = 0 nach Gleichungsersatz",
      Kont == 0, str(Kont)[:200])

# 3.2 Fuehrungsregel: j/rho = G^{ii} d_i S
R3 = sp.Function("R")(n, nc, nq, t)
S3 = sp.Function("S")(n, nc, nq, t)
psiP = R3 * sp.exp(sp.I * S3 / hbar)
psiK = R3 * sp.exp(-sp.I * S3 / hbar)
fuhr = []
for Gii, var, label in ((Gnn, n, "n"), (Gcc, nc, "nc"), (Gqq, nq, "nq")):
    rhoP = sp.expand(mu * psiK * psiP)
    jP = sp.expand(hbar / (2 * sp.I) * mu * Gii
                    * (psiK * sp.diff(psiP, var) - psiP * sp.diff(psiK, var)))
    expr = sp.simplify(jP / rhoP - Gii * sp.diff(S3, var))
    fuhr.append((label, expr))
check("Fuehrungsregel in allen drei Richtungen: j^i/(mu|psi|^2) = G^{ii} d_i S",
      all(e == 0 for _, e in fuhr), {k: str(v)[:60] for k, v in fuhr})

# 3.3 Hamilton-Jacobi-Form mit Quantenpotential im invarianten Sektor nq = kp = 0
H2 = (beta / 2 * sp.exp(-3 * n) * (-K ** 2 + k0 ** 2) + m ** 2 / (2 * beta) * sp.exp(3 * n) * nc ** 2)
mu2 = sp.exp(3 * n) / beta
G2nn = -beta * sp.exp(-3 * n)
G2cc = beta * sp.exp(-3 * n)
psi2 = sp.Function("psi2")(n, c, t)
LB2 = sp.simplify((1 / mu2) * (sp.diff(mu2 * G2nn * sp.diff(psi2, n), n)
                               + sp.diff(mu2 * G2cc * sp.diff(psi2, c), c)))
check("Im invarianten Sektor 2D faellt die Laplace-Beltrami-Ordnung mit der "
      "naiven Ordnung zusammen (Driftterme null)",
      sp.simplify(LB2 - (G2nn * sp.diff(psi2, n, 2) + G2cc * sp.diff(psi2, c, 2))) == 0)

R2 = sp.Function("R2")(n, c, t)
S2 = sp.Function("S2")(n, c, t)
V2 = m ** 2 / (2 * beta) * sp.exp(3 * n) * c ** 2


def LB2op(f):
    return sp.simplify((1 / mu2) * (sp.diff(mu2 * G2nn * sp.diff(f, n), n)
                                    + sp.diff(mu2 * G2cc * sp.diff(f, c), c)))


psiP2 = R2 * sp.exp(sp.I * S2 / hbar)
ratio = sp.simplify(sp.expand((-hbar ** 2 / 2 * LB2op(psiP2) + V2 * psiP2) / psiP2))
# Real- und Imaginaerteil, ohne Kenntnis der Realitaet von R2, S2: I wie ein Symbol behandeln
ratio_g = sp.simplify(sp.expand(ratio.subs(sp.I, -sp.I)))
teil_re = sp.simplify((sp.expand(ratio) + ratio_g) / 2)
teil_im = sp.simplify((sp.expand(ratio) - ratio_g) / (2 * sp.I))
Q2 = sp.simplify(-hbar ** 2 / 2 * LB2op(R2) / R2)
kin = sp.Rational(1, 2) * (G2nn * sp.diff(S2, n) ** 2 + G2cc * sp.diff(S2, c) ** 2)
hj = sp.simplify(teil_re - (kin + V2 + Q2))
check("Hamilton-Jacobi-Form des 2D-Sektors: Realteil von (H psi)/psi ist "
      "1/2 G^{ij} d_iS d_jS + V + Q mit Q = -(hbar^2/2)(L_B R)/R",
      hj == 0, str(hj)[:200])
strom_pol = sp.simplify(-hbar / 2 * (1 / (mu2 * R2 ** 2))
                        * (sp.diff(mu2 * G2nn * R2 ** 2 * sp.diff(S2, n), n)
                           + sp.diff(mu2 * G2cc * R2 ** 2 * sp.diff(S2, c), c)))
im_check = sp.simplify(teil_im - strom_pol)
check("Imaginaerteil von (H psi)/psi ist genau die polare Kontinuitaetsform "
      "-(hbar/2)(L_B S + 2 dS.dR/R)", im_check == 0, str(im_check)[:200])

# ========================================== 4. Sektorinvarianz und klassischer Fluss
step("4. Invarianz des leckenfreien Sektors und klassischer Fluss")

dnq = sp.simplify(sp.diff(H, kp))
dkp = sp.simplify(-sp.diff(H, nq))
leck = sp.simplify(-kp * nq)
check("dnq/dt = 2 beta e^{-3n} kp verschwindet auf kp = 0",
      sp.simplify(dnq.subs({kp: 0})) == 0, dnq)
check("dkp/dt verschwindet auf {nq = 0, kp = 0}",
      sp.simplify(dkp.subs({nq: 0, kp: 0})) == 0, dkp)
check("Das Fourierleck -kp*nq verschwindet genau auf diesem Sektor",
      sp.simplify(leck.subs({nq: 0, kp: 0})) == 0 and sp.simplify(leck) != 0)
check("Der Sektor ist genau invariant: dnq/dt und dkp/dt enthalten Faktor nq bzw. kp",
      sp.simplify(dnq / kp) == sp.simplify(2 * beta * sp.exp(-3 * n))
      and sp.factor(dkp).has(nq),
      sp.factor(dkp))

# Numerischer Fluss: einmal im Sektor, einmal davon weg.
# Die Hamilton-Gleichungen werden mit expliziten analytischen Ableitungen integriert;
# diese werden zuvor an einem allgemeinen rationalen Punkt gegen die symbolischen
# Ableitungen des Hamiltonians gerechnet.
dH_sym = [sp.simplify(sp.diff(H, x)) for x in (K, k0, kp, n, nc, nq)]


def dH_expl(nn, ncc, nqq, KK, kk0, kkpp, bv, mv):
    e3 = mp.e ** (-3 * nn)
    e1 = mp.e ** nn
    e3p = mp.e ** (3 * nn)
    return [bv * e3 * (-KK),
            bv / 2 * e3 * (-9 * kk0 * nqq ** 2 + 2 * kk0),
            bv / 2 * e3 * (4 * kkpp),
            -3 * bv / 2 * e3 * (-KK ** 2 - mp.mpf("4.5") * kk0 ** 2 * nqq ** 2 + kk0 ** 2
                                + 2 * kkpp ** 2) + e1 * nqq ** 2 / (4 * bv)
            + 3 * mv ** 2 / (2 * bv) * e3p * (ncc ** 2 + nqq ** 2 / 2),
            mv ** 2 / bv * e3p * ncc,
            bv / 2 * e3 * (-9 * kk0 ** 2 * nqq) + e1 * nqq / (2 * bv)
            + mv ** 2 / (2 * bv) * e3p * nqq]


test_punkt = {n: sp.Rational(1, 7), nc: sp.Rational(-2, 9), nq: sp.Rational(1, 4),
              K: sp.Rational(3, 5), k0: sp.Rational(-2, 7), kp: sp.Rational(1, 3),
              beta: sp.Rational(13, 10), m: sp.Rational(7, 10)}
vergleich = []
for idx, name in enumerate(["K", "k0", "kp", "n", "nc", "nq"]):
    sy = MP(dH_sym[idx].subs(test_punkt))
    ex = dH_expl(MP(test_punkt[n]), MP(test_punkt[nc]), MP(test_punkt[nq]), MP(test_punkt[K]),
                 MP(test_punkt[k0]), MP(test_punkt[kp]), MP(test_punkt[beta]), MP(test_punkt[m]))[idx]
    vergleich.append((name, abs(sy - ex)))
check("Explizite Hamilton-Ableitungen stimmen mit den symbolischen ueberein", \
      max(v for _, v in vergleich) < mp.mpf("1e-25"),
      "max Abweichung = %s" % mp.nstr(max(v for _, v in vergleich), 6))


def fluss(y0, dt, schritte, bv, mv):
    def f(y):
        nn, ncc, nqq, KK, kk0, kkpp = y
        d = dH_expl(nn, ncc, nqq, KK, kk0, kkpp, bv, mv)
        return [d[0], d[1], d[2], -d[3], -d[4], -d[5]]

    y = [mp.mpf(x) for x in y0]
    spur = []
    for _ in range(schritte):
        k1 = f(y)
        k2 = f([y[i] + dt / 2 * k1[i] for i in range(6)])
        k3 = f([y[i] + dt / 2 * k2[i] for i in range(6)])
        k4 = f([y[i] + dt * k3[i] for i in range(6)])
        y = [y[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(6)]
        spur.append(list(y))
    return spur


beta_v = mp.mpf("1.3")
m_v = mp.mpf("0.7")
start_sektor = [mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf(0), mp.mpf("-0.4"), mp.mpf("0.6"), mp.mpf(0)]
start_ausserhalb = [mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf("0.05"), mp.mpf("-0.4"), mp.mpf("0.6"), mp.mpf("0.03")]


def hamilton_expl(nn, ncc, nqq, KK, kk0, kkpp, bv, mv):
    e3 = mp.e ** (-3 * nn)
    e1 = mp.e ** nn
    e3p = mp.e ** (3 * nn)
    return (bv / 2 * e3 * (-KK ** 2 - mp.mpf("4.5") * kk0 ** 2 * nqq ** 2 + kk0 ** 2 + 2 * kkpp ** 2)
            + e1 * nqq ** 2 / (4 * bv)
            + mv ** 2 / (2 * bv) * e3p * (ncc ** 2 + nqq ** 2 / 2))


_H_test = hamilton_expl(MP(test_punkt[n]), MP(test_punkt[nc]), MP(test_punkt[nq]),
                        MP(test_punkt[K]), MP(test_punkt[k0]), MP(test_punkt[kp]),
                        MP(test_punkt[beta]), MP(test_punkt[m]))
check("Expliziter Hamiltonian stimmt mit dem symbolischen am Punkt ueberein",
      abs(_H_test - MP(H.subs(test_punkt))) < mp.mpf("1e-25"),
      "Abweichung = %s" % mp.nstr(abs(_H_test - MP(H.subs(test_punkt))), 6))


def hamilton(y):
    return hamilton_expl(y[0], y[1], y[2], y[3], y[4], y[5], beta_v, m_v)


spur_s = fluss(start_sektor, mp.mpf("1e-3"), 400, beta_v, m_v)
spur_a = fluss(start_ausserhalb, mp.mpf("1e-3"), 400, beta_v, m_v)


def relativ_drift(spur, start):
    e0 = hamilton(start)
    return max(abs(hamilton(y) - e0) for y in spur) / abs(e0)


energie_drift_s = relativ_drift(spur_s, start_sektor)
energie_drift_a = relativ_drift(spur_a, start_ausserhalb)
# Die Erhaltung kann nicht auf Maschinenprecision verlangt werden: der
# Hamilton-Anteil enthaelt e^{+-3n} und e^{n}, die Ausraege betragen groessenord-
# nung 1 bis 10, und ein Runge-Kutta-Verfahren vierter Ordnung treibt die Energie
# ueber T = 0,4 mit dt = 1e-3 unvermeidbar um etwa 1e-13. Statt einer willkuerlich
# verschaeften Schwelle wird die Konvergenz geprueft: beim Halbieren von dt muss
# die Drift um den Faktor 2^4 = 16 fallen. Das ist die aussagekraeftige Kontrolle.
HALB, DRIFT_ORDNUNG = mp.mpf("5e-4"), 4
drift_s_halb = relativ_drift(fluss(start_sektor, HALB, 800, beta_v, m_v), start_sektor)
drift_a_halb = relativ_drift(fluss(start_ausserhalb, HALB, 800, beta_v, m_v), start_ausserhalb)
ordnung_s = mp.log(energie_drift_s / drift_s_halb, 2)
ordnung_a = mp.log(energie_drift_a / drift_a_halb, 2)
check("Klassischer Fluss: Hamiltonian bleibt entlang beider Trajektorien erhalten, "
      "Abweichung faellt mit der Runge-Kutta-Ordnung vier",
      max(energie_drift_s, energie_drift_a) < mp.mpf("1e-10")
      and mp.mpf("3.5") < ordnung_s < mp.mpf("4.5")
      and mp.mpf("3.5") < ordnung_a < mp.mpf("4.5"),
      "relativ Sektor = %s (beim Halbieren Ordnung %s), ausserhalb = %s (Ordnung %s)"
      % (mp.nstr(energie_drift_s, 6), mp.nstr(ordnung_s, 5),
         mp.nstr(energie_drift_a, 6), mp.nstr(ordnung_a, 5)))
end_s = spur_s[-1]
check("Sektor {nq = 0, kp = 0} bleibt unter dem Fluss exakt erhalten",
      end_s[2] == 0 and end_s[5] == 0,
      "nq(T) = %s, kp(T) = %s" % (mp.nstr(end_s[2], 6), mp.nstr(end_s[5], 6)))
leck_a = max(abs(-spur_a[i][5] * spur_a[i][2]) for i in range(len(spur_a)))
check("Ausserhalb des Sektors wächst das Leck (Beispiel nach Integrationszeit)",
      leck_a > mp.mpf("1e-4"), "max |kp*nq| = %s" % mp.nstr(leck_a, 6))

fluss_daten = {
    "parameter": {"beta": mp.nstr(beta_v, 12), "m": mp.nstr(m_v, 12)},
    "start_sektor": [mp.nstr(x, 12) for x in start_sektor],
    "end_sektor": [mp.nstr(x, 12) for x in end_s],
    "energie_drift_relativ": {"sektor": mp.nstr(energie_drift_s, 8),
                              "ausserhalb": mp.nstr(energie_drift_a, 8),
                              "sektor_dt_halb": mp.nstr(drift_s_halb, 8),
                              "ausserhalb_dt_halb": mp.nstr(drift_a_halb, 8),
                              "ordnung_beim_halbieren": {"sektor": mp.nstr(ordnung_s, 6),
                                                         "ausserhalb": mp.nstr(ordnung_a, 6)}},
    "leck_max_ausserhalb": mp.nstr(leck_a, 8),
}

# ==================================================== 5. Uhrensektor
step("5. Uhrensektor: instantanes Spektrum, keine exakte Produktloesung")

sig = sp.symbols("sigma", positive=True)
chi0 = (sp.pi * sig ** 2) ** sp.Rational(-1, 4) * sp.exp(-c ** 2 / (2 * sig ** 2))
alpha_c_n = beta * sp.exp(-3 * n)
b_c_n = m ** 2 * sp.exp(3 * n) / beta
sig_vier = sp.simplify(hbar ** 2 * alpha_c_n / b_c_n)        # sigma^4 = hbar^2 a/b
sig_quad = sp.sqrt(sig_vier)                                  # sigma^2
sig_phys = sp.sqrt(hbar * beta / m) * sp.exp(-sp.Rational(3, 2) * n)   # sigma selbst
check("Breite sigma^2 = hbar sqrt(a/b) = hbar beta e^{-3n}/m, also "
      "sigma = sqrt(hbar beta/m) e^{-3n/2}",
      sp.simplify(sig_quad - hbar * beta * sp.exp(-3 * n) / m) == 0
      and sp.simplify(sig_quad - sig_phys ** 2) == 0, sig_quad)

op_c = lambda f: sp.simplify(-hbar ** 2 / 2 * alpha_c_n * sp.diff(f, c, 2) + b_c_n / 2 * c ** 2 * f)
res0 = sp.simplify((op_c(chi0.subs(sig, sig_phys)) / chi0.subs(sig, sig_phys)
                    - hbar * m / 2).rewrite(sp.exp))
check("Instantane Grundzustandsidentitaet exakt: (T_c + V_c) chi_0 = (hbar m/2) chi_0",
      sp.simplify(res0 * sp.exp(c ** 2 * m / (hbar * beta) * sp.exp(3 * n))) == 0,
      str(sp.simplify(res0))[:160])

chi1 = (sp.pi * sig ** 2) ** sp.Rational(-1, 4) * sp.sqrt(2) * c / sig * sp.exp(-c ** 2 / (2 * sig ** 2))
res1 = sp.simplify(op_c(chi1.subs(sig, sig_phys)) / chi1.subs(sig, sig_phys) - 3 * hbar * m / 2)
check("Instantanes Niveau 1 exakt: E_1 = 3 hbar m / 2, beide n-unabhaengig",
      sp.simplify(res1 * sp.exp(c ** 2 * m / (hbar * beta) * sp.exp(3 * n))) == 0,
      str(sp.simplify(res1))[:160])

# Keine exakte Produktloesung: c^4-Term erzwingt sigma' = 0, das widerspricht der Eigenfunktion
sfun = sp.Function("sigma")(n)
Phif = sp.Function("Phi")(n)
psi_prod = sp.exp(-c ** 2 / (2 * sfun ** 2)) * Phif
H2_op = lambda f: sp.simplify(hbar ** 2 * beta / 2 * sp.exp(-3 * n) * (sp.diff(f, n, 2) - sp.diff(f, c, 2))
                              + m ** 2 / (2 * beta) * sp.exp(3 * n) * c ** 2 * f)
quot = sp.simplify(H2_op(psi_prod) / psi_prod)
polynom = sp.Poly(sp.expand(quot), c)
koeff = {k: sp.simplify(polynom.coeff_monomial(c ** k)) for k in range(0, 5)}
c4 = koeff[4]
check("Der Produktansatz erzeugt einen c^4-Term proportional (sigma'/sigma^3)^2, "
      "er verschwindet nur fuer konstante Breite",
      sp.simplify(c4 - hbar ** 2 * beta / 2 * sp.exp(-3 * n)
                  * (sp.diff(sfun, n) / sfun ** 3) ** 2) == 0 and c4 != 0,
      c4)
c2_konst = sp.simplify(koeff[2].subs(sp.diff(sfun, n), 0).subs(sp.diff(sfun, n, 2), 0))
check("Bei konstanter Breite ist der c^2-Koeffizient nicht n-unabhaengig loeschbar",
      sp.simplify(sp.diff(c2_konst, n)) != 0, sp.simplify(c2_konst))
sig_loesung = sp.solve(sp.Eq(c2_konst, 0), sfun)
check("Die loeschende Breite ist sigma = sqrt(hbar beta/m) e^{-3n/2}, also nicht "
      "konstant; aquivalent ist sigma^2 = hbar beta e^{-3n}/m",
      any(sp.simplify(sp.diff(x, n)) != 0 for x in sig_loesung)
      and sp.simplify(sig_loesung[0] ** 2 - hbar * beta * sp.exp(-3 * n) / m) == 0
      and sp.simplify(sig_loesung[0] ** 2 - sig_quad) == 0,
      [str(x) for x in sig_loesung])

# Born-Oppenheimer-Kopplungen mit der n-abhaengigen Breite
# Die instantanen Eigenfunktionen muessen die loeschende Breite sigma selbst
# verwenden, nicht sigma^2. Sonst ist die Gaußfunktion zwar normiert, sitzt aber
# auf einer Breite, die schneller als die desinstantanen Oszillators
# schwindet, und die Kopplungen B_00 und A_02 kommen falsch heraus.
sw = sig_phys
chi0n = (sp.pi * sw ** 2) ** sp.Rational(-1, 4) * sp.exp(-c ** 2 / (2 * sw ** 2))
chi1n = (sp.pi * sw ** 2) ** sp.Rational(-1, 4) * sp.sqrt(2) * c / sw * sp.exp(-c ** 2 / (2 * sw ** 2))
chi2n = (sp.pi * sw ** 2) ** sp.Rational(-1, 4) * (1 / sp.sqrt(2)) * (2 * c ** 2 / sw ** 2 - 1) * sp.exp(-c ** 2 / (2 * sw ** 2))

A00 = sp.simplify(sp.integrate(chi0n * sp.diff(chi0n, n), (c, -sp.oo, sp.oo)))
A01 = sp.simplify(sp.integrate(chi0n * sp.diff(chi1n, n), (c, -sp.oo, sp.oo)))
A02 = sp.simplify(sp.integrate(chi0n * sp.diff(chi2n, n), (c, -sp.oo, sp.oo)))
B00 = sp.simplify(sp.integrate(chi0n * sp.diff(chi0n, n, 2), (c, -sp.oo, sp.oo)))
norm0 = sp.simplify(sp.integrate(chi0n ** 2, (c, -sp.oo, sp.oo)))
orth01 = sp.simplify(sp.integrate(chi0n * chi1n, (c, -sp.oo, sp.oo)))
orth02 = sp.simplify(sp.integrate(chi0n * chi2n, (c, -sp.oo, sp.oo)))
check("Instantane Eigenfunktionen sind orthonormal (Norm 1, Kreuzterme 0)",
      norm0 == 1 and orth01 == 0 and orth02 == 0, (norm0, orth01, orth02))

# Mit u = c/sigma und omega = sigma'/sigma gilt d_n chi_0 = omega (u^2 - 1/2) chi_0.
# Daraus folgt A_00 = omega <u^2 - 1/2> = 0, und weil d_n chi_1 = omega sqrt(2) u
# (u^2 - 3/2) chi_0 ungerade in c ist, verschwindet auch A_01: die Ableitung nach n
# verbindet nur Niveaus gleicher Paritaet, weil der instantane Oszillator gerade
# in c ist. Die erste nichtverschwindende Kopplung ist A_02 = -omega/sqrt(2), und
# B_00 = -omega^2/2, sobald omega konstant ist (hier omega = -3/2).
omega_s = sp.simplify(sp.diff(sig_phys, n) / sig_phys)
check("Logarithmische Breitenableitung omega = sigma'/sigma = -3/2, n-unabhaengig",
      sp.simplify(omega_s + sp.Rational(3, 2)) == 0, omega_s)
check("Diagonale nichtadiabatische Kopplung A_00 = <chi_0|d_n chi_0> = 0",
      A00 == 0, A00)
check("Kopplung A_01 = <chi_0|d_n chi_1> verschwindet: d_n chi_1 ist ungerade in c, "
      "d_n verbindet nur Niveaus gleicher Paritaet", A01 == 0, A01)
check("Erste nichtverschwindende nichtadiabatische Kopplung ist "
      "A_02 = <chi_0|d_n chi_2> = -omega/sqrt(2) = 3 sqrt(2)/4",
      sp.simplify(A02 + omega_s / sp.sqrt(2)) == 0 and A02 != 0, A02)
check("Diagonale zweite Kopplung B_00 = <chi_0|d_n^2 chi_0> = -omega^2/2 = -9/8",
      sp.simplify(B00 + omega_s ** 2 / 2) == 0 and sp.simplify(B00 + sp.Rational(9, 8)) == 0,
      B00)

# =============================================== 6. Gefuehrte Dynamik (numerisch)
step("6. Numerik der gefuehrten effektiven eindimensionalen Gleichung")

# Projektion auf das instantane Uhr-Grundniveau liefert die effektive 1D-Gleichung
#   i hbar phi_t = A(n) phi_nn + V_eff(n) phi,
#   A(n) = (hbar^2 beta/2) e^{-3n},  V_eff(n) = A(n) B_00 + hbar m / 2,
# selbstadjungiert zum Maß e^{3n}/beta dn. Evolution: Crank-Nicolson mit exakter
# tridiagonaler Loesung in einfacher Genauigkeit.
hbar_v = 1.0
beta_n = 1.0
m_n = 0.8
B00_v = float(sp.N(-sp.Rational(9, 8), 20))
A02_v = float(sp.N(A02, 20))

def A_f(x):
    return hbar_v ** 2 * beta_n / 2 * 2.718281828459045 ** (-3 * x)


def Veff_f(x):
    return A_f(x) * B00_v + hbar_v * m_n / 2

def Veff_d(x):
    return -3 * A_f(x) * B00_v


def mu1_f(x):
    return 2.718281828459045 ** (3 * x) / beta_n


Nz = 400
nz_min, nz_max = -2.6, 1.4
hz = (nz_max - nz_min) / (Nz + 1)
grid = [nz_min + hz * (i + 1) for i in range(Nz)]
gewicht = [mu1_f(x) for x in grid]

# Voraussetzung des Lean-Beweises gewichtete_symmetrie: Produkt aus Gewicht und
# kinetischem Koeffizient ist unabhaengig vom Gitterpunkt. Dann ist die
# Dreidiagonalmatrix mit den Nachbarwerten A_i/h^2 exakt selbstadjungiert zum
# Gewicht, und der Crank-Nicolson-Schritt erhaelt die gewichtete Norm.
balance_max = max(abs(g * A_f(x) - hbar_v ** 2 / 2) for x, g in zip(grid, gewicht))
check("Gewicht e^{3n}/beta und kinetischer Koeffizient erfuellen mu*A = hbar^2/2 "
      "auf dem ganzen Gitter (Voraussetzung des Lean-Beweises)",
      balance_max < 1e-14, "max |mu_i A_i - hbar^2/2| = %.3e" % balance_max)

# Parameterfenster der Gefuehrungsdynamik. Die Fuehrungsgeschwindigkeit ist
# ndot = G^{nn} P_n = -beta e^{-3n} P_n, wird also fuer kleines n exponentiell
# gross. Ein Traegerimpuls von 4 bei n = -0.6 bedeutet ndot = -24, das Paket
# verliesse das Gitter in wenigen Zeitschritten und die klassische Vergleichs-
# integration wurde unaufloesbar. Gewaehlt ist deshalb ein Bereich, in dem die
# Bahn den Umkehrpunkt enthaelt und pro Schritt deutlich unter einer Gitterweite
# fortschreitet: bei n = 0 und P = 1,5 ist ndot = -1,5, der Umkehrpunkt liegt bei
# n = -(1/3) ln((P^2 + 9/8)/(9/8)) = -0,366, und die Ausbreitung des Pakets
# betraegt bis T = 0,6 den Faktor sqrt(1 + (A T/sigma^2)^2) = 1,8.
x_mitte, sig_start, trag_impuls = 0.0, 0.45, 1.5


def startzustand():
    psi = []
    for x in grid:
        umfang = 2.718281828459045 ** (-((x - x_mitte) ** 2) / (2 * sig_start ** 2))
        winkel = trag_impuls * (x - x_mitte)
        psi.append(umfang * complex(2.718281828459045 * 0 + math.cos(winkel), math.sin(winkel)))
    return psi


def dichte1(psi):
    return [g * abs(z) ** 2 for g, z in zip(gewicht, psi)]


def strom1(psi):
    """Dichtestrom j = mu hbar G^{nn} Im(conj(psi) d_n psi) = rho v.

    Diese Form ist an Dichteknoten regulaer, weil sie nicht durch |psi|^2 teilt:
    fuer psi = R exp(i S) ist Im(conj(psi) d_n psi) = R^2 d_n S, also
    j = mu G^{nn} hbar R^2 d_n S = rho v mit v = G^{nn} hbar d_n S.
    """
    out = [0.0] * Nz
    for i in range(1, Nz - 1):
        nabla = (psi[i + 1] - psi[i - 1]) / (2 * hz)
        out[i] = (gewicht[i] * hbar_v * (-beta_n * 2.718281828459045 ** (-3 * grid[i]))
                  * (psi[i].conjugate() * nabla).imag)
    return out


def mittleres_ndot(psi):
    """Dichtegewichteter Mittelwert der Fuehrungsgeschwindigkeit, <ndot> = sum j / sum rho."""
    rho = dichte1(psi)
    j = strom1(psi)
    masse = sum(rho)
    return sum(j) / masse if masse > 0 else 0.0


def paar_strom_mittel(psi_vor, psi_nach, zeitschritt):
    """Ueber den Schritt gemittelte Geschwindigkeit des Dichteschwerpunkts.

    Der exakte diskrete Bindungsstrom des Crank-Nicolson-Schritts ist

      P_{i,i+1} = (dt / 2 hbar) mu_i (A_i/h^2) Im(u_{i+1} conj(u_i)),  u = psi^+ + psi^- ,

    und erfuellt mu_i(|psi_i^+|^2 - |psi_i^-|^2) = P_{i,i+1} - P_{i-1,i} exakt. Mit n_i
    multipliziert und summiert teleskopiert das zu Delta(M <n>) = -h sum_i P_{i,i+1};
    -h sum P / (M dt) ist daher die ueber den Schritt gemittelte Schwerpunktsgeschwindigkeit.
    """
    u = [a + b for a, b in zip(psi_nach, psi_vor)]
    summe = 0.0
    for i in range(Nz - 1):
        summe += ((zeitschritt / (2.0 * hbar_v)) * gewicht[i] * (A_f(grid[i]) / (hz * hz))
                  * (u[i + 1] * u[i].conjugate()).imag)
    masse = sum(dichte1(psi_nach))
    return -hz * summe / (masse * zeitschritt) if masse > 0 else 0.0


def norm1(psi):
    return sum(g * abs(z) ** 2 for g, z in zip(gewicht, psi))


def thomas(lo, d, up, b):
    """Loest das tridiagonale System (d_i x_i + up_i x_{i+1} + lo_i x_{i-1} = b_i)."""
    N = len(d)
    dd = [complex(x) for x in d]
    bb = [complex(x) for x in b]
    for i in range(1, N):
        m = lo[i] / dd[i - 1]
        dd[i] -= m * up[i - 1]
        bb[i] -= m * bb[i - 1]
    x = [complex(0)] * N
    x[N - 1] = bb[N - 1] / dd[N - 1]
    for i in range(N - 2, -1, -1):
        x[i] = (bb[i] - up[i] * x[i + 1]) / dd[i]
    return x


def evolution(dt, schritte, mit_bahn=True):
    psi = startzustand()
    norm_start = norm1(psi)
    rho_start = dichte1(psi)
    masse_start = sum(rho_start)
    schwerpunkt_start = sum(x * r for x, r in zip(grid, rho_start)) / masse_start
    normen = []
    schnapp = []
    bahn = [(0.0, x_mitte)] if mit_bahn else []
    bahn_detail = [] if mit_bahn else None
    ndot_mittel = [] if mit_bahn else None
    ndot_zentriert = [] if mit_bahn else None
    schwer = [] if mit_bahn else None
    x_akt = x_mitte
    n_stop = None
    v_prev = None
    fort = None
    for s in range(schritte):
        psi_alt = list(psi)      # Zustand vor dem Schritt, fuer die Kontinuitaetspruefung
        # Richtige Ordnung des Schritts: die effektive Gleichung lautet
        #   i hbar phi_t = (A d^2 + V_eff) phi,  A = hbar^2 beta/2 e^{-3n} > 0.
        # Crank-Nicolson dazu ist
        #   (I + (i dt / 2 hbar) H) psi^{n+1} = (I - (i dt / 2 hbar) H) psi^{n}
        # mit H_ii = -2 A_i/h^2 + V_i und H_i,i+-1 = A_i/h^2. Das fruehere
        # umgekehrte Vorzeichen entspricht i hbar psi_t = -H psi und laeuft die
        # Entwicklung zeitlich rueckwaerts; gemessen daran lief der
        # Paketschwerpunkt mit -0.323, obwohl das Fuehrungsfeld +0.297 ergab
        # (work/phase10_diag_kontinuitaet.py). Der Normerhaltungssatz bleibt
        # gueltig, weil er fuer jedes reelle t gilt.
        re = []
        # Die rechte Seite muss exakt dieselbe Zeile des Operators verwenden wie die
        # Matrix der linken Seite. An den Randzeilen lautet die Matrixzeile
        # (-2 A_i/h^2 + V_i) psi_i + (A_i/h^2) psi_nachbar, also ist der
        # Geisterpunkt ausserhalb des Gitters als Null zu setzen, nicht der
        # Nachbarnterm fortzulassen. Laesst man ihn fort, ist der Schritt keine
        # Cayley-Transformierte des zum Gewicht mu selbstadjungierten Operators
        # mehr und wachst (siehe work/phase10_diag_rand.py).
        for i in range(Nz):
            links = psi[i - 1] if i > 0 else 0.0
            rechts = psi[i + 1] if i < Nz - 1 else 0.0
            lap = (links - 2 * psi[i] + rechts) / (hz * hz)
            re.append(psi[i] - 0.5j * dt / hbar_v * (A_f(grid[i]) * lap + Veff_f(grid[i]) * psi[i]))
        # linke Seite (I + i dt H / (2 hbar))
        d = [1.0 + 0.5j * dt / hbar_v * (-2 * A_f(x) / (hz * hz) + Veff_f(x)) for x in grid]
        lo = [0.0] + [0.5j * dt / hbar_v * A_f(grid[i]) / (hz * hz) for i in range(1, Nz)]
        up = [0.5j * dt / hbar_v * A_f(grid[i]) / (hz * hz) for i in range(Nz - 1)] + [0.0]
        psi = thomas(lo, d, up, re)
        zeit = (s + 1) * dt
        if s + 1 == FORT_ZEIT:
            # Zwei unmittelbar benachbarte Zustaende: nur bei einem so kleinen
            # Zeitabstand ist (rho_b - rho_a)/(tb - ta) eine brauchbare
            # Naeherung fuer die Zeitableitung der Dichte.
            fort = (s * dt, psi_alt, zeit, list(psi))
        normen.append(norm1(psi))
        if mit_bahn:
            v_now = fuehrungsfeld(psi)
            idx = min(max(int(math.floor((x_akt - grid[0]) / hz)), 0), Nz - 1)
            if v_prev is None:
                v_schritt = v_now[idx]
            else:
                v_schritt = 0.5 * (v_prev[idx] + v_now[idx])
            x_akt = x_akt + dt * v_schritt
            v_prev = v_now
            dichte_akt = dichte1(psi)
            dichte_spitze = max(dichte_akt)
            masse = sum(dichte_akt)
            schwer.append(sum(x * r for x, r in zip(grid, dichte_akt)) / masse
                           if masse > 0 else 0.0)
            ndot_mittel.append(paar_strom_mittel(psi_alt, psi, dt))
            ndot_zentriert.append(mittleres_ndot(psi))
            bahn_detail.append((zeit, x_akt, v_schritt,
                                dichte_akt[idx] / dichte_spitze if dichte_spitze > 0 else 0.0))
            if not (grid[1] < x_akt < grid[-2]):
                n_stop = zeit
                bahn.append((zeit, x_akt))
                break
            bahn.append((zeit, x_akt))
        if (s + 1) % 150 == 0:
            schnapp.append((zeit, list(psi)))
    return {"psi": psi, "norm_start": norm_start, "normen": normen, "schnapp": schnapp,
            "bahn": bahn, "bahn_detail": bahn_detail, "fort": fort, "stop": n_stop,
            "ndot_mittel": ndot_mittel, "ndot_zentriert": ndot_zentriert,
            "schwerpunkt": schwer, "schwerpunkt_start": schwerpunkt_start}


def phasengrad(psi):
    out = []
    for i in range(Nz):
        if 0 < i < Nz - 1 and abs(psi[i]) > 1e-14:
            q = ((psi[i + 1] - psi[i - 1]) / (2 * hz)) / psi[i]
            out.append(hbar_v * q.imag)
        else:
            out.append(0.0)
    return out


def fuehrungsfeld(psi):
    gs = phasengrad(psi)
    return [-beta_n * 2.718281828459045 ** (-3 * x) * g for x, g in zip(grid, gs)]


def quantenpotential(psi):
    R = [abs(z) for z in psi]
    out = []
    for i in range(Nz):
        if 0 < i < Nz - 1 and R[i] > 1e-12:
            d2 = (R[i - 1] - 2 * R[i] + R[i + 1]) / (hz * hz)
            out.append(-hbar_v ** 2 * beta_n / 2 * 2.718281828459045 ** (-3 * grid[i]) * d2 / R[i])
        else:
            out.append(0.0)
    return out


dt = 1.0e-3
FORT_ZEIT = 300
lauf = evolution(dt, 600)
psi_end = lauf["psi"]
norm_drift = max(abs(x - lauf["norm_start"]) for x in lauf["normen"]) / lauf["norm_start"]
check("Norm der numerischen Loesung bleibt erhalten (Gewicht e^{3n}/beta, Crank-Nicolson)",
      norm_drift < 1e-10, "max Drift relativ = %.3e" % norm_drift)

# ---------------------------------------------------------------------------
# Zeitdiskretisierung: spektrale Ordnungsmessung.
#
# Die fruhere Pruefung verglich zwei numerische Loesungen in der Maximaldifferenz
# ueber dem ganzen Gitter und verlangte beim Halbieren von dt ein Verhaeltnis von
# etwa vier. Diese Groesse ist fuer eine Ordnungsaussage ungeeignet. Der Operator
# A(n) d^2/dn^2 mit A = hbar^2 beta/2 e^{-3n} hat auf dem Gitter die Eigenwertspanne
# 4 A(n_min)/h^2 ~ 4,8e7. Laeuft die Wellenfront gegen kleine n, schrumpft ihre
# lokale Wellenlaenge wie sqrt(A); ist sie an der Gitterweite angelangt, ist der
# Ortsdiskretisierungsfehler O(1) und wird beim Kleinerwerden von dt nicht kleiner.
# Die Maximaldifferenz ueber das ganze Gitter misst diesen Ortsteil, nicht die
# Zeitordnung. Gemessen wird die Zeitordnung deshalb spektral.
#
# Mit u = sqrt(mu) psi geht der zum Gewicht mu selbstadjungierte Operator H in die
# symmetrische Matrix B = S H S^{-1} mit S = diag(sqrt(mu)) ueber; die Symmetrie ist
# genau die Aussage des Lean-Satzes gewichtete_symmetrie (mu_i A_i = hbar^2/2). Fuer
# B = Q Lambda Q^T und c_0 = Q^T u(0) ist die exakte Loesung
# u(T) = Q exp(-i Lambda T/hbar) c_0, und der Crank-Nicolson-Schritt wirkt in dieser
# Basis diagonal mit
#
#   gamma_j(dt) = (1 - i dt lambda_j/(2 hbar)) / (1 + i dt lambda_j/(2 hbar)).
#
# Beide Operatoren sind in derselben Basis diagonal, deshalb zerfaellt der Fehler
# exakt modeweise:
#
#   ||u_CN(T) - u(T)||^2 = sum_j |c_j|^2 |gamma_j(dt)^S - exp(-i lambda_j T/hbar)|^2,
#
# mit S = T/dt. Das liefert zugleich eine geschlossene Fehlerprognose, die mit der
# ausgefuehrten Rechnung uebereinstimmen muss, und eine Ordnungsmessung auf der durch
# |lambda| <= OMEGA, lambda dt_max <= 0,1 aufgeloesten Bande.
A_arr = np.array([A_f(x) for x in grid])
V_arr = np.array([Veff_f(x) for x in grid])
mu_arr = np.array(gewicht)
H_mat = np.zeros((Nz, Nz))
for i in range(Nz):
    H_mat[i, i] = -2.0 * A_arr[i] / (hz * hz) + V_arr[i]
    if i > 0:
        H_mat[i, i - 1] = A_arr[i] / (hz * hz)
    if i + 1 < Nz:
        H_mat[i, i + 1] = A_arr[i] / (hz * hz)
sqrt_mu = np.sqrt(mu_arr)
B_mat = H_mat * (sqrt_mu[:, None] / sqrt_mu[None, :])
sym_defekt = float(np.max(np.abs(B_mat - B_mat.T)))
neben_b = np.array([B_mat[i, i + 1] for i in range(Nz - 1)])
neben_soll = hbar_v ** 2 / (2.0 * hz * hz * np.sqrt(mu_arr[:-1] * mu_arr[1:]))
neben_rel = float(np.max(np.abs(neben_b / neben_soll - 1.0)))
check("Spektrale Darstellung: B = S H S^{-1} ist symmetrisch, Nebenwerte stimmen mit "
      "hbar^2/(2 h^2 sqrt(mu_i mu_{i+1})) (Voraussetzung des Lean-Satzes "
      "gewichtete_symmetrie)", sym_defekt < 1e-6 and neben_rel < 1e-12,
      "max |B - B^T| = %.3e, max Relativfehler der Nebenwerte = %.3e"
      % (sym_defekt, neben_rel))

lam_w, Q_mat = np.linalg.eigh(B_mat)
print("Eigenwertspanne des Operators: %.4e bis %.4e (%.1f s)"
      % (lam_w.min(), lam_w.max(), time.time() - T0), flush=True)
u_0 = sqrt_mu * np.array(startzustand(), dtype=complex)
c_0 = Q_mat.T @ u_0
T_ENDE = 600 * dt
OMEGA = 100.0
bande = np.abs(lam_w) <= OMEGA
inh_aussen = float(np.sum(np.abs(c_0[~bande]) ** 2) / np.sum(np.abs(c_0) ** 2))
print("aufgeloeste Bande |lambda| <= %.0f: %d von %d Moden, Startanteil ausserhalb "
      "= %.3e" % (OMEGA, int(np.sum(bande)), Nz, inh_aussen), flush=True)


def exakte_loesung(u_start):
    return Q_mat @ (np.exp(-1j * lam_w * T_ENDE / hbar_v) * (Q_mat.T @ u_start))


u_exakt = exakte_loesung(u_0)


def cayley_iteration(u_start, zeitschritt, schritte):
    """Crank-Nicolson als wiederholte Cayley-Transformierte der symmetrischen Matrix."""
    eps = zeitschritt / (2.0 * hbar_v)
    ein = np.eye(Nz, dtype=complex)
    cay = np.linalg.solve(ein + 1j * eps * B_mat, ein - 1j * eps * B_mat)
    unitaetsdefekt = float(np.max(np.abs(cay.conj().T @ cay - ein)))
    u = np.array(u_start, dtype=complex)
    for _ in range(schritte):
        u = cay @ u
    return u, unitaetsdefekt


def fehler_prognose(zeitschritt, maske=None):
    """Modeweise Phasenabweichung: geschlossene Fehlerformel fuer Crank-Nicolson."""
    schritte = int(round(T_ENDE / zeitschritt))
    theta = -2.0 * np.arctan(zeitschritt * lam_w / (2.0 * hbar_v))
    diff = np.abs(np.exp(1j * schritte * theta)
                  - np.exp(-1j * lam_w * T_ENDE / hbar_v)) ** 2
    if maske is None:
        return float(np.sqrt(np.sum(np.abs(c_0) ** 2 * diff)))
    return float(np.sqrt(np.sum(np.abs(c_0[maske]) ** 2 * diff[maske])))


_, unitaetsdefekt = cayley_iteration(u_0, dt, 1)
check("Cayley-Transformierte des Zeitschritts ist unitaer (Normerhaltung; Lean-Satz "
      "cn_norm_erhaltend)", unitaetsdefekt < 1e-12,
      "max |C^H C - I| = %.3e bei dt = %.1e" % (unitaetsdefekt, dt))

K_STUFEN = 6
verfeinerung = []
zustandsliste = []
for k in range(K_STUFEN):
    zeitschritt = dt / 2 ** k
    schritte = int(round(T_ENDE / zeitschritt))
    u_num, _ = cayley_iteration(u_0, zeitschritt, schritte)
    zustandsliste.append(u_num)
    d = u_num - u_exakt
    verfeinerung.append({
        "dt": zeitschritt, "schritte": schritte,
        "fehler_mu_norm": float(np.linalg.norm(d)),
        "fehler_prognose": fehler_prognose(zeitschritt),
        "fehler_bande": float(np.linalg.norm((Q_mat.T @ d)[bande])),
        "fehler_bande_prognose": fehler_prognose(zeitschritt, bande),
    })


def ordnungen(werte):
    return [math.log(werte[i] / werte[i + 1], 2) for i in range(len(werte) - 1)]


ordnung_bande = ordnungen([v["fehler_bande"] for v in verfeinerung])
check("Zeitdiskretisierung konvergiert in der spektral aufgeloesten Bande "
      "|lambda| <= %.0f (lambda dt_max <= 0,1) mit Ordnung zwei" % OMEGA,
      all(1.9 < o < 2.1 for o in ordnung_bande),
      "Bandenfehler " + ", ".join("%.3e" % v["fehler_bande"] for v in verfeinerung)
      + "; Ordnungen " + ", ".join("%.4f" % o for o in ordnung_bande))
rel_prognose = max(abs(v["fehler_mu_norm"] / v["fehler_prognose"] - 1.0)
                   for v in verfeinerung)
check("Geschlossene spektrale Fehlerformel (modeweise Phasenabweichung) beschreibt den "
      "gemessenen Fehler der zeitschrittweisen Rechnung", rel_prognose < 1e-6,
      "max relative Abweichung ueber %d Verfeinerungsstufen = %.3e"
      % (K_STUFEN, rel_prognose))

u_bandiert = Q_mat @ (c_0 * bande)
u_band_exakt = exakte_loesung(u_bandiert)
bandenlauf = []
for k in range(K_STUFEN):
    zeitschritt = dt / 2 ** k
    u_num, _ = cayley_iteration(u_bandiert, zeitschritt, int(round(T_ENDE / zeitschritt)))
    bandenlauf.append(float(np.linalg.norm(u_num - u_band_exakt)))
ordnung_bandiert = ordnungen(bandenlauf)
check("Startet die Wellenfunktion ausschliesslich in der aufgeloesten Bande, konvergiert "
      "die VOLLE mu-Norm mit Ordnung zwei (Zeitordnung ist zwei)",
      all(1.9 < o < 2.1 for o in ordnung_bandiert),
      "Fehler " + ", ".join("%.3e" % v for v in bandenlauf) + "; Ordnungen "
      + ", ".join("%.4f" % o for o in ordnung_bandiert))

beitrag_aussen = [math.sqrt(max(v["fehler_mu_norm"] ** 2 - v["fehler_bande"] ** 2, 0.0))
                  for v in verfeinerung]
max_differenzen = [float(np.max(np.abs(zustandsliste[k] / sqrt_mu
                                       - zustandsliste[-1] / sqrt_mu)))
                   for k in range(K_STUFEN - 1)]
ordnung_maxnorm = ordnungen(max_differenzen)
check("Der langsam fallende Maximaldifferenz-Anteil erklaert sich aus der "
      "hochfrequenten Startamplitude ausserhalb der Bande (Ortsaufloesung, nicht "
      "Zeitschema)", beitrag_aussen[0] / verfeinerung[0]["fehler_mu_norm"] > 0.9
      and inh_aussen < 1e-2,
      "Startanteil ausserhalb der Bande = %.3e, Anteil am Fehler bei dt = %.1e ist "
      "%.3f von %.3e; Maximaldifferenz ueber dem Gitter faellt nur mit Ordnung %s"
      % (inh_aussen, dt, beitrag_aussen[0] / verfeinerung[0]["fehler_mu_norm"],
             verfeinerung[0]["fehler_mu_norm"],
             ", ".join("%.2f" % o for o in ordnung_maxnorm)))

# Kontinuitaetsgleichung der gefuehrten Dichte numerisch pruefen. Dichte ist
# rho = mu |psi|^2 mit mu = e^{3n}/beta, Strom ist j = rho v mit dem Fuehrungsfeld
# v = G^{nn} hbar d_n xi = -beta e^{-3n} hbar d_n xi, also genau die in Abschnitt 3
# bewiesene Regel j/(mu|psi|^2) = G^{nn} d_n S. Die Zeitableitung wird aus zwei
# unmittelbar benachbarten Zustaenden gebildet und die Divergenz zentriert: mit
# dem frueheren Abstand von 1,125 Zeiteinheiten loeste die Differenz die
# Ableitung nicht mehr auf, der scheinbare Defekt war von der Groessenordnung 1.
ta, pa, tb, pb = lauf["fort"]
rho_a, rho_b = dichte1(pa), dichte1(pb)
va, vb = fuehrungsfeld(pa), fuehrungsfeld(pb)
j_a = [r * v for r, v in zip(rho_a, va)]
j_b = [r * v for r, v in zip(rho_b, vb)]
worst_k, skala = 0.0, 0.0
for i in range(6, Nz - 6):
    dtrho = (rho_b[i] - rho_a[i]) / (tb - ta)
    divj = 0.5 * ((rho_b[i + 1] * vb[i + 1] - rho_b[i - 1] * vb[i - 1])
                  + (rho_a[i + 1] * va[i + 1] - rho_a[i - 1] * va[i - 1])) / (2 * hz)
    worst_k = max(worst_k, abs(dtrho + divj))
    skala = max(skala, abs(dtrho), abs(divj))
kont_rel = worst_k / skala
# (a) Exakte diskrete Bindungsstrom-Identitaet. Fuer den Crank-Nicolson-Schritt
# mit der zum Gewicht mu selbstadjungierten Matrix H gilt lokal und EXAKT
#
#   mu_i (|psi_i^+|^2 - |psi_i^-|^2) = -( P_{i,i+1} - P_{i-1,i} ),
#   P_{i,j} = (dt/2) mu_i H_ij Im(u_j conj(u_i)),  u = psi^+ + psi^- ,
#
# weil P_{i,j} = -P_{j,i} ist (benoetigt mu_i H_ij = mu_j H_ji) und die
# Diagonale wegen reellen H_ii keine Rolle spielt. Diese Aussage haengt an keiner
# Phasen schaetzung und ist deshalb auch an Dichteknoten gueltig.
eps_c, u_akt = dt / (2.0 * hbar_v), [b + a for a, b in zip(pa, pb)]
paar_strom = [eps_c * gewicht[i] * (A_f(grid[i]) / (hz * hz))
              * (u_akt[i + 1] * u_akt[i].conjugate()).imag for i in range(Nz - 1)]
worst_b, skala_b = 0.0, 0.0
for i in range(Nz):
    links = paar_strom[i] if i < Nz - 1 else 0.0
    rechts = paar_strom[i - 1] if i > 0 else 0.0
    resid = gewicht[i] * (abs(pb[i]) ** 2 - abs(pa[i]) ** 2) - (links - rechts)
    worst_b = max(worst_b, abs(resid))
    skala_b = max(skala_b, abs(gewicht[i] * (abs(pb[i]) ** 2 - abs(pa[i]) ** 2)))
check("Exakte diskrete Bindungsstrom-Identitaet des Crank-Nicolson-Schritts "
      "(P_{i,j} = -P_{j,i} folgt aus mu_i H_ij = mu_j H_ji)",
      worst_b / skala_b < 1e-12,
      "max |mu_i d|rho|_i^2 + div P| = %.3e gegen Skala %.3e, relativ = %.3e"
      % (worst_b, skala_b, worst_b / skala_b))
# (b) Kontinuierliche Form: der Strom durch ein Teilintervall muss die Masse
# darin aendern. Integral (und damit kastenfoermig) statt punktweise, weil die
# Zentraldifferenz der Phase an Knoten unbestimmt ist.
mitte_rho = grid[max(range(Nz), key=lambda i: rho_b[i])]
worst_box, skala_box = 0.0, 0.0
box_ergebnisse = []
for breite in (0.2, 0.4, 0.8, 1.2):
    ia = max(int((mitte_rho - breite / 2 - grid[0]) / hz), 1)
    ib = min(int((mitte_rho + breite / 2 - grid[0]) / hz), Nz - 2)
    if ib - ia < 4:
        continue
    mas_a = sum(0.5 * (rho_a[k] + rho_a[k + 1]) for k in range(ia, ib)) * hz
    mas_b = sum(0.5 * (rho_b[k] + rho_b[k + 1]) for k in range(ia, ib)) * hz
    fluss_a = 0.5 * ((j_a[ib] + j_b[ib]) - (j_a[ia] + j_b[ia]))
    dif = (mas_b - mas_a) / (tb - ta) + fluss_a
    worst_box = max(worst_box, abs(dif))
    skala_box = max(skala_box, abs(fluss_a), abs((mas_b - mas_a) / (tb - ta)))
    box_ergebnisse.append((breite, mas_b, dif))
check("Kontinuitaet im integralen Sinn: d/dt der Masse eines Kastens = -[j] an den "
      "Raendern (j = rho v mit v = G^{nn} hbar d_n S)", worst_box / skala_box < 5e-2,
      "relativer Defekt ueber vier Kasten um n = %.3f: %.3e; punkteller Defekt "
      "(nur ausserhalb von Knoten sinnvoll) = %.3e" % (mitte_rho, worst_box / skala_box,
                                                       kont_rel))

# ---------------------------------------------------------------------------
# Adiabatische Gueltigkeit der Reduktion auf ein Uhrniveau.
#
# Die effektive Gleichung entsteht durch Projektion auf das instantane Grundniveau
# chi_0(c; n) des Uhr-Oszillators. Kontrolliert ist diese Projektierung, solange die
# Drehung der instantanen Basis gegen den Niveauabstand klein bleibt:
#
#   eps_ad(t) = hbar |A_02 ndot(t)| / (E_2 - E_0) = |A_02| |ndot(t)| / (2 m),
#
# mit E_0 = hbar m/2, E_2 = 5 hbar m/2, also E_2 - E_0 = 2 hbar m, und
# A_02 = <chi_0|d_n chi_2> = -omega/sqrt(2) = 3 sqrt(2)/4 aus Abschnitt 5. Fuer die
# hier gewaehlten Uhrmasse m = 0,8 verlangt eps_ad << 1 demnach
# |ndot| << 2 m / |A_02| = 1,5.
#
# Welche Geschwindigkeit einzusetzen ist, ist der eigentliche Messpunkt. Das
# punktliche Fuehrungsfeld beruht auf einer Zentraldifferenz der Phase und ist an
# Dichteknoten unbestimmt; es kann dort beliebige Werte annehmen und ist als
# Messgroesse unbrauchbar (das war die Ursache des frueheren Fehlchecks). Massgeblich
# fuer ein Wellenpaket ist der dichtegewichtete Mittelwert, und zwar in der
# knotenregularen Stromdarstellung
#
#   j = mu hbar G^{nn} Im(conj(psi) d_n psi) = rho v,     v = G^{nn} hbar d_n S,
#
# die nirgends durch |psi|^2 teilt. Ihr Mittelwert <ndot> = sum j / sum rho ist
# zugleich die Zeitableitung des Dichteschwerpunkts <n> = sum rho n / sum rho; beide
# Grossen werden unabhaengig voneinander gefuehrt und gegeneinander geprueft.
bahn = lauf["bahn"]
luecke = 2.0 * hbar_v * m_n
ndot_bond = lauf["ndot_mittel"]
ndot_zentriert = lauf["ndot_zentriert"]
schwerpunkt = lauf["schwerpunkt"]
eps_zeit = [abs(A02_v) * abs(v) / (2.0 * m_n) for v in ndot_bond]
eps_max = max(eps_zeit)
_ord_e = sorted(eps_zeit)
eps_median = _ord_e[len(_ord_e) // 2]
eps_mittel = sum(eps_zeit) / len(eps_zeit)
ndot_max = max(abs(v) for v in ndot_bond)
grenze_ndot = 2.0 * m_n / abs(A02_v)
check("Adiabatischer Parameter eps_ad = hbar|A_02 <ndot>|/(E_2 - E_0) = |A_02|<ndot>|/(2m) "
      "des packetgemittelten Wertes bleibt auf der ganzen Bahn kleiner als eins",
      eps_max < 1.0,
      "ueber %d Zeitschritte: zeitmittel %.4f, median %.4f, maximum %.4f bei "
      "|<ndot>| <= %.4f; Gueltigkeitsgrenze |ndot| << 2m/|A_02| = %.4f"
      % (len(eps_zeit), eps_mittel, eps_median, eps_max, ndot_max, grenze_ndot))

# Kontrolle der Messung auf zwei unabhaengige Arten. (i) Der exakte diskrete
# Bindungsstrom erfuellt die Kontinuitaetsgleichung schrittweise exakt (eigener Check
# weiter oben, Defekt 4e-13). Teleskopiert man ihn mit n_i, ist -h sum P/(M dt) die
# ueber den Schritt gemittelte Schwerpunktsgeschwindigkeit; aufsummiert muss sie die
# gemessene Schwerpunktsverschiebung wiederergeben. (ii) Dieselbe Groesse aus der
# kontinuumsformigen Zentraldifferenz des Stroms, unabhaengig implementiert. Die
# Differenz beider Messarten ist die O(h^2)-Konsistenz der Zentraldifferenz, nicht
# ein Fehler der Identitaet.
# Referenz ist der Schwerpunkt des ANFANGszustands: der Eintrag schwerpunkt[i] gehoert
# zum Zustand NACH Schritt i, der Wert ndot_mittel[i] zu Schritt i selbst.
integral_ndot = sum(ndot_bond) * dt
schwerpunkt_start = lauf["schwerpunkt_start"]
verschiebung = schwerpunkt[-1] - schwerpunkt_start
check("Der exakte diskrete Bindungsstrom ergibt die gemessene Schwerpunktsverschiebung: "
      "sum <ndot> dt = <n>(T) - <n>(0)",
      abs(integral_ndot - verschiebung) / abs(verschiebung) < 1e-8,
      "sum <ndot> dt = %.10f gegen <n>(T) - <n>(0) = %.10f (relativ %.3e)"
      % (integral_ndot, verschiebung, abs(integral_ndot - verschiebung) / abs(verschiebung)))
skala_ndot = max(abs(a) for a in ndot_bond)
max_abw_zwei_mesungen = (max(abs(a - b) for a, b in zip(ndot_bond, ndot_zentriert))
                         / skala_ndot)
check("Zwei unabhaengige Messungen der packetgemittelten Fuehrungsgeschwindigkeit "
      "(exakter diskreter Bindungsstrom gegen Zentraldifferenz des Stroms) stimmen in "
      "der Supremumsnorm ueberein; der Rest ist die Ordnungs-h^2-Konsistenz der "
      "Zentraldifferenz", max_abw_zwei_mesungen < 5e-2,
      "max |bond - zentriert| = %.3e gegen Skala %.4f (relativ %.3e); Zeitmittel "
      "%.6f gegen %.6f" % (max_abw_zwei_mesungen * skala_ndot, skala_ndot,
                           max_abw_zwei_mesungen, sum(ndot_bond) / len(ndot_bond),
                           sum(ndot_zentriert) / len(ndot_zentriert)))

# Dokumentarische Grenze: der punktuelle Wert an der Bahnen des Traegerpunkts.
adiab_alle, adab_dicht = [], []
knoten_schritte = 0
for (zz, xx, v_sch, anteil) in lauf["bahn_detail"]:
    param = hbar_v * abs(A02_v) * abs(v_sch) / luecke
    adiab_alle.append(param)
    if anteil > 0.05:
        adab_dicht.append(param)
    else:
        knoten_schritte += 1
adiab_max = max(adiab_alle) if adiab_alle else 0.0
adiab_dicht_max = max(adab_dicht) if adab_dicht else 0.0
_ord = sorted(adab_dicht)
adiab_dicht_median = _ord[len(_ord) // 2] if _ord else 0.0
# Warum hier nicht der punktuelle Wert gemessen wird: das Fuehrungsfeld
# v(n) = G^{nn} hbar d_n S beruht auf einer Zentraldifferenz der Phase, also faktisch
# auf Im(conj(psi) d_n psi)/|psi|^2. An Dichteknoten verschwindet der Nenner; dort ist
# v durch den Zustand nicht festgelegt. Messbar ist das als Empfindlichkeit gegen eine
# Rundungsgroessenordnung kleine Stoerung des Zustands: das punktuelle Feld reagiert
# darueber groessenordnungslos, der packetgemittelte Wert nicht. Die Stoerung ist
# deterministisch (feste, nicht-zufaellige Zahlenfolgen), damit der Lauf wiederholbar ist.
v_feld_end = fuehrungsfeld(psi_end)
psi_lauschen = [z + 1e-12 * complex(math.sin(1000.0 * i * 1.6180339887498949),
                                    math.cos(2000.0 * i * 1.4142135623730951))
                for i, z in enumerate(psi_end)]
v_feld_lauschen = fuehrungsfeld(psi_lauschen)
spitzenfeld = max(abs(v) for v in v_feld_end)
skala_feld = max(spitzenfeld, 1e-30)
feldempfindlichkeit = (max(abs(a - b) for a, b in zip(v_feld_end, v_feld_lauschen))
                       / skala_feld)
mittel_end = mittleres_ndot(psi_end)
mittel_lauschen = mittleres_ndot(psi_lauschen)
mittlerempfindlichkeit = abs(mittel_lauschen - mittel_end) / max(abs(mittel_end), 1e-30)
verhaeltnis_empfindlichkeit = feldempfindlichkeit / max(mittlerempfindlichkeit, 1e-300)
rho_end = dichte1(psi_end)
spitze_rho = max(rho_end)
i_max = max(range(Nz), key=lambda k: abs(v_feld_lauschen[k] - v_feld_end[k]))
check("Das punktuelle Fuehrungsfeld teilt durch |psi|^2 und ist in Dichteknoten durch "
      "den Zustand nicht festgelegt: eine Stoerung der Groessenordnung 1e-12 aendert es "
      "um Groessenordnungen staerker als den packetgemittelten Wert, und zwar an duennen "
      "Stellen des Pakets",
      verhaeltnis_empfindlichkeit > 1e5 and mittlerempfindlichkeit < 1e-8,
      "Empfindlichkeit punktuell %.3e gegen packetgemittelt %.3e (Verhaeltnis %.2e); "
      "groesste Aenderung bei n = %.3f, wo die Dichte %.2e der Spitzendichte betraegt; "
      "max |v(n)| im Endzustand = %.4f, punktuell entlang der Bahn median %.4f / "
      "maximum %.4f, packetgemittelt maximum %.4f"
      % (feldempfindlichkeit, mittlerempfindlichkeit, verhaeltnis_empfindlichkeit,
         grid[i_max], rho_end[i_max] / spitze_rho, spitzenfeld,
         adiab_dicht_median, adiab_dicht_max, skala_ndot))

# Klassischer Vergleich auf derselben effektiven Hamilton-Funktion
def klassisch(n0, P0, dt, schritte):
    nn, PP = float(n0), float(P0)
    out = [(0.0, nn, PP)]
    for s in range(schritte):
        def f(nn, PP):
            return (-beta_n * 2.718281828459045 ** (-3 * nn) * PP,
                    -((3 * beta_n / 2) * 2.718281828459045 ** (-3 * nn) * PP ** 2 + Veff_d(nn)))

        k1n, k1P = f(nn, PP)
        k2n, k2P = f(nn + dt / 2 * k1n, PP + dt / 2 * k1P)
        k3n, k3P = f(nn + dt / 2 * k2n, PP + dt / 2 * k2P)
        k4n, k4P = f(nn + dt * k3n, PP + dt * k3P)
        nn += dt / 6 * (k1n + 2 * k2n + 2 * k3n + k4n)
        PP += dt / 6 * (k1P + 2 * k2P + 2 * k3P + k4P)
        out.append(((s + 1) * dt, nn, PP))
    return out


klass_daten = klassisch(x_mitte, trag_impuls, dt, 600)
ende_bahn = bahn[-1]
ende_klass = klass_daten[-1]

# Datenausgabe fuer die Abbildung
rho_end = dichte1(psi_end)
v_end = fuehrungsfeld(psi_end)
Q_end = quantenpotential(psi_end)
with open(os.path.join(HERE, "phase10_gefuehrt_daten.csv"), "w", encoding="utf-8") as fh:
    fh.write("typ,zeit,n,dichte,fuehrungsgeschwindigkeit,quantenpotential,effektives_potential\n")
    for i in range(Nz):
        fh.write("FELD,%.6f,%.10f,%.10e,%.10e,%.10e,%.10e\n"
                 % (lauf["schnapp"][-1][0], grid[i], rho_end[i], v_end[i], Q_end[i], Veff_f(grid[i])))
    for zz, xx in bahn:
        fh.write("GEF,%.6f,%.10f,,,,\n" % (zz, xx))
    for zz, xx, PP in klass_daten:
        fh.write("KLA,%.6f,%.10f,,,,\n" % (zz, xx))
    for zz, pa in [(a[0], a[1]) for a in lauf["schnapp"]]:
        rr = dichte1(pa)
        for i in range(Nz):
            fh.write("SCHN,%.6f,%.10f,%.10e,,,\n" % (zz, grid[i], rr[i]))

print("work/phase10_gefuehrt_daten.csv geschrieben (%d Zeilen)" % (Nz + len(bahn) + len(klass_daten)
                                                                  + len(lauf["schnapp"]) * Nz + 1),
      flush=True)

# ================================================ JSON
step("JSON schreiben")
all_pass = all(r["pass"] for r in results)
out = {
    "modell": "reduziertes K=1-Modell auf dem homogenen Zweig, Paritaetssektor, N=N(t)",
    "all_pass": all_pass,
    "runtime_s": round(time.time() - T0, 1),
    "metrik": {
        "G^{nn}": str(Gnn), "G^{cc}": str(Gcc), "G^{qq}": str(Gqq),
        "det_contravariant": str(det_con),
        "det_covariant": str(det_cov),
        "entartungslinie_nq": [str(x) for x in los],
        "entartungslinie_zahlenwert": mp.nstr(MP(los[0]), 12),
        "signature_punkte": {k: [int(x) for x in v] for k, v in zeilen.items()},
        "uhrprodukt_a_b": str(prod_c),
        "materiemodus_produkt": str(prod_q),
    },
    "ordnung": {
        "massedichte": str(mu),
        "b_n": str(b_n), "b_c": str(b_cq), "b_q": str(b_qq),
        "diskrete_selbstadjungiertheit": befunde,
    },
    "uhr": {
        "sigma": str(sig_phys), "sigma2": str(sig_quad),
        "omega_sigma": str(omega_s),
        "E0": "hbar*m/2 (n-unabhaengig)",
        "A00": str(A00), "A01": str(A01), "A02": str(A02), "B00": str(B00),
        "c4_koeffizient": str(c4),
        "c2_bei_konstanter_breite": str(sp.simplify(c2_konst)),
    },
    "sektor": fluss_daten,
    "numerik": {
        "gitter": Nz, "zeitschritt": dt, "zeitschritte": 600,
        "norm_drift_relativ": norm_drift,
        "start_n": x_mitte, "tragerimpuls": trag_impuls,
        "adiab_parameter_eps_max": eps_max,
        "adiab_parameter_eps_median": eps_median,
        "adiab_eps_zeitmittel": eps_mittel,
        "adiab_ndot_bond_mittel": sum(ndot_bond) / len(ndot_bond),
        "adiab_ndot_zentriert_mittel": sum(ndot_zentriert) / len(ndot_zentriert),
        "adiab_max_abweichung_zwei_mesungen": max_abw_zwei_mesungen,
        "adiab_ndot_max": ndot_max,
        "punktuellen_feld_spitze": spitzenfeld,
        "punktuellen_feld_empfindlichkeit_1e_12": feldempfindlichkeit,
        "packetgemittelter_empfindlichkeit_1e_12": mittlerempfindlichkeit,
        "verhaeltnis_empfindlichkeit": verhaeltnis_empfindlichkeit,
        "stoerungsschwerpunkt_n": float(grid[i_max]),
        "dichte_dort_relativ": float(rho_end[i_max] / spitze_rho),
        "schwerpunkt_start": schwerpunkt_start,
        "adiab_grenze_ndot": grenze_ndot,
        "adiab_integral_ndot": integral_ndot,
        "adiab_schwerpunkt_verschiebung": verschiebung,
        "adiab_parameter_punktuell_max": adiab_max,
        "adiab_parameter_punktuell_dicht_max": adiab_dicht_max,
        "adiab_parameter_punktuell_dicht_median": adiab_dicht_median,
        "adiab_niveauabstand_E2_minus_E0": luecke,
        "adiab_knotensschritte": knoten_schritte,
        "kontinuitaet_relativ": kont_rel,
        "bahn_ende": [ende_bahn[0], ende_bahn[1]],
        "klassisch_ende": [ende_klass[0], ende_klass[1]],
        "klasse": "Crank-Nicolson mit exakter tridiagonaler Loesung, einfache Genauigkeit",
    },
    "zeitkonvergenz": {
        "endezeit": T_ENDE,
        "bande_omega": OMEGA,
        "anzahl_moden_bande": int(np.sum(bande)),
        "startanteil_ausserhalb_bande": inh_aussen,
        "lambda_min": float(lam_w.min()),
        "lambda_max": float(lam_w.max()),
        "unitaetsdefekt_cayley": unitaetsdefekt,
        "symmetriedefekt_B": sym_defekt,
        "nebenwerte_relativfehler": neben_rel,
        "stufen": verfeinerung,
        "ordnungen_bande": ordnung_bande,
        "ordnungen_volle_norm_bandierter_start": ordnung_bandiert,
        "maxdifferenz_gitter": max_differenzen,
        "ordnungen_maxdifferenz": ordnung_maxnorm,
    },
    "checks": results,
}
with open(os.path.join(HERE, "phase10_quantisierung.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, ensure_ascii=False, indent=1)

bestanden = sum(1 for r in results if r["pass"])
print("\nchecks bestanden: %d von %d, all_pass = %s, Laufzeit %.1f s"
      % (bestanden, len(results), all_pass, time.time() - T0))
