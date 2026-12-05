"""Gegenprobe: geschlossenes System, Rekonstruktion von b_*, Einzelscheibe und Tangentialitaet.

Rolle: Pruefskript (exakte symbolische Identitaeten; keine Simulation, kein Plot).

Modell (K=2-Sektor aus 19.15, Rand- und Ausgangsdaten aus 19.16, Abschnittsanschluss 19.17).
  alpha(theta) = a0 + A sin(theta) + B cos(2 theta),   phi(theta) = phi0 + q sin(theta) + k cos(2 theta)
  P(theta)     = P0 + 2 P1 sin(theta) + 2 PB cos(2 theta)   [+ eps sin(3 theta) in der Einzelscheibe]
  p(theta)     = p0 + 2 pq sin(theta) + 2 pk cos(2 theta)
  r            = P'/3 - P alpha' - p phi'
  C1 = <r cos theta> = c1/2,  C2 = <r sin 2theta> = s2/2,   <f> = (1/2pi) Int_0^{2pi} f dtheta
  Hbar = < (beta/2) e^{-3 alpha}(-P^2+p^2) + (e^alpha/beta)(-(alpha')^2/6 + (phi')^2/2)
          + (e^{3 alpha}/beta) V(phi) >,   V(y) = m^2 y^2/2 + lam y^4/24
  Klammer {f,g} = sum_i (d_{x_i} f d_{pi_i} g - d_{pi_i} f d_{x_i} g) über die kanonischen Paare
  (a0,P0),(A,P1),(B,PB),(c,p0),(q,pq),(k,pk);  Dirac-Klammer mit C1,C2 und KC = {C1,C2} != 0.
  Bewegung bei N = 1: fdot = {f,Hbar}_D.

Geprueft:
  (1) Modeninventar von r: genau die Harmonischen cos theta, sin 2theta, cos 3theta, sin 4theta,
      Mittelwert null; Koeffizienten stimmen mit den in 19.15 gedruckten Ausdruecken ueberein.
  (2) Projektionen: c1/2 und s2/2 stimmen mit den in 19.16 gedruckten C1 und C2 ueberein.
  (3) Ausgangspunkt: C1 = C2 = 0, punktweiser Rest r = -cos(3 theta)/9 exakt.
  (4) Hbar = 0 am Ausgangspunkt, einzeln: kinetische Gruppe -P0^2/2 + 1/6, raeumliche 1/36,
      Potential m^2/36 + lam/5184, P0^2 = 7/18 + m^2/18 + lam/2592.
  (5) Einzelscheibe: P -> P + sin(3 theta)/9 loescht r punktweise; bei festem P0 aendert sich
      Hbar um exakt -1/324; P0^2 -> P0^2 - 1/162 stellt Hbar = 0 wieder her; Mischterme null.
  (6) Gradiententabelle von 19.16 unabhaengig aus den Integralen nachgerechnet (C1, C2, Hbar),
      dazu KC, {C1,Hbar}, {C2,Hbar} und die Bewegung von a0, A, B.
  (7) Tangentialitaet des punktweisen Constraints: dh/dtau der vier Koeffizienten entlang der
      Dirac-Entwicklung. cos theta und sin 2theta sind durch C1, C2 geschuetzt; fuer cos 3theta
      fehlt die Bewegungsgleichung von eps (keine kanonische Variable); der sin-4theta-Koeffizient
      ist NICHT tangential und waechst mit 14/27 + lam/3888.
"""
import json
import math
import time

import sympy as sp

T0 = time.time()


def stamp(msg):
    print(f"[{time.time() - T0:7.2f}s] {msg}", flush=True)


theta = sp.symbols('theta', real=True)
a0, A, B, c, q, k = sp.symbols('a0 A B c q k', real=True)
P0, P1, PB, p0, pq, pk = sp.symbols('P0 P1 PB p0 pq pk', real=True)
m, lam, beta, eps = sp.symbols('m lambda beta eps', real=True)

RESULT = {"pruefungen": [], "all_pass": True}


def check(name, cond, detail=""):
    ok = bool(cond)
    RESULT["pruefungen"].append({"id": name, "ok": ok, "detail": detail})
    RESULT["all_pass"] = RESULT["all_pass"] and ok
    print(f"   {'OK  ' if ok else 'FAIL'} {name}  {detail}", flush=True)
    return ok


def mean(expr):
    """Exaktes Fourier-Mittel (1/2pi) Int_0^{2pi}."""
    return sp.simplify(sp.integrate(sp.expand_trig(expr), (theta, 0, 2 * sp.pi)) / (2 * sp.pi))


def four(expr, mode):
    """Fourier-Koeffizient: fuer n >= 1 ist r_n = 2<r cos(n theta)> bzw. 2<r sin(n theta)>."""
    return sp.simplify(2 * mean(expr * mode))


def alpha_of(point=None):
    e = a0 + A * sp.sin(theta) + B * sp.cos(2 * theta)
    return e.subs(point) if point else e


def phi_of(point=None):
    e = q * sp.sin(theta) + k * sp.cos(2 * theta)
    return e.subs(point) if point else e


def P_of(point=None, eps_val=0):
    e = P0 + 2 * P1 * sp.sin(theta) + 2 * PB * sp.cos(2 * theta) + eps_val * sp.sin(3 * theta)
    return e.subs(point) if point else e


def p_of(point=None):
    e = p0 + 2 * pq * sp.sin(theta) + 2 * pk * sp.cos(2 * theta)
    return e.subs(point) if point else e


def r_of(point=None, eps_val=0):
    al, ph = alpha_of(point), phi_of(point)
    Pe, pe = P_of(point, eps_val), p_of(point)
    return sp.expand_trig(sp.diff(Pe, theta) / 3 - Pe * sp.diff(al, theta)
                          - pe * sp.diff(ph, theta))


def V(y):
    return m ** 2 * y ** 2 / 2 + lam * y ** 4 / 24


def hbar_integrand(point=None, eps_val=0):
    al, ph = alpha_of(point), phi_of(point)
    Pe, pe = P_of(point, eps_val), p_of(point)
    return (beta / 2 * sp.exp(-3 * al) * (-Pe ** 2 + pe ** 2)
            + sp.exp(al) / beta * (-sp.diff(al, theta) ** 2 / 6 + sp.diff(ph, theta) ** 2 / 2)
            + sp.exp(3 * al) / beta * V(ph))


def hbar(point=None, eps_val=0, vars_point=None):
    """Mittel des Integranden; bei given vars_point werden die Ableitungen VOR der Auswertung gebildet."""
    e = hbar_integrand(None, eps_val)
    if point is None:
        return mean(e)
    for v in (vars_point or []):
        e = sp.diff(e, v)
    return sp.simplify(mean(e.subs(point)))


# ------------------------------------------------------------------ (1) Modeninventar
stamp("(1) Modeninventar von r")
r_gen = r_of()
modes = {"cos1": sp.cos(theta), "sin2": sp.sin(2 * theta),
         "cos3": sp.cos(3 * theta), "sin4": sp.sin(4 * theta)}
cf = {key: four(r_gen, mode) for key, mode in modes.items()}
other = [key for key in ("cos0", "sin1", "cos2", "sin3", "cos4", "cos5", "sin5")
         if sp.simplify(four(r_gen, {"cos0": 1, "sin1": sp.sin(theta), "cos2": sp.cos(2 * theta),
                                     "sin3": sp.sin(3 * theta), "cos4": sp.cos(4 * theta),
                                     "cos5": sp.cos(5 * theta), "sin5": sp.sin(5 * theta)}[key])) != 0]
check("moden_erhalten", len(other) == 0, f"fremde Moden: {other}")
check("mittelwert_null", sp.simplify(mean(r_gen)) == 0, "")

gedruckt = {
    "cos1": -A * P0 - A * PB + 2 * B * P1 + sp.Rational(2, 3) * P1 + 2 * k * pq - p0 * q - pk * q,
    "sin2": -A * P1 + 2 * B * P0 - sp.Rational(4, 3) * PB + 2 * k * p0 - pq * q,
    "cos3": -A * PB - 2 * B * P1 - 2 * k * pq - pk * q,
    "sin4": 2 * B * PB + 2 * k * pk,
}
for key in modes:
    diff = sp.simplify(cf[key] - gedruckt[key])
    check(f"koeffizient_{key}", diff == 0, f"Differenz {diff}")
# Rekonstruktion aus den Moden: r - Summe der vier Harmonischen muss exakt null sein
wiederaufbau = sum(cf[key] * mode for key, mode in modes.items())
check("r_ist_summe_der_vier_moden", sp.simplify(r_gen - wiederaufbau) == 0, "")

# ------------------------------------------------------------------ (2) Projektionen
stamp("(2) Projektionen C1 = c1/2 und C2 = s2/2 gegen 19.16")
C1_gedruckt = (sp.Rational(1, 3) + B) * P1 - A * (P0 + PB) / 2 - q * (p0 + pk) / 2 + k * pq
C2_gedruckt = -2 * PB / 3 + B * P0 - A * P1 / 2 + k * p0 - q * pq / 2
check("C1", sp.simplify(cf["cos1"] / 2 - C1_gedruckt) == 0, "")
check("C2", sp.simplify(cf["sin2"] / 2 - C2_gedruckt) == 0, "")

# ------------------------------------------------------------------ (3) Ausgangspunkt
stamp("(3) Ausgangspunkt: C1 = C2 = 0 und r = -cos(3 theta)/9")
P0q = sp.Rational(7, 18) + m ** 2 / 18 + lam / 2592          # P0^2 am Ausgangspunkt
P0v = sp.sqrt(P0q)
PT = {a0: 0, A: 0, B: 0, c: 0, k: 0, PB: 0, pq: 0, beta: 1,
      q: sp.Rational(1, 3), pk: sp.Rational(1, 3), p0: 1, P1: sp.Rational(2, 3), P0: P0v}
r_pt = sp.simplify(r_of(PT))
check("C1_am_Ausgangspunkt", sp.simplify(mean(r_pt * sp.cos(theta))) == 0, "")
check("C2_am_Ausgangspunkt", sp.simplify(mean(r_pt * sp.sin(2 * theta))) == 0, "")
check("r_am_Ausgangspunkt_ist_minus_cos3_over_9",
      sp.simplify(r_pt + sp.cos(3 * theta) / 9) == 0, f"r = {r_pt}")
check("s4_am_Ausgangspunkt", sp.simplify(cf["sin4"].subs(PT)) == 0, "")
check("c3_am_Ausgangspunkt", sp.simplify(cf["cos3"].subs(PT)) == sp.Rational(-1, 9),
      f"c3 = {sp.simplify(cf['cos3'].subs(PT))}")

# ------------------------------------------------------------------ (4) Hbar = 0
stamp("(4) Gemittelter Hamiltonian am Ausgangspunkt")
Hb = sp.simplify(hbar(point=PT))
check("Hbar_null", Hb == 0, f"Hbar = {Hb}")
kin = sp.simplify(mean(beta / 2 * (-P_of(PT) ** 2 + p_of(PT) ** 2)).subs(beta, 1))
raum = sp.simplify(mean(sp.diff(alpha_of(PT), theta) ** 2 * (-1) / 6
                        + sp.diff(phi_of(PT), theta) ** 2 / 2))
pot = sp.simplify(mean(V(phi_of(PT))))
check("kinetische_Gruppe", sp.simplify(kin - (-P0q / 2 + sp.Rational(1, 6))) == 0, f"= {kin}")
check("raeumliche_Gruppe", raum == sp.Rational(1, 36), f"= {raum}")
check("Potentialgruppe", pot == m ** 2 / 36 + lam / 5184, f"= {pot}")

# ------------------------------------------------------------------ (5) Einzelscheibe
stamp("(5) Einzelscheibe: P -> P + sin(3 theta)/9")
r_korr = sp.simplify(r_of(PT, eps_val=sp.Rational(1, 9)))
check("punktweiser_Rest_verschwindet", r_korr == 0, f"r_korr = {r_korr}")
mischt = sp.simplify(mean(P_of(PT) * sp.sin(3 * theta)))
quad3 = sp.simplify(mean(sp.sin(3 * theta) ** 2))
check("Mischterm_orthogonal", mischt == 0, f"<P sin3th> = {mischt}")
check("Normquadrat_sin3", quad3 == sp.Rational(1, 2), f"<sin^2 3th> = {quad3}")
dH = sp.simplify(hbar(point=PT, eps_val=sp.Rational(1, 9)) - Hb)
check("Delta_Hbar_gleich_minus_1_over_324", dH == sp.Rational(-1, 324),
      f"Delta Hbar = {dH} = {float(dH):.15e}")
# P0^2 -> P0^2 - 1/162 stellt Hbar = 0 wieder her
P0q_neu = P0q - sp.Rational(1, 162)
PT_neu = dict(PT)
PT_neu[P0] = sp.sqrt(P0q_neu)
Hb_neu = sp.simplify(hbar(point=PT_neu, eps_val=sp.Rational(1, 9)))
check("Hbar_null_nach_P0_Korrektur", Hb_neu == 0, f"Hbar = {Hb_neu}")
check("delta_P0_Quadrat", sp.simplify(P0q_neu - P0q) == sp.Rational(-1, 162),
      f"P0^2 neu = {P0q_neu}")
# Kompensation ueber die Ableitung: d Hbar / d(P0^2) = -1/2 (beta = 1, a0 = 0)
dH_dP0q = sp.simplify(sp.diff(hbar(point={**PT, P0: sp.symbols('xP0')}, eps_val=sp.Rational(1, 9)),
                              sp.symbols('xP0'))
                      * sp.Rational(1, 2) / sp.symbols('xP0'))
check("Ableitung_nach_P0_Quadrat", dH_dP0q == sp.Rational(-1, 2), f"d Hbar/d(P0^2) = {dH_dP0q}")
# Nach der Korrektur bleibt der punktweise Rest null (eps hebt c3 exakt auf)
c3_pt = sp.simplify(cf["cos3"].subs(PT))
check("eps_gleich_minus_c3", sp.Rational(1, 9) == -c3_pt, f"eps = 1/9, c3 = {c3_pt}")

# ------------------------------------------------------------------ (6) Gradiententabelle
stamp("(6) Gradiententabelle aus den Integralen")
X = [a0, A, B, c, q, k]
PI = [P0, P1, PB, p0, pq, pk]
r15 = [sp.simplify(sp.diff(C1_gedruckt, v).subs(PT)) for v in X]
r16 = [sp.simplify(sp.diff(C1_gedruckt, v).subs(PT)) for v in PI]
r25 = [sp.simplify(sp.diff(C2_gedruckt, v).subs(PT)) for v in X]
r26 = [sp.simplify(sp.diff(C2_gedruckt, v).subs(PT)) for v in PI]
def gleichListe(ist, soll):
    return all(sp.simplify(a - b) == 0 for a, b in zip(ist, soll))


check("C1_Gradient_x", gleichListe(r15, [0, -P0v / 2, sp.Rational(2, 3), 0, sp.Rational(-2, 3), 0]),
      f"{r15}")
check("C1_Gradient_pi", gleichListe(r16, [0, sp.Rational(1, 3), 0, sp.Rational(-1, 6), 0,
                                          sp.Rational(-1, 6)]), f"{r16}")
check("C2_Gradient_x", gleichListe(r25, [0, sp.Rational(-1, 3), P0v, 0, 0, 1]), f"{r25}")
check("C2_Gradient_pi", gleichListe(r26, [0, 0, sp.Rational(-2, 3), 0, sp.Rational(-1, 6), 0]),
      f"{r26}")

hB_gedruckt = -sp.Rational(5, 3) + sp.Rational(1, 72) - m ** 2 / 24 - lam / 2592
hq_gedruckt = (1 + m ** 2) / 6 + lam / 432
Hx = [hbar(point=PT, vars_point=[v]) for v in X]
Hpi = [hbar(point=PT, vars_point=[v]) for v in PI]
check("Hbar_Gradient_pi", sp.simplify(sp.Matrix(Hpi) - sp.Matrix([-P0v, -sp.Rational(4, 3), 0, 1, 0,
                                                                  sp.Rational(2, 3)])) == sp.zeros(6, 1),
      f"{[sp.simplify(x) for x in Hpi]}")
check("Hbar_Gradient_A", sp.simplify(Hx[1] - 2 * P0v) == 0, f"d_A Hbar = {sp.simplify(Hx[1])}")
check("Hbar_Gradient_B", sp.simplify(Hx[2] - hB_gedruckt) == 0, f"d_B Hbar = {sp.simplify(Hx[2])}")
check("Hbar_Gradient_q", sp.simplify(Hx[4] - hq_gedruckt) == 0, f"d_q Hbar = {sp.simplify(Hx[4])}")
check("Hbar_Gradient_k", sp.simplify(Hx[5]) == 0, f"d_k Hbar = {sp.simplify(Hx[5])}")


def bracket(f, g):
    s = 0
    for x, pi in zip(X, PI):
        s += sp.diff(f, x) * sp.diff(g, pi) - sp.diff(f, pi) * sp.diff(g, x)
    return sp.simplify(s)


def dirac(f, g, vals=PT):
    return sp.simplify((bracket(f, g)
                        + (bracket(f, C1_gedruckt) * bracket(C2_gedruckt, g)
                           - bracket(f, C2_gedruckt) * bracket(C1_gedruckt, g))
                        / bracket(C1_gedruckt, C2_gedruckt)).subs(vals))


KC = sp.simplify(bracket(C1_gedruckt, C2_gedruckt).subs(PT))
# {C_i, Hbar} direkt aus den Gradienten: {C,H} = sum(dx C dpi H - dpi C dx H)
gx = [sp.simplify(sp.diff(C1_gedruckt, v).subs(PT)) for v in X]
gp = [sp.simplify(sp.diff(C1_gedruckt, v).subs(PT)) for v in PI]
gx2 = [sp.simplify(sp.diff(C2_gedruckt, v).subs(PT)) for v in X]
gp2 = [sp.simplify(sp.diff(C2_gedruckt, v).subs(PT)) for v in PI]
Hxv = [sp.simplify(v) for v in Hx]
Hpiv = [sp.simplify(v) for v in Hpi]
RESULT["gradient_Hbar_x"] = [str(v) for v in Hxv]
RESULT["gradient_Hbar_pi"] = [str(v) for v in Hpiv]
C1H = sp.simplify(sum(gx[i] * Hpiv[i] - gp[i] * Hxv[i] for i in range(6)))
C2H = sp.simplify(sum(gx2[i] * Hpiv[i] - gp2[i] * Hxv[i] for i in range(6)))
check("KC", KC == sp.Rational(-1, 18), f"KC = {KC}")
check("Klammer_C1_Hbar", C1H == 0, f"{{C1,Hbar}} = {C1H}")
check("Klammer_C2_Hbar", sp.simplify(C2H - (sp.Rational(1, 27) + lam / 7776)) == 0,
      f"{{C2,Hbar}} = {sp.simplify(C2H)}")

# Bewegung bei N = 1: fdot = {f,Hbar}_D. Die Klammer ist linear in den Gradienten beider
# Argumente, am Punkt genuegt daher ein Surrogat mit exakt den oben berechneten Gradienten.
Hlin = sum(Hxv[i] * (X[i] - PT[X[i]]) + Hpiv[i] * (PI[i] - PT[PI[i]]) for i in range(6))


def flow(f):
    return sp.simplify(dirac(sp.sympify(f), Hlin, PT))


dot_a0 = sp.simplify(flow(a0).subs(PT))
dot_A = sp.simplify(flow(A).subs(PT))
dot_B = sp.simplify(flow(B).subs(PT))
check("dot_a0", sp.simplify(dot_a0 + P0v) == 0, f"dot a0 = {dot_a0}")
check("dot_A", sp.simplify(dot_A + sp.Rational(14, 9) + lam / 1296) == 0, f"dot A = {dot_A}")
check("dot_B", dot_B == 0, f"dot B = {dot_B}")
check("Dirac_erhaelt_C1", sp.simplify(flow(C1_gedruckt).subs(PT)) == 0, "")
check("Dirac_erhaelt_C2", sp.simplify(flow(C2_gedruckt).subs(PT)) == 0, "")

# ------------------------------------------------------------------ (7) Tangentialitaet
stamp("(7) Tangentialitaet der vier Harmonischen von r")
c1t = cf["cos1"]
s2t = cf["sin2"]
c3t = cf["cos3"]
s4t = cf["sin4"]
dc1 = sp.simplify(sum(sp.diff(c1t, v).subs(PT) * flow(v).subs(PT) for v in X + PI))
ds2 = sp.simplify(sum(sp.diff(s2t, v).subs(PT) * flow(v).subs(PT) for v in X + PI))
dc3 = sp.simplify(sum(sp.diff(c3t, v).subs(PT) * flow(v).subs(PT) for v in X + PI))
ds4 = sp.simplify(sum(sp.diff(s4t, v).subs(PT) * flow(v).subs(PT) for v in X + PI))
check("cos1_wird_geerbt_C1", dc1 == 0, f"d/dtau c1 = {dc1}")
check("sin2_wird_geerbt_C2", ds2 == 0, f"d/dtau s2 = {ds2}")
check("cos3_Ableitung", dc3 == 0, f"d/dtau c3 = {dc3}  (eps hat keine Bewegungsgleichung)")
check("sin4_nicht_tangential", ds4 != 0, f"d/dtau s4 = {ds4}")
check("sin4_Rate", sp.simplify(ds4 - (sp.Rational(14, 27) + lam / 3888)) == 0,
      f"d/dtau s4 = {sp.simplify(ds4)}")
dot_k = sp.simplify(flow(k).subs(PT))
dot_pk = sp.simplify(flow(pk).subs(PT))
dot_q = sp.simplify(flow(q).subs(PT))
check("dot_k", sp.simplify(dot_k - (sp.Rational(7, 9) + lam / 2592)) == 0, f"dot k = {dot_k}")
check("dot_pk", dot_pk == 0, f"dot pk = {dot_pk}")
check("dot_q", dot_q == 0, f"dot q = {dot_q}")
# eps wirkt ausschliesslich auf cos3: d r_korr/d eps = cos(3 theta)/3 * 3 = cos(3 theta)
empfind = sp.simplify(sp.diff(r_of(PT, eps_val=eps), eps))
check("eps_wirkt_nur_auf_cos3", sp.simplify(empfind - sp.cos(3 * theta)) == 0,
      f"d r/d eps = {empfind}")
# ------------------------------------------------------------------ (8) Rekonstruktion b_*
stamp("(8) Rekonstruktion b_*: Inversionsreihe und Regularitaetsgrenze")
b = sp.symbols('b', real=True)
d_of = 4 * (sp.Rational(1, 3) + b) * sp.exp(-sp.Rational(3, 2) * b) - sp.Rational(4, 3) \
    - sp.Rational(3, 2) * b
d1 = sp.simplify(sp.diff(d_of, b))
check("d_Ableitung_korrekt",
      sp.simplify(d1 - (sp.exp(-sp.Rational(3, 2) * b) * (2 - 6 * b) - sp.Rational(3, 2))) == 0, "")
check("d_verschwindet_in_0", d_of.subs(b, 0) == 0, "")
check("d_strich_in_0_halb", sp.simplify(d1.subs(b, 0) - sp.Rational(1, 2)) == 0,
      "Implizite Aufloesung nach b ist bei b=0 regulaer")
Dsym = sp.symbols('Delta')
cc = sp.symbols('c1 c2 c3 c4 c5 c6')
ansatz = sum(cc[i] * Dsym ** (i + 1) for i in range(6))
expansion = sp.series(d_of.subs(b, ansatz), Dsym, 0, 7).removeO()
res = sp.expand(expansion - Dsym)
gleichungen = [sp.simplify(res.coeff(Dsym, n)) for n in range(1, 7)]
loesung = sp.solve(gleichungen, list(cc), dict=True)[0]
serie = [sp.simplify(loesung[cc[i]]) for i in range(6)]
gedruckte_serie = [2, 36, 1236, 52983, sp.Rational(12716217, 5), sp.Rational(1307898441, 10)]
for n, (got, exp) in enumerate(zip(serie, gedruckte_serie), start=1):
    check(f"inversionsreihe_Delta{n}", sp.simplify(got - exp) == 0, f"Koeffizient {got}")
RESULT["inversionsreihe"] = [str(x) for x in serie]
bmax = sp.nsolve(d1, b, 0.06, prec=60, tol=1e-40, maxsteps=200)
dmax = sp.N(d_of.subs(b, bmax), 40)
check("bmax_wie_gedruckt", abs(float(bmax) - 0.0598509238) < 5e-10, f"b_max = {bmax}")
check("dmax_wie_gedruckt", abs(float(dmax) - 0.0145851508) < 5e-10, f"d_max = {dmax}")
check("Maximum_nicht_Wendestelle", float(sp.diff(d1, b).subs(b, bmax)) < 0,
      "d''(b_max) < 0, also einfache Umkehrstelle")
RESULT["b_max"] = str(sp.N(bmax, 12))
RESULT["d_max"] = str(sp.N(dmax, 12))

# Zahlenwerte fuer lam = 0
werte = {key: float(val.subs(lam, 0)) for key, val in
         {"delta_Hbar": dH, "delta_P0q": sp.Rational(-1, 162),
          "rate_sin4": ds4, "dot_k": dot_k, "dot_A": dot_A}.items()}
RESULT["zahlen_lam0"] = {key: f"{val:.15g}" for key, val in werte.items()}
RESULT["delta_Hbar_exakt"] = str(dH)
RESULT["delta_P0_quadrat_exakt"] = str(sp.Rational(-1, 162))
RESULT["rate_sin4_exakt"] = str(sp.simplify(ds4))
RESULT["dot_k_exakt"] = str(sp.simplify(dot_k))
RESULT["dot_A_exakt"] = str(sp.simplify(dot_A))
RESULT["kc_exakt"] = str(KC)

n_ok = sum(1 for p in RESULT["pruefungen"] if p["ok"])
RESULT["zusammenfassung"] = f"{n_ok} von {len(RESULT['pruefungen'])} Pruefungen bestanden"
RESULT["laufzeit_s"] = round(time.time() - T0, 2)
print(f"\nErgebnis: {RESULT['zusammenfassung']}, all_pass = {RESULT['all_pass']}, "
      f"{RESULT['laufzeit_s']} s", flush=True)
with open("work/phase4_gleichungssystem.json", "w", encoding="utf-8") as fh:
    json.dump(RESULT, fh, ensure_ascii=False, indent=1)
print("Protokoll: work/phase4_gleichungssystem.json", flush=True)
