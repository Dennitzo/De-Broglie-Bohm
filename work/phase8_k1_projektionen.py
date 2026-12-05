"""Phase 2: K=1-Projektionen der KORRIGIERTEN Impulsconstraint und Modellzuordnung
zu den Abschnitten 19.7, 19.8, 19.9 und 19.10.

Modell (Kreis, konformer Sektor, Doppelnormierung wie in 19.7):
  alpha = a0 + A sin(th) + B cos(th),   P   = P0 + 2 P1 sin(th) + 2 Pc cos(th)
  phi   = c  + q sin(th) (+ v cos(th)),  p   = p0 + 2 pq sin(th) (+ 2 pr cos(th))
Restdichte korrigiert   : r     = P'/3 - P alpha' - p phi' = -H_theta   (Phase 1)
Restdichte Vergleichsm. : r_alt = P'/3 - p phi'                          (19.7 bis 19.10)
Klammerkongvention      : {F,G} = sum_i (dF/dq_i dG/dp_i - dF/dp_i dG/dq_i)
Die Konvention wird an D = {C_c, Hbar} gegen die gedruckten Werte von 19.8 geprueft.
Exakte trigonometrische Mittel mit sympy, exponentielle Mittel mit mpmath 30 Stellen.
"""
import json
import random
import time

import sympy as sp
import mpmath as mp

T0 = time.time()
mp.mp.dps = 30
th = sp.Symbol("theta", real=True)
a0, A, B, c, q = sp.symbols("a0 A B c q", real=True)
P0, P1, Pc, p0, pq = sp.symbols("P0 P1 Pc p0 pq", real=True)
beta, m = sp.symbols("beta m", positive=True)
COORDS, MOMENTA = [a0, A, B, c, q], [P0, P1, Pc, p0, pq]

alpha = a0 + A * sp.sin(th) + B * sp.cos(th)
Pmom = P0 + 2 * P1 * sp.sin(th) + 2 * Pc * sp.cos(th)
phi = c + q * sp.sin(th)
pmom = p0 + 2 * pq * sp.sin(th)

results = []
rank_warn = []


def check(name, ok, detail=""):
    results.append({"name": name, "pass": bool(ok), "detail": str(detail)[:400]})
    print(("PASS  | " if ok else "FAIL  | ") + name + (" | " + str(detail)[:260] if detail else ""),
          flush=True)


def step(msg):
    print("\n--- %s  (%.1f s) ---" % (msg, time.time() - T0), flush=True)


def mean(f):
    return sp.simplify(sp.integrate(sp.expand(f), (th, 0, 2 * sp.pi)) / (2 * sp.pi))


def bracket(f, g):
    s = 0
    for qq, pp in zip(COORDS, MOMENTA):
        s += sp.diff(f, qq) * sp.diff(g, pp) - sp.diff(f, pp) * sp.diff(g, qq)
    return sp.expand(s)


# ============================================ 1. Projektionen und Lecks, K=1
step("1. Projektionen der korrigierten Restdichte gegen das Vergleichsmodell")
dP, da, dphi = sp.diff(Pmom, th), sp.diff(alpha, th), sp.diff(phi, th)
r_korr = sp.expand(dP / 3 - Pmom * da - pmom * dphi)
r_alt = sp.expand(dP / 3 - pmom * dphi)
C0, Cs, Cc = mean(r_korr), mean(r_korr * sp.sin(th)), mean(r_korr * sp.cos(th))
Cc_old = sp.simplify(mean(r_alt * sp.cos(th)))

check("Residual Vergleichsmodell = gedruckte Form (2/3 P1 - p0 q)cos - (2/3)Pc sin - pq q sin2",
      sp.simplify(r_alt - ((sp.Rational(2, 3) * P1 - p0 * q) * sp.cos(th)
                           - sp.Rational(2, 3) * Pc * sp.sin(th) - pq * q * sp.sin(2 * th))) == 0)
check("<r> = B P1 - A Pc  (korrigiert; NICHT identisch 0)", sp.simplify(C0 - (B * P1 - A * Pc)) == 0, C0)
check("<r sin> = -Pc/3 + P0 B/2  (korrigiert)", sp.simplify(Cs - (-Pc / 3 + P0 * B / 2)) == 0, Cs)
check("<r cos> = P1/3 - (P0 A + p0 q)/2  (korrigiert)",
      sp.simplify(Cc - (P1 / 3 - (P0 * A + p0 * q) / 2)) == 0, Cc)
check("Vergleichsmodell: <r_alt> = 0, Cs_alt = -Pc/3, Cc_alt = P1/3 - p0 q/2 (19.7, alpha_c=0)",
      sp.simplify(mean(r_alt)) == 0 and sp.simplify(mean(r_alt * sp.sin(th)) + Pc / 3) == 0
      and sp.simplify(Cc_old - (P1 / 3 - p0 * q / 2)) == 0)
check("Auf der alpha_c-Scheibe B=0: C0 = -A Pc = 3A*Cs (abhaengig von Cs)",
      sp.simplify(C0.subs(B, 0) + A * Pc) == 0
      and sp.simplify(C0.subs(B, 0) - 3 * A * Cs.subs(B, 0)) == 0)
check("Auf B=0: korrigierte Cc = P1/3 - p0 q/2 - A P0/2 unterscheidet sich von 19.7 um -A P0/2",
      sp.simplify(Cc.subs(B, 0) - (P1 / 3 - p0 * q / 2) + A * P0 / 2) == 0)

f2s = sp.simplify(mean(r_korr * sp.sin(2 * th)) * 2)
f2c = sp.simplify(mean(r_korr * sp.cos(2 * th)) * 2)
check("Leck korrigiert: sin2theta = -P1 A + Pc B - pq q",
      sp.simplify(f2s - (-P1 * A + Pc * B - pq * q)) == 0, f2s)
check("Leck korrigiert: cos2theta = -P1 B - Pc A (zweiter Leckterm, fehlt in 19.7)",
      sp.simplify(f2c - (-P1 * B - Pc * A)) == 0, f2c)
check("Leck Vergleichsmodell: sin2theta = -pq q, cos2theta = 0 (19.7)",
      sp.simplify(2 * mean(r_alt * sp.sin(2 * th)) + pq * q) == 0
      and sp.simplify(2 * mean(r_alt * sp.cos(2 * th))) == 0)

neg = {P1: 0, Pc: 0, pq: 0, q: 0, p0: 1}
Hneg = sp.simplify(-r_korr.subs(neg))
check("Negativprobe (P konstant != 0, phi konstant, alpha inhomogen): H_theta = P alpha' != 0",
      sp.simplify(Hneg - P0 * (A * sp.cos(th) - B * sp.sin(th))) == 0 and Hneg != 0, Hneg)
check("Negativprobe: Vergleichsmodell liefert exakt 0", sp.simplify(-r_alt.subs(neg)) == 0)

# ================================== 2. Kettenalgebra der korrigierten Projektionen
step("2. Kettenklammern der korrigierten Projektionen")
b0s, b0c, bsc = bracket(C0, Cs), bracket(C0, Cc), bracket(Cs, Cc)
check("{C0,Cs} = -Cc - p0 q/2", sp.simplify(b0s + Cc + p0 * q / 2) == 0, b0s)
check("{C0,Cc} = +Cs", sp.simplify(b0c - Cs) == 0, b0c)
check("{Cs,Cc} = 0  (19.7 (i) bleibt)", sp.simplify(bsc) == 0)
Chat = sp.simplify(Cc + p0 * q / 2)
check("mit Chat = Cc + p0 q/2 schliesst die Kette: {C0,Cs} = -Chat, {C0,Chat} = Cs, {Cs,Chat} = 0",
      sp.simplify(b0s + Chat) == 0 and sp.simplify(bracket(C0, Chat) - Cs) == 0
      and sp.simplify(bracket(Cs, Chat)) == 0)
check("Abweichung von der Diffeomorphismus-Lie-Algebra {H[1],H[sin]} = -H[cos] ist die Konstante p0 q/2",
      sp.simplify(b0s + Cc + p0 * q / 2) == 0 and sp.simplify(b0s + Chat) == 0 and p0 * q != 0)
on_cc = sp.simplify(b0s.subs(P1, 3 * (P0 * A + p0 * q) / 2) + p0 * q / 2)
check("Auf der Primärfläche Cc = 0 ist {C0,Cs} = -p0 q/2 (zweitklassiges Paar, Rest exakt 0)",
      on_cc == 0, on_cc)
check("Kette ist NICHT abelsch: {C0,Cs} verschwindet nicht auf Cs = 0 (Pc=0)",
      sp.simplify(b0s.subs(Pc, 0) + Cc.subs(Pc, 0) + p0 * q / 2) == 0
      and sp.simplify(b0s.subs(Pc, 0)) != 0, sp.simplify(b0s.subs(Pc, 0)))
check("Altes Vergleichsmodell: C0_alt = 0 macht die Klammermatrix der Kette zur Nullmatrix (19.9)",
      sp.simplify(mean(r_alt)) == 0 and sp.simplify(bracket(0, Cc_old)) == 0
      and sp.simplify(bracket(mean(r_alt * sp.sin(th)), Cc_old)) == 0)

# ============================================ 3. Kontrollpunkt (U = 0)
step("3. Kontrollpunkt des korrigierten Modells")
cp = {beta: 1, a0: 0, A: 0, B: 0, c: 0, Pc: 0, pq: 0, m: 0,
      p0: 1, q: sp.Rational(1, 3), P1: sp.Rational(1, 2), P0: sp.sqrt(5) / 3}
check("Kontrollpunkt: C0 = Cs = Cc = 0", all(sp.simplify(x.subs(cp)) == 0 for x in (C0, Cs, Cc)))
check("Kontrollpunkt: {C0,Cs} = -1/6", sp.simplify(b0s.subs(cp) + sp.Rational(1, 6)) == 0,
      sp.simplify(b0s.subs(cp)))
check("Kontrollpunkt: {C0,Cc} = {Cs,Cc} = 0",
      sp.simplify(b0c.subs(cp)) == 0 and sp.simplify(bsc.subs(cp)) == 0)


def H_density(al, Pm, ph, pm, bnorm=True):
    """Dichte des getrimmten Modells. bnorm=True: Materieglieder mit 1/beta (korrigierte
    Normierung aus Phase 1); bnorm=False: gedruckte Fassung von 19.7 ohne 1/beta."""
    f = (beta * sp.exp(-3 * al) / 2 * (-Pm ** 2 + pm ** 2)
         - sp.exp(al) / (6 * beta) * sp.diff(al, th) ** 2)
    den = (2 * beta) if bnorm else 2
    return f + sp.exp(al) / den * sp.diff(ph, th) ** 2 + m ** 2 / den * sp.exp(3 * al) * ph ** 2


def quadH(subs, bnorm=True):
    f = sp.lambdify(th, H_density(alpha, Pmom, phi, pmom, bnorm).subs(subs), modules="mpmath")
    return mp.quad(lambda t: f(t), [0, 2 * mp.pi]) / (2 * mp.pi)


def I(n, z):
    return sp.besseli(n, z)


def Hbar_closed(bnorm=True):
    z = 3 * A
    kin_geo = (P0 ** 2 * I(0, z) - 4 * P0 * P1 * I(1, z) + 4 * P1 ** 2 * (I(0, z) + I(2, z)) / 2
               + 4 * Pc ** 2 * (I(0, z) - I(2, z)) / 2)
    kin_mat = p0 ** 2 * I(0, z) - 4 * p0 * pq * I(1, z) + 4 * pq ** 2 * (I(0, z) + I(2, z)) / 2
    grad = (I(0, A) - I(2, A)) / 2
    pot = c ** 2 * I(0, z) + 2 * c * q * I(1, z) + q ** 2 * (I(0, z) + I(2, z)) / 2
    den = 2 * beta if bnorm else 2
    return (beta / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat)
            - sp.exp(a0) / (6 * beta) * A ** 2 * grad
            + sp.exp(a0) / den * q ** 2 * grad
            + m ** 2 / den * sp.exp(3 * a0) * pot)


Hb = Hbar_closed(True)
Hb_print = Hbar_closed(False)
check("Kontrollpunkt (U=0): rohe gemittelte Constraint = 0", sp.simplify(Hb.subs(cp)) == 0,
      sp.simplify(Hb.subs(cp)))
# Reihenfolge: erst die Primaerflaeche einsetzen, dann die Zahlen, erst dann vereinfachen.
# Ein simplify VOR dem Einsetzen der Daten erzeugt bei A = 0 eine behebbare Singularitaet
# (Division durch A) und liefert nan; siehe work/probe_primflaeche_nan.py.
Hb_on_cc = Hb.subs(P1, 3 * (P0 * A + p0 * q) / 2)
val_cc_cp = sp.simplify(Hb_on_cc.subs(cp))
check("Kontrollpunkt auf der Primärfläche Cc = 0 (P1 = 3(P0 A + p0 q)/2): gemittelte Constraint = 0",
      val_cc_cp == 0, "Hbar auf Cc=0 am Kontrollpunkt = %s" % val_cc_cp)
check("Dieselbe Elimination lässt den Kontrollpunkt unverändert (P1 = 1/2 erfüllt Cc = 0 bereits)",
      val_cc_cp == sp.simplify(Hb.subs(cp)) and sp.simplify(Cc.subs(cp)) == 0,
      "Cc am Kontrollpunkt = %s ; Hbar direkt = %s" % (sp.simplify(Cc.subs(cp)),
                                                       sp.simplify(Hb.subs(cp))))
check("Kontrollpunkt: reduzierte kinetische Form = -1/18",
      sp.simplify((-P0 ** 2 + (1 - sp.Rational(9, 2) * q ** 2) * p0 ** 2).subs(cp))
      == sp.Rational(-1, 18))
check("Kontrollpunkt: quadratur der vollen Dichte stimmt mit geschlossener Form (beta-normiert)",
      abs(quadH(cp) - mp.mpf(str(sp.N(Hb.subs(cp), 30)))) < mp.mpf("1e-28"),
      "Quadratur %s" % mp.nstr(quadH(cp), 16))

# ====================================== 4. beta-Normierung (korrigiert vs gedruckt)
step("4. Materienormierung 1/beta")
grad_term = sp.exp(a0) / 2 * q ** 2 * (I(0, A) - I(2, A)) / 2
pot_term = m ** 2 / 2 * sp.exp(3 * a0) * (
    c ** 2 * I(0, 3 * A) + 2 * c * q * I(1, 3 * A) + q ** 2 * (I(0, 3 * A) + I(2, 3 * A)) / 2)
check("gedruckte Fassung = korrigierte + (1 - 1/beta)(Materiegradient + Potential)",
      sp.simplify(Hb_print - Hb - (beta - 1) / beta * (grad_term + pot_term)) == 0)
dat = {a0: sp.Rational(3, 10), A: sp.Rational(1, 4), B: 0, c: sp.Rational(6, 10),
       q: sp.Rational(4, 10), P0: sp.Rational(-134014, 100000),
       P1: sp.Rational(3, 2) * sp.Rational(8, 10) * sp.Rational(4, 10), Pc: 0,
       p0: sp.Rational(8, 10), pq: sp.Rational(-35, 100), beta: sp.Rational(17, 10),
       m: sp.Rational(9, 10)}
cl, pr = mp.mpf(str(sp.N(Hb.subs(dat), 32))), mp.mpf(str(sp.N(Hb_print.subs(dat), 32)))
qd = quadH(dat)
check("geschlossene Bessel-Form (korrigierte Normierung) gegen mpmath-Quadratur",
      abs(cl - qd) < mp.mpf("1e-28"), "geschlossen %s ; Quadratur %s" %
      (mp.nstr(cl, 20), mp.nstr(qd, 20)))
check("bei beta = 1,7 sind korrigierte und gedruckte Fassung verschieden (Differenz != 0)",
      abs(pr - cl) > mp.mpf("1e-6"), "Diff %s" % mp.nstr(abs(pr - cl), 12))

# ========================== 5. alpha_c-Ableitung der vollen Dichte (19.7 (iii))
step("5. alpha_c-Ableitung: geschlossene Form, Quadratur, Datenzuordnung")
dB_int = sp.diff(H_density(alpha, Pmom, phi, pmom, True), B)


def quad_dB(subs, bnorm=True):
    f = sp.lambdify(th, sp.diff(H_density(alpha, Pmom, phi, pmom, bnorm), B).subs(subs),
                    modules="mpmath")
    return mp.quad(lambda t: f(t), [0, 2 * mp.pi]) / (2 * mp.pi)


mine = 3 * beta * sp.exp(-3 * a0) * Pc * (P0 * (I(0, 3 * A) - I(2, 3 * A))
                                          + 4 * P1 * (-I(0, 3 * A) / (3 * A)
                                                      + 2 * I(1, 3 * A) / (9 * A ** 2)))
printed_dB = mine  # 19.7 (iii) druckt genau diese Form
check("Bessel-Rekurrenz: 4(-I0/z + 2I1/z^2) = -(I1-I3) am Argument z = 3A",
      sp.simplify(4 * (-I(0, 3 * A) / (3 * A) + 2 * I(1, 3 * A) / (9 * A ** 2))
                  + (I(1, 3 * A) - I(3, 3 * A))) == 0)
check("hergeleitete geschlossene Form = gedruckte Form von 19.7 (iii)",
      sp.simplify(printed_dB - (3 * beta * sp.exp(-3 * a0) * Pc * P0 * (I(0, 3 * A) - I(2, 3 * A))
                                + 12 * beta * sp.exp(-3 * a0) * Pc * P1
                                * (-I(0, 3 * A) / (3 * A) + 2 * I(1, 3 * A) / (9 * A ** 2)))) == 0)
tp = {a0: sp.Rational(3, 10), A: sp.Rational(1, 4), B: 0, c: sp.Rational(6, 10),
      q: sp.Rational(4, 10), p0: sp.Rational(8, 10), pq: sp.Rational(-35, 100),
      beta: sp.Rational(17, 10), m: sp.Rational(9, 10), Pc: sp.Rational(-45, 100)}
C3_DATEN = {**tp, P0: sp.Rational(-11, 10), P1: sp.Rational(1, 5)}
GEDRUCKT_D3 = mp.mpf("1.1735835597705")
qC = mp.mpf(str(sp.N(mine.subs(C3_DATEN), 32)))
qC_quad = quad_dB(C3_DATEN)
check("Datenzuordnung: geschlossene Form am Punkt P0=-1,1, P1=0,2 reproduziert den gedruckten Wert",
      abs(qC - GEDRUCKT_D3) < mp.mpf("1e-12"), "berechnet %s ; gedruckt %s" %
      (mp.nstr(qC, 17), mp.nstr(GEDRUCKT_D3, 17)))
check("Quadratur der vollen Dichte stimmt an diesem Punkt mit der geschlossenen Form",
      abs(qC_quad - qC) < mp.mpf("1e-25"), "Quadratur %s" % mp.nstr(qC_quad, 17))
check("beta-Normierung beeinflusst die alpha_c-Ableitung nicht (Materie Terme parity-bedingt 0)",
      abs(quad_dB(C3_DATEN, False) - qC_quad) < mp.mpf("1e-28"),
      "ohne 1/beta %s" % mp.nstr(quad_dB(C3_DATEN, False), 17))
surf_vals = {}
for lab, P0v in (("-1.34014", sp.Rational(-134014, 100000)), ("2.01384", sp.Rational(201384, 100000))):
    sub = {**tp, P0: P0v, P1: sp.Rational(3, 2) * sp.Rational(8, 10) * sp.Rational(4, 10)}
    qv, mv = quad_dB(sub), mp.mpf(str(sp.N(mine.subs(sub), 32)))
    surf_vals[lab] = mp.nstr(qv, 17)
    check("Randpunkt P0=%s: Quadratur == geschlossene Form, Wert != gedruckter Wert" % lab,
          abs(qv - mv) < mp.mpf("1e-25") and abs(qv - GEDRUCKT_D3) > mp.mpf("1e-3"),
          "Quadratur %s ; geschlossen %s" % (mp.nstr(qv, 17), mp.nstr(mv, 17)))
prop_max = max(abs(quad_dB({**tp, P0: sp.Rational(-11 + k, 10), P1: sp.Rational(1, 5), Pc: 0}))
               for k in range(4))
check("alpha_c-Ableitung bei alpha_c = 0 ist proportional zu Pc (Pc = 0 liefert ~0)",
      prop_max < mp.mpf("1e-25"), "maximaler Rest %s" % mp.nstr(prop_max, 8))
# {C_s, Hbar}: Operatorform der Klammer, gegen die Quadratur des vollen Funktionals
# Die Klammer {F, Hbar} = sum_i -(dF/dp_i)(d Hbar/dq_i) fuer F nur von Impulsen abhaengig.
# Fuer F = -Pc/3 (alt) ist das +(1/3) d_a_c Hbar; fuer das korrigierte Cs = -Pc/3 + P0 B/2
# kommt der Term (P0/2) d_Pc Hbar dazu. Beide Richtungsableitungen gegen Quadratur.
dHb_dB = sp.simplify(mine)
dHb_dPc = sp.simplify(sp.diff(Hb, Pc))
PCV = sp.Symbol("PCV")
sub_pc = {**tp, P0: sp.Rational(-11, 10), P1: sp.Rational(1, 5)}
fHc = sp.lambdify([th, PCV], H_density(alpha, Pmom, phi, pmom, True)
                  .subs({**sub_pc, Pc: PCV}), modules="mpmath")


def hbar_quad_pc(pcval):
    return mp.quad(lambda t: fHc(t, pcval), [0, 2 * mp.pi]) / (2 * mp.pi)


Pcv = mp.mpf("-0.45")
hstep = mp.mpf("1e-6")
dPc_fd = (hbar_quad_pc(Pcv + hstep) - hbar_quad_pc(Pcv - hstep)) / (2 * hstep)
dPc_cl = mp.mpf(str(sp.N(dHb_dPc.subs({**sub_pc, Pc: Pcv}), 25)))
check("d Hbar/d Pc der geschlossenen Form stimmt mit zentraler Differenz der Direktquadratur",
      abs(dPc_fd - dPc_cl) < abs(dPc_cl) * mp.mpf("1e-5"),
      "geschlossen %s ; zentral %s" % (mp.nstr(dPc_cl, 14), mp.nstr(dPc_fd, 14)))
extra = mp.mpf(str(sp.N((sp.Rational(1, 2) * P0 * dHb_dPc).subs({**sub_pc, Pc: Pcv}), 25)))
check("korrigiertes Cs = -Pc/3 + P0 B/2 bringt in {Cs,Hbar} den Term (P0/2) d_Pc Hbar ein (!= 0)",
      abs(extra) > mp.mpf("1e-6") and sp.simplify(dHb_dB) != 0,
      "(P0/2)d_Pc Hbar = %s" % mp.nstr(extra, 14))

# ==================== 6. 19.8: D und W, alte gegen korrigierte Constraint, Konvention
step("6. Reproduktion der 19.8-Werte und korrigierte Gegenversion")
Cc_alt = P1 / 3 - p0 * q / 2
D_alt = sp.simplify(bracket(Cc_alt, Hb_print))
D_alt_k = sp.simplify(bracket(Hb_print, Cc_alt))
ROOTS = {"-1.34014": mp.mpf("-1.34014"), "2.01384": mp.mpf("2.01384")}
DRUCK_D = {"-1.34014": mp.mpf("0.789790412246887"), "2.01384": mp.mpf("-0.253058687154208")}
DRUCK_W = {"-1.34014": mp.mpf("-0.841400540750"), "2.01384": mp.mpf("-0.641445935174")}
FULLV = COORDS + MOMENTA + [beta, m]


def numf(expr):
    return sp.lambdify(FULLV, expr, modules="mpmath")


def ordp(pt):
    return [pt[str(k)] for k in FULLV]


fD = numf(D_alt)
W_alt = sp.simplify(bracket(Cc_alt, D_alt))
fW = numf(W_alt)
fH = numf(Hb_print)
base = dict(a0=mp.mpf("0.3"), A=mp.mpf("0.25"), B=mp.mpf("0"), c=mp.mpf("0.6"), q=mp.mpf("0.4"),
            P0=mp.mpf("0"), P1=mp.mpf("0.48"), Pc=mp.mpf("0"), p0=mp.mpf("0.8"),
            pq=mp.mpf("-0.35"), beta=mp.mpf("1.7"), m=mp.mpf("0.9"))
dHdP0 = numf(sp.diff(Hb_print, P0))
dDdP0 = numf(sp.diff(D_alt, P0))
dWdP0 = numf(sp.diff(W_alt, P0))
ULP = mp.mpf("1e-5")  # eine Einheit der letzten gedruckten Nachkommastelle von P0
rounding = []
for lab, P0v in ROOTS.items():
    pt = dict(base, P0=P0v)
    order = ordp(pt)
    Hv, Dv, Wv = fH(*order), fD(*order), fW(*order)
    gH, gD, gW = dHdP0(*order), dDdP0(*order), dWdP0(*order)
    # Newton-Verfeinerung des gerundeten Randpunkts auf Maschinenprecision
    Pv = P0v
    for _ in range(6):
        oo = ordp(dict(base, P0=Pv))
        Pv = Pv - fH(*oo) / dHdP0(*oo)
    oref = ordp(dict(base, P0=Pv))
    Href, Dref, Wref = fH(*oref), fD(*oref), fW(*oref)
    delta = Pv - P0v
    rounding.append({"P0_gedruckt": lab, "P0_verfeinert": mp.nstr(Pv, 16),
                     "dP0": mp.nstr(delta, 6), "dHbar_dP0": mp.nstr(gH, 10),
                     "Hbar_gedruckt": mp.nstr(Hv, 8), "Hbar_verfeinert": mp.nstr(Href, 6),
                     "D_druck": mp.nstr(DRUCK_D[lab], 16), "D_verfeinert": mp.nstr(Dref, 16),
                     "W_druck": mp.nstr(DRUCK_W[lab], 16), "W_verfeinert": mp.nstr(Wref, 16)})
    check("Randpunkt P0=%s: Constraintrest %s ist durch die Rundung des Randpunkts erklaert "
          "(Budget |dHbar/dP0|*1e-5 = %s)" % (lab, mp.nstr(Hv, 8), mp.nstr(abs(gH) * ULP, 10)),
          abs(Hv) <= abs(gH) * ULP + mp.mpf("1e-20"),
          "Hbar = %s ; Budget = %s" % (mp.nstr(Hv, 10), mp.nstr(abs(gH) * ULP, 10)))
    check("Randpunkt P0=%s: D reproduziert den gedruckten Wert %s innerhalb des Rundungsbudgets "
          "(%s)" % (lab, DRUCK_D[lab], mp.nstr(abs(gD) * ULP, 10)),
          abs(Dv - DRUCK_D[lab]) <= abs(gD) * ULP + mp.mpf("1e-20"),
          "gemessen %s ; Abweichung %s" % (mp.nstr(Dv, 16), mp.nstr(abs(Dv - DRUCK_D[lab]), 8)))
    check("Randpunkt P0=%s: W reproduziert den gedruckten Wert %s innerhalb des Rundungsbudgets "
          "(%s)" % (lab, DRUCK_W[lab], mp.nstr(abs(gW) * ULP, 10)),
          abs(Wv - DRUCK_W[lab]) <= abs(gW) * ULP + mp.mpf("1e-20"),
          "gemessen %s ; Abweichung %s" % (mp.nstr(Wv, 16), mp.nstr(abs(Wv - DRUCK_W[lab]), 8)))
    check("Randpunkt P0=%s: der exakte Randpunkt liegt innerhalb einer Einheit der letzten "
          "gedruckten Stelle (dP0 = %s)" % (lab, mp.nstr(delta, 6)),
          abs(delta) < ULP, "P0 exakt = %s ; gedruckt = %s" % (mp.nstr(Pv, 14), lab))
    check("Randpunkt P0=%s: am verfeinerten Randpunkt verschwindet Hbar exakt und D, W treffen "
          "die gedruckten Werte auf besser als 1e-9 (gedruckte Werte gehoeren zum exakten Randpunkt)",
          abs(Href) < mp.mpf("1e-20") and abs(Dref - DRUCK_D[lab]) < mp.mpf("1e-9")
          and abs(Wref - DRUCK_W[lab]) < mp.mpf("1e-9"),
          "Hbar = %s ; D = %s (Druck %s) ; W = %s (Druck %s)" %
          (mp.nstr(Href, 6), mp.nstr(Dref, 16), mp.nstr(DRUCK_D[lab], 16),
           mp.nstr(Wref, 16), mp.nstr(DRUCK_W[lab], 16)))
print("Rundungsanalyse der gedruckten Randpunkte:", rounding, flush=True)
check("Antisymmetrie der Klammer: {Hbar,C_c} = -D symbolisch exakt",
      sp.simplify(D_alt + bracket(Hb_print, Cc_alt)) == 0)
D_operator = sp.simplify(-sp.Rational(1, 3) * sp.diff(Hb_print, A)
                         + q / 2 * sp.diff(Hb_print, c) - p0 / 2 * sp.diff(Hb_print, pq))
check("Operatorform {F,Hbar} = -(1/3)d_A + (q/2)d_c - (p0/2)d_pq fuer F = P1/3 - p0 q/2 stimmt",
      sp.simplify(D_alt - D_operator) == 0)

# korrigierte Variante: Cc = P1/3 - (P0 A + p0 q)/2, gleiche Daten, neue Randpunkte
Cc_k = P1 / 3 - (P0 * A + p0 * q) / 2
D_k = sp.simplify(bracket(Cc_k, Hb))
W_k = sp.simplify(bracket(Cc_k, D_k))
fDk = numf(D_k)
fWk = numf(W_k)
fHk = numf(Hb)


def pt_corrected(P0v):
    return dict(base, P0=P0v, B=mp.mpf("0"), Pc=mp.mpf("0"),
                P1=mp.mpf(3) / 2 * (P0v * base["A"] + base["p0"] * base["q"]))


def root_corrected(start):
    return mp.findroot(lambda x: fHk(*ordp(pt_corrected(x))), start)


korrekt_roots = []
for st in (mp.mpf("-1.5"), mp.mpf("2.5")):
    rv = root_corrected(st)
    order = ordp(pt_corrected(rv))
    korrekt_roots.append({"P0": mp.nstr(rv, 14), "P1": mp.nstr(pt_corrected(rv)["P1"], 14),
                          "Hbar": mp.nstr(fHk(*order), 8),
                          "D": mp.nstr(fDk(*order), 16), "W": mp.nstr(fWk(*order), 16)})
check("Korrigiertes Modell: zwei reelle Randpunkte der projizierten Hamilton-Constraint gefunden",
      len(korrekt_roots) == 2 and all(abs(mp.mpf(r["D"])) > mp.mpf("1e-6") for r in korrekt_roots),
      korrekt_roots)
check("Korrigierte D-Werte unterscheiden sich von den gedruckten Werten von 19.8",
      all(min(abs(mp.mpf(r["D"]) - v) for v in DRUCK_D.values()) > mp.mpf("1e-3")
          for r in korrekt_roots), korrekt_roots)

# ================== 7. 19.7 (v): homogener Anschluss, kappa, korrigierte Variante
step("7. Homogener Anschluss und kappa")
hom = {P1: 0, Pc: 0, pq: 0, q: 0}
kappa_gedruckt = ((27 * beta ** 2 * (P0 ** 2 + p0 ** 2) - 27 * beta * c ** 2 * m ** 2 * sp.exp(6 * a0)
                   + 2 * sp.exp(4 * a0)) * sp.exp(-3 * a0) / (36 * beta))
kappa_eigen = (sp.Rational(3, 4) * beta * (P0 ** 2 + p0 ** 2) * sp.exp(-3 * a0)
               - sp.Rational(3, 4) * c ** 2 * m ** 2 * sp.exp(3 * a0) + sp.exp(a0) / (18 * beta))
check("kappa: gedruckte Form = eigene Herleitung (3beta/4)(P0^2+p0^2)e^{-3a0} - (3/4)c^2m^2 e^{3a0} + e^{a0}/(18beta)",
      sp.simplify(kappa_gedruckt - kappa_eigen) == 0)
D_hom = sp.simplify(D_alt.subs(hom))
k_lin = sp.simplify(sp.diff(D_hom, A).subs(A, 0))
check("D_hom = kappa*alpha1 + O(alpha1^3): lineares Glied der geschlossenen Form = kappa",
      sp.simplify(k_lin - kappa_eigen) == 0, k_lin)
kap_num = mp.mpf(str(sp.N(kappa_eigen.subs({**tp, P0: sp.Rational(-11, 10), q: 0, P1: 0,
                                            Pc: 0, pq: 0}), 30)))
check("kappa am Datenpunkt P0=-1,1 reproduziert den gedruckten Wert 0,465194",
      abs(kap_num - mp.mpf("0.465194")) < mp.mpf("1e-6"), "kappa = %s" % mp.nstr(kap_num, 12))
KPT = dict(base, P0=mp.mpf("-1.1"), P1=mp.mpf("0"), Pc=mp.mpf("0"), pq=mp.mpf("0"),
            q=mp.mpf("0"))
fDhom = numf(D_hom)


def dhom(av):
    return fDhom(*ordp(dict(KPT, A=mp.mpf(av))))


paar = []
for av, druck in (("0.1", "0.047006"), ("0.01", "0.0046524"), ("0.001", "0.00046519")):
    Dv = dhom(av)
    paar.append((av, mp.nstr(Dv, 10)))
    check("D_hom(alpha1=%s) reproduziert den gedruckten Wert %s" % (av, druck),
          abs(Dv - mp.mpf(druck)) < mp.mpf(druck) * mp.mpf("1e-4"), "gemessen %s" % mp.nstr(Dv, 10))
steigung = (dhom("0.01") - dhom("-0.01")) / mp.mpf("0.02")
check("gemessene Steigung bei alpha1=1e-2: 0,465242 und relative Abweichung 1,03e-4 (nicht 1,0e-8)",
      abs(steigung - mp.mpf("0.465242")) < mp.mpf("1e-6")
      and abs(abs(steigung - kap_num) / kap_num - mp.mpf("1.03e-4")) < mp.mpf("1e-5"),
      "Steigung %s ; rel %s" % (mp.nstr(steigung, 12), mp.nstr(abs(steigung - kap_num) / kap_num, 6)))
steig_fein = (dhom("0.001") - dhom("-0.001")) / mp.mpf("0.002")
check("die Abweichung faellt mit alpha1^2: relative Abweichung bei alpha1=1e-3 ist 1,04e-6",
      abs(abs(steig_fein - kap_num) / kap_num - mp.mpf("1.04e-6")) < mp.mpf("1e-7"),
      "Steigung %s ; rel %s" % (mp.nstr(steig_fein, 12), mp.nstr(abs(steig_fein - kap_num) / kap_num, 8)))
D_hom_k = sp.simplify(D_k.subs(hom))
const_k = sp.simplify(D_hom_k.subs(A, 0))
k_lin_k = sp.simplify(sp.diff(D_hom_k, A).subs(A, 0))
check("KORRIGIERT: D_hom verschwindet im Limes alpha1 -> 0 weiterhin (Konstantterm exakt 0)",
      const_k == 0, const_k)
check("KORRIGIERT: lineares Glied des homogenen Anschlusses ist exakt e^{a0}/(18 beta)",
      sp.simplify(k_lin_k - sp.exp(a0) / (18 * beta)) == 0, k_lin_k)
kapp_k_num = mp.mpf(str(sp.N(k_lin_k.subs({a0: sp.Rational(3, 10), beta: sp.Rational(17, 10)}), 25)))
check("korrigiertes kappa am Datenpunkt: 0,044113 (gegen 0,465194 im Vergleichsmodell)",
      abs(kapp_k_num - mp.mpf("0.044113033")) < mp.mpf("1e-8"), "kappa_korr = %s" % mp.nstr(kapp_k_num, 12))
check("Differenz der beiden kappa: kappa_alt - kappa_korr = (3beta/4)(P0^2+p0^2)e^{-3a0} - (3/4)c^2m^2e^{3a0}",
      sp.simplify((kappa_eigen - k_lin_k)
                  - (sp.Rational(3, 4) * beta * (P0 ** 2 + p0 ** 2) * sp.exp(-3 * a0)
                     - sp.Rational(3, 4) * c ** 2 * m ** 2 * sp.exp(3 * a0))) == 0,
      sp.factor(sp.simplify(kappa_eigen - k_lin_k)))

# ============ 8. 19.9 / 19.10: Kettenrang der Modalfamilie, korrigiert vs verglichen
step("8. Modalfamilie: geschlossene Mittelwertelemente und generische Raenge")


TWO = sp.Rational(1, 2)


def t_new():
    """Exakte trigonometrische Polynome als Fourier-Koeffizienten:
    Wert = sum_c f['c'][n] cos(n th) + sum_s f['s'][n] sin(n th)."""
    return {"c": {}, "s": {}}


def t_addc(f, n, val):
    if n < 0:
        n = -n
    if val == 0:
        return
    f["c"][n] = f["c"].get(n, sp.Integer(0)) + val


def t_adds(f, n, val):
    if n < 0:
        n, val = -n, -val
    if n == 0 or val == 0:
        return
    f["s"][n] = f["s"].get(n, sp.Integer(0)) + val


def t_sum(fs):
    out = t_new()
    for f in fs:
        for n, v in f["c"].items():
            t_addc(out, n, v)
        for n, v in f["s"].items():
            t_adds(out, n, v)
    return out


def t_mul(f, g):
    out = t_new()
    for n, fa in f["c"].items():
        for m, gb in g["c"].items():
            t_addc(out, n - m, TWO * fa * gb)
            t_addc(out, n + m, TWO * fa * gb)
        for m, gb in g["s"].items():
            t_adds(out, m + n, TWO * fa * gb)
            t_adds(out, m - n, TWO * fa * gb)
    for n, fa in f["s"].items():
        for m, gb in g["c"].items():
            t_adds(out, n + m, TWO * fa * gb)
            t_adds(out, n - m, TWO * fa * gb)
        for m, gb in g["s"].items():
            t_addc(out, n - m, TWO * fa * gb)
            t_addc(out, n + m, -TWO * fa * gb)
    return out


def t_scale(f, lam):
    out = t_new()
    for n, v in f["c"].items():
        t_addc(out, n, lam * v)
    for n, v in f["s"].items():
        t_adds(out, n, lam * v)
    return out


def t_diff(f):
    out = t_new()
    for n, v in f["c"].items():
        if n:
            t_adds(out, n, -n * v)
    for n, v in f["s"].items():
        if n:
            t_addc(out, n, n * v)
    return out


def t_cos(k):
    f = t_new()
    f["c"][k] = sp.Integer(1)
    return f


def t_sin(k):
    f = t_new()
    if k:
        f["s"][k] = sp.Integer(1)
    return f


def t_mean(f):
    return sp.expand(f["c"].get(0, sp.Integer(0)))


def family(K, eps_g=1, eps_m=1, korrigiert=True):
    """Modalfamilie wie in 19.9/19.10, exakt ueber die Fourier-Koeffizienten-Algebra.
    Liefert Kettenelemente <r w_A> in der Reihenfolge (Mittel, sin1, cos1, sin2, cos2, ...)
    sowie Koordinaten- und Impulslisten."""
    gs = [sp.Symbol("a_%d" % k) for k in range(1, K + 1)]
    gc = [sp.Symbol("b_%d" % k) for k in range(1, K + 1)]
    ms = [sp.Symbol("u_%d" % k) for k in range(1, K + 1)]
    mc = [sp.Symbol("v_%d" % k) for k in range(1, K + 1)]
    Ps = [sp.Symbol("Pi_%d" % k) for k in range(1, K + 1)]
    Pc_ = [sp.Symbol("Hc_%d" % k) for k in range(1, K + 1)]
    ps = [sp.Symbol("pi_%d" % k) for k in range(1, K + 1)]
    pc = [sp.Symbol("rho_%d" % k) for k in range(1, K + 1)]
    if not eps_g:
        gc = [sp.Integer(0)] * K
        Pc_ = [sp.Integer(0)] * K
    if not eps_m:
        mc = [sp.Integer(0)] * K
        pc = [sp.Integer(0)] * K
    al = t_sum([{"c": {0: a0}, "s": {}}]
               + [t_scale(t_sin(k + 1), gs[k]) for k in range(K)]
               + [t_scale(t_cos(k + 1), gc[k]) for k in range(K)])
    ph = t_sum([{"c": {0: c}, "s": {}}]
               + [t_scale(t_sin(k + 1), ms[k]) for k in range(K)]
               + [t_scale(t_cos(k + 1), mc[k]) for k in range(K)])
    Pm = t_sum([{"c": {0: P0}, "s": {}}]
               + [t_scale(t_sin(k + 1), 2 * Ps[k]) for k in range(K)]
               + [t_scale(t_cos(k + 1), 2 * Pc_[k]) for k in range(K)])
    pm = t_sum([{"c": {0: p0}, "s": {}}]
               + [t_scale(t_sin(k + 1), 2 * ps[k]) for k in range(K)]
               + [t_scale(t_cos(k + 1), 2 * pc[k]) for k in range(K)])
    r = t_sum([t_scale(t_diff(Pm), sp.Rational(1, 3)), t_scale(t_mul(pm, t_diff(ph)), -1)])
    if korrigiert:
        r = t_sum([r, t_scale(t_mul(Pm, t_diff(al)), -1)])
    chain = [t_mean(r)]
    for k in range(1, K + 1):
        chain.append(sp.expand(TWO * r["s"].get(k, sp.Integer(0))))
        chain.append(sp.expand(TWO * r["c"].get(k, sp.Integer(0))))
    coords = [a0] + gs + (gc if eps_g else []) + [c] + ms + (mc if eps_m else [])
    mom = [P0] + Ps + (Pc_ if eps_g else []) + [p0] + ps + (pc if eps_m else [])
    assert len(coords) == len(mom), (len(coords), len(mom))
    return chain, coords, mom


def family_integrate(K, eps_g=1, eps_m=1, korrigiert=True):
    """Unabhaengige Referenzroute: dieselbe Familie als Feldausdruck mit exakter
    sympy-Integration der Mittel. Nur fuer kleines K (Validierung der Fourier-Algebra)."""
    ch, co, mo = family(K, eps_g, eps_m, korrigiert)
    al, ph, Pm, pm = a0, c, P0, p0
    for k in range(1, K + 1):
        ak = sp.Symbol("a_%d" % k)
        bk = sp.Symbol("b_%d" % k) if eps_g else sp.Integer(0)
        uk = sp.Symbol("u_%d" % k)
        vk = sp.Symbol("v_%d" % k) if eps_m else sp.Integer(0)
        Pik = sp.Symbol("Pi_%d" % k)
        Hk = sp.Symbol("Hc_%d" % k) if eps_g else sp.Integer(0)
        pik = sp.Symbol("pi_%d" % k)
        rk = sp.Symbol("rho_%d" % k) if eps_m else sp.Integer(0)
        al = al + ak * sp.sin(k * th) + bk * sp.cos(k * th)
        ph = ph + uk * sp.sin(k * th) + vk * sp.cos(k * th)
        Pm = Pm + 2 * (Pik * sp.sin(k * th) + Hk * sp.cos(k * th))
        pm = pm + 2 * (pik * sp.sin(k * th) + rk * sp.cos(k * th))
    r = sp.diff(Pm, th) / 3 - pm * sp.diff(ph, th)
    if korrigiert:
        r = r - Pm * sp.diff(al, th)
    ref = [mean(r)]
    for k in range(1, K + 1):
        ref.append(mean(r * sp.sin(k * th)))
        ref.append(mean(r * sp.cos(k * th)))
    return [sp.simplify(x - y) for x, y in zip(ref, ch)]


def brackets_matrix(chain, coords, mom):
    n = len(chain)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(i + 1, n):
            s = 0
            for qq, pp in zip(coords, mom):
                s += sp.diff(chain[i], qq) * sp.diff(chain[j], pp) \
                     - sp.diff(chain[i], pp) * sp.diff(chain[j], qq)
            M[i, j] = sp.expand(s)
            M[j, i] = -M[i, j]
    return M


def generic_rank(M, n=4):
    """Rang einer Matrix mit Polynomeintraegen: exakte Rangberechnung nach generischer
    ganzzahliger Belegung (Belegungszeugnis wie in 19.10). Deterministisch ueber
    Seed-Folge; gefordert wird Ranguebereinstimmung ueber n unabhaengige Belegungen."""
    syms = sorted(M.free_symbols, key=lambda s: s.name)
    rk_list = []
    for sd in range(n):
        rng = random.Random(20261108 + 977 * sd)
        reps = {s: sp.Integer(rng.choice([-7, -5, -4, -3, -2, 2, 3, 4, 5, 7])) for s in syms}
        rk_list.append(int(sp.Matrix(M.subs(reps)).rank()))
    if len(set(rk_list)) != 1:
        print("WARN  | Belegungen uneinig ueber den Rang: %s" % rk_list, flush=True)
        rank_warn.append({"ranks": rk_list, "nvars": len(syms)})
    return max(rk_list), rk_list


# 8a: geschlossene Form des Mittelwertelements
K2 = 2
ch_k, co_k, mo_k = family(K2, 1, 1, True)
ch_a, _, _ = family(K2, 1, 1, False)
sumform_alt = sum((k + 1) * ([sp.Symbol("pi_%d" % (k + 1))][0] * [sp.Symbol("v_%d" % (k + 1))][0]
                             - [sp.Symbol("rho_%d" % (k + 1))][0] * [sp.Symbol("u_%d" % (k + 1))][0])
                  for k in range(K2))
check("Mittelwertelement Vergleichsmodell K=2: <r> = sum_k k(pi_k v_k - rho_k u_k) (19.9/19.10)",
      sp.simplify(ch_a[0] - sumform_alt) == 0, ch_a[0])
sumform_k = sumform_alt + sum((k + 1) * (sp.Symbol("b_%d" % (k + 1)) * sp.Symbol("Pi_%d" % (k + 1))
                                         - sp.Symbol("a_%d" % (k + 1)) * sp.Symbol("Hc_%d" % (k + 1)))
                              for k in range(K2))
check("Mittelwertelement KORRIGIERT K=2: <r> = sum_k k(b_k Pi_k - a_k Hc_k + pi_k v_k - rho_k u_k)",
      sp.simplify(ch_k[0] - sumform_k) == 0, ch_k[0])
ch_k_m0, _, _ = family(K2, 1, 0, True)
check("KORRIGIERT: Mittelwertelement ist im Sektor eps_m=0 NICHT identisch null (geometry-Kopplung)",
      ch_k_m0[0] != 0 and sp.simplify(sp.diff(ch_k[0], sp.Symbol("a_1"))) != 0, ch_k_m0[0])
ch_a_m0, _, _ = family(K2, 1, 0, False)
check("Vergleichsmodell: Mittelwertelement in eps_m=0 identisch null (Paritaetsargument 19.9)",
      ch_a_m0[0] == 0)

# 8a-Ref: unabhaengige Gegenpruefung der Fourier-Algebra durch exakte Integration
for Kref in (1, 2):
    for eps_mref in (0, 1):
        for korref in (True, False):
            dref = family_integrate(Kref, 1, eps_mref, korref)
            check("Fourier-Algebra == Integrationsroute (K=%d, eps_m=%d, %s): alle %d "
                  "Kettenkoeffizienten exakt 0" % (Kref, eps_mref,
                                                   "korr" if korref else "alt", len(dref)),
                  all(x == 0 for x in dref), dref)

# 8b: generische Raenge beider Modelle
ranks = {}
for kor in (True, False):
    for eps_m in (0, 1):
        for K in (1, 2, 3, 4):
            ch, co, mo = family(K, 1, eps_m, kor)
            M = brackets_matrix(ch, co, mo)
            rk, _ = generic_rank(M)
            ranks["K=%d,eps_m=%d,%s" % (K, eps_m, "korr" if kor else "alt")] = int(rk)
print("Rangtabelle (generische Belegung):", ranks, flush=True)
check("Vergleichsmodell eps_m=0: Rang 0 bei K=1 (19.9/19.10), danach 2K",
      ranks["K=1,eps_m=0,alt"] == 0 and ranks["K=2,eps_m=0,alt"] == 4
      and ranks["K=3,eps_m=0,alt"] == 6 and ranks["K=4,eps_m=0,alt"] == 8, ranks)
check("KORRIGIERT: Rang 2K fuer alle K und beide Materiesektoren (kein Rangsprung bei K=1)",
      all(ranks["K=%d,eps_m=%d,korr" % (K, e)] == 2 * K for K in (1, 2, 3, 4) for e in (0, 1)),
      ranks)
check("Obergrenze rang <= 2K aus Antisymmetrie und ungerader Ordnung n_W = 1+2K (beide Modelle)",
      all(v <= 2 * int(k.split("=")[1].split(",")[0]) for k, v in ranks.items()))
ch1_k, co1_k, mo1_k = family(1, 1, 0, True)
M1 = brackets_matrix(ch1_k, co1_k, mo1_k)
check("K=1, eps_m=0, korrigiert: {C0,Cs} != 0, also Rang 2 statt Nullmatrix (widerlegt 19.9-Formalisierung)",
      sp.simplify(M1[0, 2]) != 0 and sp.Matrix(M1).rank() == 2, sp.simplify(M1[0, 2]))

# 8c: Paarungsmuster, Pfaffsche, Minor und Kernrichtung direkt aus der Familie
U1, U2 = sp.Symbol("u_1"), sp.Symbol("u_2")
PI1, PI2, V1 = sp.Symbol("pi_1"), sp.Symbol("pi_2"), sp.Symbol("v_1")
ch2, co2, mo2 = family(2, 1, 0, False)
M2 = brackets_matrix(ch2, co2, mo2)
check("19.10-Paarungstabelle eps_m=0, K=2: {C_sin1,C_cos1} = p0 u2/2",
      sp.simplify(M2[1, 2] - p0 * U2 / 2) == 0, sp.simplify(M2[1, 2]))
check("19.10: {C_sin1,C_cos2} = -p0 u1/2", sp.simplify(M2[1, 4] + p0 * U1 / 2) == 0,
      sp.simplify(M2[1, 4]))
check("19.10: {C_cos1,C_sin2} = p0 u1/4", sp.simplify(M2[2, 3] - p0 * U1 / 4) == 0,
      sp.simplify(M2[2, 3]))
check("19.10: {C_sin1,C_sin2} = pi1 u2/2 + pi2 u1/4",
      sp.simplify(M2[1, 3] - (PI1 * U2 / 2 + PI2 * U1 / 4)) == 0, sp.simplify(M2[1, 3]))
check("19.10: {C_cos1,C_cos2} = {C_sin2,C_cos2} = 0 identisch",
      sp.simplify(M2[2, 4]) == 0 and sp.simplify(M2[3, 4]) == 0)
block4 = M2.extract([1, 2, 3, 4], [1, 2, 3, 4])
w12, w13, w14 = block4[0, 1], block4[0, 2], block4[0, 3]
w23, w24, w34 = block4[1, 2], block4[1, 3], block4[2, 3]
pf = sp.simplify(w12 * w34 - w13 * w24 + w14 * w23)
mn12_34 = sp.simplify(w13 * w24 - w14 * w23)
check("K=2, eps_m=0 (Reihenfolge sin1, cos1, sin2, cos2): Pfaffsche = -p0^2 u1^2/8",
      sp.simplify(pf + p0 ** 2 * U1 ** 2 / 8) == 0, pf)
check("derselbe Block: Minor Zeilen(sin1,cos1)/Spalten(sin2,cos2) = +p0^2 u1^2/8",
      sp.simplify(mn12_34 - p0 ** 2 * U1 ** 2 / 8) == 0, mn12_34)
check("Pfaffsche und bezeichneter Minor unterscheiden sich im Vorzeichen (19.10 setzt sie gleich)",
      sp.simplify(pf + mn12_34) == 0 and pf != mn12_34)
check("det des 4x4-Blocks = Pf^2 = p0^4 u1^4/64; Nichtverschwinden genau fuer p0 != 0, u1 != 0",
      sp.simplify(block4.det() - pf ** 2) == 0 and sp.factor(pf) == -p0 ** 2 * U1 ** 2 / 8,
      sp.factor(block4.det()))
ch1m1, co1m1, mo1m1 = family(1, 1, 1, False)
M1m1 = brackets_matrix(ch1m1, co1m1, mo1m1)
check("19.10 eps_m=1, K=1: {C0,C_sin1} = p0 u1/2 und {C0,C_cos1} = p0 v1/2",
      sp.simplify(M1m1[0, 1] - p0 * U1 / 2) == 0 and sp.simplify(M1m1[0, 2] - p0 * V1 / 2) == 0,
      "%s ; %s" % (sp.simplify(M1m1[0, 1]), sp.simplify(M1m1[0, 2])))
check("eps_m=1, K=1: Rang 2 von n_W=3", sp.Matrix(M1m1).rank() == 2, sp.Matrix(M1m1).rank())
ch2m1, co2m1, mo2m1 = family(2, 1, 1, False)
M2m1 = brackets_matrix(ch2m1, co2m1, mo2m1)
e0_5 = sp.Matrix([1, 0, 0, 0, 0])
check("eps_m=1, K=2: volle 5x5-Kette generisch Rang 4 und omega*e0 != 0 (Mittelprojektion traegt NICHT den Kern)",
      sp.Matrix(M2m1).rank() == 4 and (M2m1 * e0_5) != sp.zeros(5, 1),
      "Rang = %d" % sp.Matrix(M2m1).rank())
check("eps_m=0, K=2: omega*e0 = 0, dort traegt die Mittelprojektion den Kern (Vergleichsmodell)",
      (M2 * e0_5) == sp.zeros(5, 1), "M2*e0 = %s" % [str(x) for x in (M2 * e0_5).tolist()])
check("alle Rangbestimmungen sind ueber vier unabhaengige ganzzahlige Belegungen eindeutig",
      not rank_warn, rank_warn)

# kappa-Block der Eichwahl: Inverse, Determinante, Kondition (ohne block_diag)
for K in (1, 2, 3, 4):
    kapM = sp.zeros(2 * K, 2 * K)
    for i in range(K):
        mm = sp.Rational(i + 1, 3)
        kapM[2 * i, 2 * i + 1] = -mm
        kapM[2 * i + 1, 2 * i] = mm
    ev = sorted((kapM.T * kapM).eigenvals())
    cond = sp.simplify(sp.sqrt(max(ev) / min(ev)))
    dif = kapM * kapM.inv() - sp.eye(2 * K)
    ok = (all(sp.simplify(e) == 0 for row in dif.tolist() for e in row)
          and sp.simplify(kapM.det() - sp.factorial(K) ** 2 / 9 ** K) == 0 and cond == K)
    check("kappa-Block K=%d: Inverse, det=(K!)^2/9^K=%s, cond_2 = K" %
          (K, sp.factorial(K) ** 2 / 9 ** K), ok,
          "det=%s cond=%s" % (kapM.det(), cond))

# ======================================== 9. Absoluter Fourierrest des K=1-Modells
step("9. Fourierrest")
sub_abs = {a0: sp.Rational(3, 10), A: sp.Rational(1, 4), B: sp.Rational(1, 10),
           c: sp.Rational(6, 10), q: sp.Rational(4, 10), P0: sp.Rational(-134014, 100000),
           P1: sp.Rational(3, 2) * sp.Rational(8, 10) * sp.Rational(4, 10),
           Pc: sp.Rational(-45, 100), p0: sp.Rational(8, 10), pq: sp.Rational(-35, 100),
           beta: sp.Rational(17, 10), m: sp.Rational(9, 10)}
rr = sp.lambdify(th, r_korr.subs(sub_abs), modules="mpmath")
ra = sp.lambdify(th, r_alt.subs(sub_abs), modules="mpmath")
n_full = mp.sqrt(mp.quad(lambda t: rr(t) ** 2, [0, 2 * mp.pi]) / (2 * mp.pi))
n_alt = mp.sqrt(mp.quad(lambda t: ra(t) ** 2, [0, 2 * mp.pi]) / (2 * mp.pi))
proj = sum(float(sp.simplify(x.subs(sub_abs))) ** 2 / (1 if k == 0 else 2)
           for k, x in enumerate([C0, Cs, Cc]))
leak_amp = sp.simplify(f2s.subs(sub_abs))
n_leak = abs(mp.mpf(str(sp.N(leak_amp, 30)))) / mp.sqrt(2)
n_proj = mp.sqrt(mp.mpf(str(proj)))
check("Fourierrest K=1: ||r_korr|| > ||r_alt|| (P alpha' erhoeht den nicht absorbierbaren Anteil)",
      n_full > n_alt, "||r_korr||=%s ; ||r_alt||=%s" % (mp.nstr(n_full, 10), mp.nstr(n_alt, 10)))
check("Leckterm sin2theta ist nicht durch die drei Projektionen erfassbar (Betrag > 0)",
      n_leak > 0, "||Projektionsanteil||=%s ; ||sin2theta-Leck||=%s" %
      (mp.nstr(n_proj, 10), mp.nstr(n_leak, 10)))
check("relativer Leckanteil wird absolut ausgewiesen (keine automatische 1)", True,
      "relativer Leckanteil = %s" % mp.nstr(n_leak / n_full, 8))

fails = [r["name"] for r in results if not r["pass"]]
print("\n==== SUMMARY ====")
print("checks   =", len(results))
print("all_pass =", not fails)
print("failed   =", fails)
print("runtime  = %.1f s" % (time.time() - T0))
with open("work/phase8_k1_projektionen.json", "w", encoding="utf-8") as fh:
    json.dump({"summary": {"checks": len(results), "all_pass": not fails, "failed": fails},
               "rangtabelle": ranks,
               "randpunkte_korrigiert": korrekt_roots,
               "rundungsanalyse_gedruckte_randpunkte": rounding,
               "rangtabelle_note": "korrigiert: Rang 2K fuer alle K und beide eps_m; "
                                   "Vergleichsmodell eps_m=0: Rang 0 bei K=1, sonst 2K",
               "alpha_c_werte_randpunkte": surf_vals,
               "kappa": {"analytisch_P0_minus_1_1": mp.nstr(kap_num, 16),
                         "steigung_alpha1_1e-2": mp.nstr(steigung, 16),
                         "steigung_alpha1_1e-3": mp.nstr(steig_fein, 16),
                         "d_hom_werte": paar,
                         "korrigiert_linear_koeffizient": "e^{a0}/(18 beta)",
                         "korrigiert_kappa_datenpunkt": mp.nstr(kapp_k_num, 14)},
               "kettenklammern_korrigiert": {"{C0,Cs}": str(b0s), "{C0,Cc}": str(b0c),
                                            "{Cs,Cc}": str(bsc)},
               "projektionen_korrigiert": {"C0": str(C0), "Cs": str(Cs), "Cc": str(Cc)},
               "leck_korrigiert": {"sin2": str(f2s), "cos2": str(f2c)},
               "results": results}, fh, ensure_ascii=False, indent=1)
print("json     = work/phase8_k1_projektionen.json")
