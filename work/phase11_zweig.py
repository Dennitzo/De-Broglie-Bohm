#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Phase 11 (Fortsetzung): gemeinsamer Zweig von H_A = 0 und H = 0 (§19.14).

Gegenstand.  Der wechselwirkende Zweig ist nicht die Nullstelle der Kette allein.
Auf Pi = 0 muss der vollstaendige gemittelte Hamilton-Constraint

    H(A, K0; z; lambda) = H_0(A, z) + lambda * H_1(A, z),
    V(y) = (m^2/2) y^2 + (lambda/24) y^4,

zusammen mit seiner A-Ableitung verschwinden.  Dieses Skript loest das Paar
H = 0 und H_A = 0 nach (A, K0), prueft die Jacobi-Probe des impliziten
Funktionensatzes, fuehrt C_eff bis lambda^2 durch stationaere Elimination von A
aus, misst die Reichweite des C^3-Kriteriums an V = exp(y) und haelt den
Rueckzug der Einsform (Gradient von A* und Hamilton-Fluss) fest.

Aufbau des Hamiltonians - ausschliesslich aus den in §19.12 belegten Stuecken:

  kanonische Transformation (erzeugende Funktion zweiten Typs), Sektor B = 0,
  Pc = 0 und Pi = 0:
      P0 = K0,  P1 = (3/2)(K0 A + k0 q),  p0 = k0,  p_q = k_p + (3/2) A K0,
      n_a0 = a0 + (3/4) A^2,  n_c = c + (3/2) A q,  n_q = q;
  Bessel-Geschlossenheit:
      I_j := I_j(3A)   fuer die Bloecke mit e^{-3 alpha} und e^{3 alpha},
      g(A) = (I_0(A) - I_2(A))/2 = <cos^2 theta e^{A sin theta}> fuer e^{alpha},
      <sin^i theta e^{3A sin theta}> = M_i(3A) mit
          M_0 = I_0,  M_1 = I_1,  M_2 = (I_0+I_2)/2,
          M_3 = (3 I_1 + I_3)/4,  M_4 = (3 I_0 + 4 I_2 + I_4)/8;
  Dichte:
      (beta/2) e^{-3 alpha}(-P^2 + p^2) - e^{alpha}/(6 beta)(alpha')^2
      + e^{alpha}/(2 beta)(phi')^2 + (1/beta) e^{3 alpha} V(phi),
      alpha = a0 + A sin theta,  phi = c + q sin theta,
      P = P0 - 2 P1 sin theta,   p = p0 - 2 p_q sin theta.

Der Faktor e^{-9A^2/4} der Potentialgruppe ist damit keine Zusatzannahme,
sondern e^{3 a0} = e^{3 n_a0 - (9/4) A^2}.  Er wird ausdruecklich als wirksam
nachgewiesen, indem dieselbe Rechnung mit und ohne diesen Faktor gefuehrt wird.

Zwei unabhaengige Wege:
  W1  geschlossene Besseldarstellung (symbolisch abgeleitet, hochgenau ausgewertet),
  W2  Direktquadratur der Dichte ueber theta, Ableitung nach A symbolisch unter
      dem Integral, aber ohne jeden Besselausdruck.

Ausgabe: work/phase11_zweig.json
Aufruf:  python work/phase11_zweig.py
"""
import json
import os
import sys
import time

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

import mpmath as mp
import sympy as sp

T0 = time.time()
CHECKS = []
BERICHT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phase11_zweig.json")


def check(name, ok, **data):
    ok = bool(ok)
    CHECKS.append({"name": name, "ok": ok, **data})
    print(("  ok   " if ok else "  FAIL ") + name, flush=True)
    for key, val in data.items():
        print("         {} = {}".format(key, str(val)[:260]), flush=True)


def speichere(zusatz=None, fertig=False):
    bericht = {
        "lauf": "phase11_zweig",
        "gegenstand": "Gemeinsame Loesung von H_A = 0 und H = 0, C_eff bis lambda^2, "
                      "Reichweite des C^3-Kriteriums, Rueckzug der Einsform (§19.14)",
        "wege": {"W1": "geschlossene Besseldarstellung",
                 "W2": "Direktquadratur der Dichte ueber theta"},
        "checks": CHECKS,
        "anzahl_pruefungen": len(CHECKS),
        "bestanden": sum(1 for c in CHECKS if c["ok"]),
        "all_pass": bool(CHECKS) and all(c["ok"] for c in CHECKS),
        "laufzeit_s": round(time.time() - T0, 1),
        "fertig": fertig,
    }
    if zusatz:
        bericht.update(zusatz)
    with open(BERICHT, "w", encoding="utf-8") as fh:
        json.dump(bericht, fh, ensure_ascii=False, indent=1, default=str)
    return bericht


# ---------------------------------------------------------------------------
# 0. Momente <sin^i theta e^{z sin theta}>
# ---------------------------------------------------------------------------
print("Block 0: Bessel-Momente gegen Quadratur", flush=True)
z = sp.Symbol("z", real=True)
B = lambda n: sp.besseli(n, z)                       # noqa: E731
MSYM = [B(0), B(1), (B(0) + B(2)) / 2,
        (3 * B(1) + B(3)) / 4, (3 * B(0) + 4 * B(2) + B(4)) / 8]

mp.mp.dps = 40
mom_fehlt = mp.mpf("0")
for i, ausdruck in enumerate(MSYM):
    fz = sp.lambdify(z, ausdruck, modules="mpmath")
    for zt in ("0", "1/4", "-2/3", "1"):
        zv = mp.mpf(zt.split("/")[0]) / (mp.mpf(zt.split("/")[1])
                                        if "/" in zt else mp.mpf("1"))
        gem = mp.quad(lambda t: mp.sin(t) ** i * mp.e ** (zv * mp.sin(t)),
                      [0, 2 * mp.pi]) / (2 * mp.pi)
        mom_fehlt = max(mom_fehlt, abs(gem - fz(zv)))
check("Momente M_0 bis M_4 stimmen mit der Quadratur", mom_fehlt < mp.mpf("1e-35"),
      maximaler_absoluter_fehler=mp.nstr(mom_fehlt, 4))

# ---------------------------------------------------------------------------
# 1. Symbolischer Hamiltonian in den transformierten Variablen
# ---------------------------------------------------------------------------
print("\nBlock 1: Hamiltonian aus Transformation und Bessel-Geschlossenheit", flush=True)

A, K0, na, nc, nq, k0, kp, lam, bb, mm = sp.symbols(
    "A K0 n_a0 n_c n_q k0 k_p lambda beta m", real=True)
th = sp.Symbol("theta", real=True)
s = sp.sin(th)

MI = [m.subs(z, 3 * A) for m in MSYM]
I0, I1, I2 = MI[0], MI[1], MI[2]
gA = (sp.besseli(0, A) - sp.besseli(2, A)) / 2       # <cos^2 * e^{A sin theta}>

a0 = na - sp.Rational(3, 4) * A ** 2
cO = nc - sp.Rational(3, 2) * A * nq
P0 = K0
P1 = sp.Rational(3, 2) * (K0 * A + k0 * nq)
p0 = k0
pq = kp + sp.Rational(3, 2) * A * k0      # folgt aus p_q = dG/dq = k_p + (3/2) k_0 A

kin_geo = P0 ** 2 * I0 - 4 * P0 * P1 * I1 + 4 * P1 ** 2 * MI[2]
kin_mat = p0 ** 2 * I0 - 4 * p0 * pq * I1 + 4 * pq ** 2 * MI[2]
pot2 = cO ** 2 * I0 + 2 * cO * nq * I1 + nq ** 2 * MI[2]
pot4 = sum(sp.binomial(4, i) * cO ** (4 - i) * nq ** i * MI[i] for i in range(5))

GRAD_TERME = sp.exp(a0) / (2 * bb) * (nq ** 2 - A ** 2 / 3) * gA
POTENZ = sp.exp(3 * a0) / bb * (mm ** 2 / 2 * pot2 + lam / 24 * pot4)
KIN = bb / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat)
H = KIN + GRAD_TERME + POTENZ

alpha = a0 + A * s
phi = cO + nq * s
# Konvention der Modenentwicklung (wie §19.12): P = P0 + 2 P1 sin theta und
# p = p0 + 2 p_q sin theta; damit tragt der kinetische Block <s e^{-3A s}> = -I_1.
Pf = P0 + 2 * P1 * s
pf = p0 + 2 * pq * s
dichte = (bb / 2 * sp.exp(-3 * alpha) * (-Pf ** 2 + pf ** 2)
          - sp.exp(alpha) / (6 * bb) * (A * sp.cos(th)) ** 2
          + sp.exp(alpha) / (2 * bb) * (nq * sp.cos(th)) ** 2
          + sp.exp(3 * alpha) / bb * (mm ** 2 / 2 * phi ** 2 + lam / 24 * phi ** 4))

# Strukturprobe: fuer lambda = 0 muss dH/dA bei A = 0 identisch verschwinden
# (das ist der Hauptsatz aus §19.12, D|_{A=0} = -(1/3) dH/dA|_{A=0} = 0).
STRUCT = sp.simplify(sp.factor(sp.diff(H, A).subs({A: 0, lam: 0})))
check("dH/dA|_{A=0} = 0 identisch fuer lambda = 0 (Hauptsatz §19.12)",
      STRUCT == 0, vereinfachter_ausdruck=str(STRUCT)[:200])

# Negativkontrolle: die in §19.12 gedruckte Fassung p_q = k_p + (3/2) A K_0
# verletzt dieselbe Identitaet. Sie ist aus G = ... + (3/2) k_0 q A + q k_p nicht
# ableitbar; richtig ist p_q = k_p + (3/2) A k_0.
pq_alt = kp + sp.Rational(3, 2) * A * K0
kin_mat_alt = p0 ** 2 * I0 - 4 * p0 * pq_alt * I1 + 4 * pq_alt ** 2 * MI[2]
H_alt = (bb / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat_alt)
         + GRAD_TERME + sp.exp(3 * a0) / bb * (mm ** 2 / 2
         * (cO ** 2 * I0 + 2 * cO * nq * I1 + nq ** 2 * MI[2]) + lam / 24 * pot4))
ALT = sp.simplify(sp.factor(sp.diff(H_alt, A).subs({A: 0, lam: 0})))
check("Negativkontrolle: p_q = k_p + (3/2) A K_0 verletzt dH/dA|_{A=0} = 0",
      ALT != 0, zurueckbleibender_ausdruck=str(ALT)[:220])

check("Potentialblock traegt exakt den Faktor e^{3 n_a0 - 9 A^2 / 4}",
      sp.simplify(sp.exp(3 * a0)
                  - sp.exp(3 * na) * sp.exp(-sp.Rational(9, 4) * A ** 2)) == 0,
      exponent=str(sp.exp(3 * a0).args[0]),
      umgeformt=str(sp.Rational(3, 1) * na - sp.Rational(9, 4) * A ** 2))

check("H ist exakt linear in lambda", sp.diff(H, lam, 2) == 0,
      zweite_lambda_Ableitung=str(sp.diff(H, lam, 2)))

probe = {na: sp.Rational(1, 5), A: sp.Rational(3, 10), nc: sp.Rational(-2, 7),
         nq: sp.Rational(1, 3), K0: sp.Rational(-7, 10), k0: sp.Rational(4, 5),
         kp: sp.Rational(3, 11), lam: sp.Rational(0), bb: sp.Rational(17, 10),
         mm: sp.Rational(9, 10)}
d1 = mp.mpf(sp.N(H.subs(probe), 30))
fd = sp.lambdify(th, dichte.subs(probe), modules="mpmath")
d2 = mp.quad(fd, [0, 2 * mp.pi]) / (2 * mp.pi)
check("W1 (Bessel) = W2 (Quadratur) an einem freien Punkt",
      abs(d1 - d2) < mp.mpf("1e-30"),
      w1=mp.nstr(d1, 24), w2=mp.nstr(d2, 24), differenz=mp.nstr(abs(d1 - d2), 4))

# ---------------------------------------------------------------------------
# 2. Datenpunkt, abgeleitete Funktionen, gemeinsame Loesung
# ---------------------------------------------------------------------------
print("\nBlock 2: gemeinsame Loesung von H = 0 und H_A = 0", flush=True)

ARG = (A, K0, na, nc, nq, k0, kp, lam, bb, mm)


def fun(expr):
    return sp.lambdify(ARG, expr, modules="mpmath")


fH = fun(H)
fHA = fun(sp.diff(H, A))
fHAA = fun(sp.diff(H, A, 2))
fHK0 = fun(sp.diff(H, K0))
fHAK0 = fun(sp.diff(H, A, K0))

VARSY = {"n_a0": na, "n_c": nc, "n_q": nq, "K0": K0, "k0": k0, "k_p": kp}
VAR = list(VARSY)
fHu = {v: fun(sp.diff(H, VARSY[v])) for v in VAR}
fHAu = {v: fun(sp.diff(H, A, VARSY[v])) for v in VAR}

mp.mp.dps = 50
BETA, MASS = mp.mpf("1.5"), mp.mpf("0.7")
NA, NC, NQ, K0D, KPD = (mp.mpf("0.5"), mp.mpf("0.75"), mp.mpf("0.4"),
                        mp.mpf("1.25"), -mp.mpf(1) / 3)


def ev(Av, Kv, lamv, kpv=None):
    kpx = KPD if kpv is None else kpv

    def g(f):
        return f(Av, Kv, NA, NC, NQ, K0D, kpx, lamv, BETA, MASS)
    return {"H": g(fH), "HA": g(fHA), "HAA": g(fHAA),
            "HK0": g(fHK0), "HAK0": g(fHAK0)}


def newton_pair(lamv, K_start):
    """Newton fuer F = (H, H_A) nach (A, K0) mit exakter Jacobi-Matrix."""
    Av, Kv = mp.mpf("0"), mp.mpf(K_start)
    for _ in range(100):
        e = ev(Av, Kv, lamv)
        det = e["HA"] * e["HAK0"] - e["HK0"] * e["HAA"]
        dA = -(e["HAK0"] * e["H"] - e["HK0"] * e["HA"]) / det
        dK = (e["HAA"] * e["H"] - e["HA"] * e["HA"]) / det
        Av, Kv = Av + dA, Kv + dK
        if abs(dA) < mp.mpf("1e-46") and abs(dK) < mp.mpf("1e-46"):
            break
    return Av, Kv, ev(Av, Kv, lamv)


def newton_A(lamv, kpv=None, start="0"):
    """Stationaere Elimination: H_A(A; z, lambda) = 0 bei festem z."""
    Av = mp.mpf(start)
    for _ in range(100):
        e = ev(Av, KF, lamv, kpv)
        d = -e["HA"] / e["HAA"]
        Av = Av + d
        if abs(d) < mp.mpf("1e-46"):
            break
    return Av


# freier Wert von K0 aus H(A=0) = 0 bei lambda = 0 (§19.12, H_hom)
SQ = -mp.mpf("9") / 2 * mp.mpf("25") / 16 * mp.mpf("4") / 25 \
     + mp.mpf("25") / 16 + 2 * (mp.mpf(1) / 9)
K0FREI = mp.sqrt(SQ + mp.e ** 2 * mp.mpf("0.16") / (2 * BETA ** 2)
                 + MASS ** 2 / BETA ** 2 * mp.e ** 3
                 * (mp.mpf("0.5625") + mp.mpf("0.08")))
e0 = ev(mp.mpf("0"), K0FREI, mp.mpf("0"))
check("freier Wert K0 aus H = 0 bei A = 0 und lambda = 0",
      abs(e0["H"]) < mp.mpf("1e-40"),
      K0=str(mp.nstr(K0FREI, 25)), residual=str(mp.nstr(abs(e0["H"]), 4)))

KF = K0FREI
loesungen = []
for lamr, lamname in ((mp.mpf("0"), "0"), (mp.mpf("0.2"), "1/5"),
                      (mp.mpf("0.02"), "1/50"), (mp.mpf("0.002"), "1/500")):
    Av, Kv, e = newton_pair(lamr, K0FREI)
    loesungen.append({"lambda": lamname, "A_stern": mp.nstr(Av, 16),
                      "K0": mp.nstr(Kv, 16), "H_AA": mp.nstr(e["HAA"], 16),
                      "W_HAA_ueber_9": mp.nstr(e["HAA"] / 9, 13),
                      "det_Jacobi": mp.nstr(e["HAA"] * e["HK0"], 8),
                      "residual_H": mp.nstr(abs(e["H"]), 4),
                      "residual_H_A": mp.nstr(abs(e["HA"]), 4)})
    print("   lam={:>6}: A* = {}, K0 = {}, W = {}, detJ = {}".format(
        lamname, mp.nstr(Av, 16), mp.nstr(Kv, 16), mp.nstr(e["HAA"] / 9, 13),
        mp.nstr(e["HAA"] * e["HK0"], 8)), flush=True)

ok_loesung = all(mp.mpf(x["residual_H"]) < mp.mpf("1e-40")
                 and mp.mpf(x["residual_H_A"]) < mp.mpf("1e-40")
                 and abs(mp.mpf(x["det_Jacobi"])) > mp.mpf("1e-3")
                 and mp.mpf(x["W_HAA_ueber_9"]) < 0 for x in loesungen)
check("gemeinsame Loesung H = 0 und H_A = 0 mit umkehrbarer Jacobi-Matrix",
      ok_loesung, loesungen=loesungen,
      hinweis="det D(H_A, H) = H_AA * dH/dK0, weil H_A am Punkt verschwindet")

# Zweiggeruest: Abweichung vom linearen Term (Steigung aus Block 3, dort symbolisch)
SLOPE = None  # wird in Block 3 gesetzt

# ---------------------------------------------------------------------------
# 3. Steigungsidentitaet und Rolle des Faktors e^{-9A^2/4}
# ---------------------------------------------------------------------------
print("\nBlock 3: Steigung A*'(0) und Faktor e^{-9A^2/4}", flush=True)

H1A_sym = sp.simplify(sp.diff(H, lam, A).subs({lam: 0, A: 0}))
erwartet = -3 * nc * nq ** 3 * sp.exp(3 * na) / (16 * bb)
check("H_{1,A}|_0 = -3 c q^3 e^{3n} / (16 beta) exakt",
      sp.simplify(H1A_sym - erwartet) == 0,
      wert=str(sp.simplify(H1A_sym)))

H0AA_sym = sp.simplify(sp.diff(H, A, 2).subs({lam: 0, A: 0}))
H0AA_DATEN = {na: sp.Rational(1, 2), nc: sp.Rational(3, 4),
              nq: sp.Rational(2, 5), k0: sp.Rational(5, 4),
              kp: sp.Rational(-1, 3), bb: sp.Rational(3, 2),
              mm: sp.Rational(7, 10), K0: K0FREI}
H0AA = mp.mpf(sp.N(H0AA_sym.subs(H0AA_DATEN), 30))
F = -3 * NC * NQ ** 3 * mp.e ** (3 * NA) / (16 * BETA)
steigung = -F / H0AA
SLOPE = steigung
check("Steigung A*'(0) = -H_{1,A}/H_{0,AA} ist negativ", steigung < 0,
      H_1_A=str(mp.nstr(F, 17)), H_0_AA=str(mp.nstr(H0AA, 17)),
      steigung=str(mp.nstr(steigung, 17)))

dev = [abs(mp.mpf(x["A_stern"]) - SLOPE * lamr)
       for x, lamr in ((loesungen[1], mp.mpf("0.2")), (loesungen[2], mp.mpf("0.02")),
                       (loesungen[3], mp.mpf("0.002")))]
verh = [dev[0] / dev[1], dev[1] / dev[2]]
check("Abweichung vom linearen Term skaliert wie lambda^2",
      all(abs(v - 100) < 4 for v in verh),
      steigung=str(mp.nstr(SLOPE, 17)),
      abweichungen=[mp.nstr(x, 5) for x in dev],
      verhaeltnisse=[mp.nstr(x, 6) for x in verh])

# derselbe Wert aus der Transversalformel von §19.12: H_AA = -3 dD/dA
TRANS = ((135 * BETA ** 2 * (9 * K0D ** 2 * NQ ** 2 - 4 * KPD ** 2)
          + (81 * MASS ** 2 * NQ ** 2 * mp.e ** (2 * NA) + 15 * NQ ** 2 + 8)
          * mp.e ** (4 * NA)) * mp.e ** (-3 * NA)) / (144 * BETA)
check("H_{0,AA} = -3 * dD/dA|_0 aus §19.12", abs(H0AA + 3 * TRANS) < mp.mpf("1e-28"),
      transversalitaet=str(mp.nstr(TRANS, 18)), H_0_AA=str(mp.nstr(H0AA, 18)))

# Faktor e^{-9A^2/4}: Potentialblock mit konstantem e^{3 n_a0}
POT_KONST = sp.exp(3 * na) / bb * (mm ** 2 / 2 * pot2 + lam / 24 * pot4)
H_ohne = KIN + GRAD_TERME + POT_KONST
fHAA_ohne = fun(sp.diff(H_ohne, A, 2))
HAA_mit = mp.mpf(loesungen[0]["H_AA"])
HAA_ohne = fHAA_ohne(mp.mpf("0"), mp.mpf(loesungen[0]["K0"]), NA, NC, NQ, K0D, KPD,
                     mp.mpf("0"), BETA, MASS)
check("Faktor e^{-9A^2/4} traegt wesentlich zu H_AA bei",
      abs(HAA_mit - HAA_ohne) > mp.mpf("1") and abs(HAA_mit / HAA_ohne) > mp.mpf("5"),
      H_AA_mit=str(mp.nstr(HAA_mit, 17)), H_AA_ohne=str(mp.nstr(HAA_ohne, 17)),
      beitrag=str(mp.nstr(HAA_mit - HAA_ohne, 12)),
      faktor_der_verschiebung=str(mp.nstr(HAA_mit / HAA_ohne, 6)))

# ---------------------------------------------------------------------------
# 4. C_eff bis lambda^2 durch stationaere Elimination von A
# ---------------------------------------------------------------------------
print("\nBlock 4: C_eff bis lambda^2", flush=True)

H00 = ev(mp.mpf("0"), KF, mp.mpf("0"))["H"]
H10 = ev(mp.mpf("0"), KF, mp.mpf("1"))["H"] - H00
L0 = H0AA
ceff = []
for lamr, lamname in ((mp.mpf("0.2"), "1/5"), (mp.mpf("0.02"), "1/50"),
                      (mp.mpf("0.002"), "1/500")):
    Av = newton_A(lamr)
    exakt = ev(Av, KF, lamr)["H"]
    formel = H00 + lamr * H10 - lamr ** 2 * F ** 2 / (2 * L0)
    ceff.append({"lambda": lamname, "A_stationaer": mp.nstr(Av, 14),
                 "C_eff_exakt": mp.nstr(exakt, 18),
                 "C_eff_formel": mp.nstr(formel, 18),
                 "differenz": mp.nstr(exakt - formel, 6),
                 "differenz_uber_lambda3": mp.nstr((exakt - formel) / lamr ** 3, 6)})
quot = [abs(mp.mpf(x["differenz_uber_lambda3"])) for x in ceff]
check("C_eff: Differenz exakt minus Formel skaliert wie lambda^3",
      max(quot) < 3 * min(quot),
      werte=ceff, F=str(mp.nstr(F, 17)), L=str(mp.nstr(L0, 17)),
      H_0_0=str(mp.nstr(H00, 17)), H_1_0=str(mp.nstr(H10, 17)))

# L(k_p) = H_{0,AA}(k_p) gegen die geschlossene Form
LPOLY = (12150000 * kp ** 2 - 6834375 - 63504 * sp.E ** 3 - 104000 * sp.E ** 2) \
    * sp.exp(-sp.Rational(3, 2)) / 720000
stich = []
for xpr in (sp.Rational(-1, 3), sp.Rational(1, 4), sp.Rational(-3, 5), sp.Integer(1)):
    xq = mp.mpf(xpr.p) / mp.mpf(xpr.q)
    gem = ev(mp.mpf("0"), KF, mp.mpf("0"), xq)["HAA"]
    ge = mp.mpf(sp.N(LPOLY.subs(kp, xpr), 30))
    stich.append({"k_p": str(xpr), "gemessen": mp.nstr(gem, 18),
                  "formel": mp.nstr(ge, 18), "differenz": mp.nstr(gem - ge, 4)})
check("L(k_p) = H_{0,AA}(k_p) stimmt mit der geschlossenen Form",
      all(abs(mp.mpf(x["differenz"])) < mp.mpf("1e-28") for x in stich), stichproben=stich)

L2 = sp.simplify(sp.diff(LPOLY, kp, 2))
L3 = sp.simplify(sp.diff(LPOLY, kp, 3))
check("zweite Ableitung von L ist (135/4) e^{-3/2}, dritte ist null",
      sp.simplify(L2 - sp.Rational(135, 4) * sp.exp(-sp.Rational(3, 2))) == 0 and L3 == 0,
      d2=str(L2), wert_d2=str(mp.nstr(mp.mpf(sp.N(L2, 25)), 10)), d3=str(L3))

# vierte Ableitung von 1/L nach k_p: Formel gegen Finite-Differenz
# Die Impulsabhaengigkeit von C_eff steckt in 1/L(k_p); L ist quadratisch in k_p,
# also sind vierte Ableitungen von L selbst null und nur die von 1/L tragen.
d4_formel = sp.N(sp.diff(1 / LPOLY, kp, 4).subs(kp, sp.Rational(-1, 3)), 25)


def d4(f, x, h):
    """Fuenf-Punkt-Formel der vierten Ableitung: (f0 - 4f1 + 6f2 - 4f3 + f4)/h^4.

    Fehlerterm -(h^2/6) f^(6); Richardson-Extrapolation ueber h und h/2 laesst
    ihn auf O(h^4) fallen.
    """
    return (f(x - 2 * h) - 4 * f(x - h) + 6 * f(x)
            - 4 * f(x + h) + f(x + 2 * h)) / h ** 4


with mp.workdps(60):
    linv = lambda x: ev(mp.mpf("0"), KF, mp.mpf("0"), x)["HAA"] ** -1  # noqa: E731
    x0 = -mp.mpf(1) / 3
    stencil = [mp.nstr(linv(x0 + mp.mpf(s)), 14)
               for s in ("-0.1", "-0.05", "0", "0.05", "0.1")]
    m1 = d4(linv, x0, mp.mpf("0.05"))
    m2 = d4(linv, x0, mp.mpf("0.025"))
    m3 = d4(linv, x0, mp.mpf("0.0125"))
rich = (16 * m2 - m1) / 15
rich2 = (16 * m3 - m2) / 15
d4f = mp.mpf(sp.N(d4_formel, 25))
check("vierte k_p-Ableitung von 1/L: Finite-Differenz bei der Formel",
      abs(rich2 - d4f) < abs(d4f) / 100,
      formel=str(mp.nstr(d4f, 12)), stencil_1_ueber_L=stencil,
      h0p05=str(mp.nstr(m1, 12)), h0p025=str(mp.nstr(m2, 12)),
      h0p0125=str(mp.nstr(m3, 12)), richardson=str(mp.nstr(rich, 12)),
      richardson_2=str(mp.nstr(rich2, 12)))

# Impulsabhaengigkeit des lambda^2-Anteils von C_eff
imp = []
for lamr, lamname in ((mp.mpf("0.2"), "1/5"), (mp.mpf("0.02"), "1/50")):
    def cex(x, lv=lamr):
        return ev(newton_A(lv, x), KF, lv, x)["H"]
    x0 = -mp.mpf(1) / 3
    punkte = []
    for s in ("-0.1", "-0.05", "0", "0.05", "0.1"):
        xq = x0 + mp.mpf(s)
        Aq = newton_A(lamr, xq)
        punkte.append({"k_p": mp.nstr(xq, 8), "A": mp.nstr(Aq, 10),
                       "C": mp.nstr(ev(Aq, KF, lamr, xq)["H"], 12)})
    with mp.workdps(60):
        g1 = d4(cex, x0, mp.mpf("0.02"))
        g2 = d4(cex, x0, mp.mpf("0.01"))
    gr = (16 * g2 - g1) / 15
    form = -lamr ** 2 * F ** 2 / 2 * d4f
    imp.append({"lambda": lamname, "messung_richardson": mp.nstr(gr, 10),
                "formel": mp.nstr(form, 10),
                "absolute_differenz": mp.nstr(abs(gr - form), 4),
                "relative_abweichung": mp.nstr(abs(gr - form) / abs(form), 6),
                "stencil": punkte})
rels = [mp.mpf(x["relative_abweichung"]) for x in imp]
check("Impulsabhaengigkeit des lambda^2-Anteils: Messung bei der Formel, "
      "Abweichung proportional zu lambda",
      rels[0] < mp.mpf("0.06") and rels[1] < rels[0] / 4
      and mp.mpf("5") < rels[0] / rels[1] < mp.mpf("16"),
      stichproben=imp,
      relative_abweichungen=[str(mp.nstr(r, 4)) for r in rels],
      verhaeltnis=str(mp.nstr(rels[0] / rels[1], 4)))

# ---------------------------------------------------------------------------
# 5. Reichweite des C^3-Kriteriums an V = exp(y)
# ---------------------------------------------------------------------------
print("\nBlock 5: T(V) fuer V = exp(y)", flush=True)

with mp.workdps(50):
    cc, qq = mp.mpf(2) / 3, mp.mpf(3) / 5

    # T(V) = 3 <s V(c+q s)> - (3/2) q <V'(c+q s)>; fuer V = exp(y) ist
    # V(c+q s) = V'(c+q s) = exp(c + q s).
    i1 = mp.quad(lambda t: mp.sin(t) * mp.e ** (cc + qq * mp.sin(t)),
                 [0, 2 * mp.pi]) / (2 * mp.pi)
    i2 = mp.quad(lambda t: mp.e ** (cc + qq * mp.sin(t)),
                 [0, 2 * mp.pi]) / (2 * mp.pi)
    T_exp = 3 * i1 - mp.mpf("1.5") * qq * i2
    T_grenz = -mp.mpf("3") / 16 * qq ** 3 * mp.e ** cc
    # Cosinus-Projektion (3/2) q <cos 2 theta V'(c + q sin theta)>
    proj = mp.mpf("1.5") * qq * mp.quad(lambda t: mp.cos(2 * t)
                                        * mp.e ** (cc + qq * mp.sin(t)),
                                        [0, 2 * mp.pi]) / (2 * mp.pi)
    # Referenz ueber die Exponentialdarstellung: <cos 2 theta e^{q sin theta}>
    # = I_2(i q)/i^2 = -I_2(i q); mit I_2(i q) = -i^2 I_2(q)... wird direkt
    # ueber die Reihe von I_2 und die Momente gebaut:
    ref_reihe = sum(1 / (mp.factorial(j) * mp.factorial(j + 2))
                    * (qq / 2) ** (2 * j + 2) for j in range(60))
    referenz = -mp.e ** cc * ref_reihe
    proj_ohne = proj / (mp.mpf("1.5") * qq)

check("T(exp y) ist nicht null; Grenzformel -(3/16) q^3 e^c auf 5 Prozent (o(q^3))",
      abs(T_exp) > mp.mpf("1e-3") and abs(T_exp - T_grenz) / abs(T_grenz) < mp.mpf("0.05"),
      T_exp=str(mp.nstr(T_exp, 18)), T_grenzformel=str(mp.nstr(T_grenz, 18)),
      quotient=str(mp.nstr(T_exp / T_grenz, 10)))
check("Cosinus-Projektion <cos 2 theta e^{c+q sin theta}> = -e^c I_2(q)",
      abs(proj_ohne - referenz) < mp.mpf("1e-40"),
      projektion_ohne_faktor=str(mp.nstr(proj_ohne, 18)),
      referenz=str(mp.nstr(referenz, 18)))
check("zwei Wege fuer T(exp y): Direktmittelung und Cosinus-Projektion", 
      abs(T_exp - proj) < mp.mpf("1e-40"),
      direkt=str(mp.nstr(T_exp, 18)), cosinus_projektion=str(mp.nstr(proj, 18)))

# ---------------------------------------------------------------------------
# 6. Rueckzug der Einsform: Gradient von A* und Hamilton-Fluss
# ---------------------------------------------------------------------------
print("\nBlock 6: Gradient von A* und Hamilton-Fluss", flush=True)

LAM = mp.mpf("0.2")
AS, KS, ES = newton_pair(LAM, K0FREI)
grad, fluss = {}, {}
for v in VAR:
    grad[v] = -fHAu[v](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS) / ES["HAA"]
fluss["n_a0"] = ES["HK0"]
fluss["K0"] = -fHu["n_a0"](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS)
fluss["n_c"] = fHu["k0"](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS)
fluss["k0"] = -fHu["n_c"](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS)
fluss["n_q"] = fHu["k_p"](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS)
fluss["k_p"] = -fHu["n_q"](AS, KS, NA, NC, NQ, K0D, KPD, LAM, BETA, MASS)
adot = sum(grad[v] * fluss[v] for v in VAR)
a_alt = NA - mp.mpf("0.75") * AS ** 2
c_alt = NC - mp.mpf("1.5") * AS * NQ

check("Rueckzug der Einsform: A* laeuft entlang des Flusses nicht auf null zurueck",
      abs(adot) > mp.mpf("1e-6"),
      gradient={v: mp.nstr(grad[v], 8) for v in VAR},
      fluss={v: mp.nstr(fluss[v], 8) for v in VAR},
      A_dot=str(mp.nstr(adot, 12)),
      a_0_alt=str(mp.nstr(a_alt, 20)), c_alt=str(mp.nstr(c_alt, 20)))

# ---------------------------------------------------------------------------
speichere({
    "daten": {"beta": "3/2", "n_a0": "1/2", "m": "7/10", "k0": "5/4",
              "k_p": "-1/3", "n_q": "2/5", "n_c": "3/4"},
    "probekonvention": {"p_q": "k_p + (3/2) A k_0",
                        "hinweis": "folgt aus p_q = dG/dq; mit A statt k_0 verletzt "
                                   "dH/dA|_{A=0} die Identitaet aus §19.12"},
    "freie_K0": mp.nstr(K0FREI, 25),
    "gemeinsame_loesungen": loesungen,
    "steigung": mp.nstr(SLOPE, 17),
    "C_eff": ceff,
    "punkt_lambda_1_5": {"A_stern": mp.nstr(AS, 17), "K0": mp.nstr(KS, 17),
                         "a_0_alt": mp.nstr(a_alt, 20), "c_alt": mp.nstr(c_alt, 20),
                         "gradient": {v: mp.nstr(grad[v], 12) for v in VAR},
                         "fluss": {v: mp.nstr(fluss[v], 12) for v in VAR},
                         "A_dot": mp.nstr(adot, 14)},
}, fertig=True)

n_ok = sum(1 for c in CHECKS if c["ok"])
print("\n%d/%d Pruefungen bestanden, all_pass=%s, Laufzeit %.1f s"
      % (n_ok, len(CHECKS), n_ok == len(CHECKS), time.time() - T0), flush=True)
sys.exit(0 if n_ok == len(CHECKS) else 1)
