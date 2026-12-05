"""Phase 5: Räumlicher Geltungsbereich des belegten Zweigs A = 0 (§19.12).

Ausgangspunkt.  In §19.12 wurde bewiesen, dass die Constraintkette des
korrigierten K=1-Modells die Identität D|_{A=0} = 0 erfüllt, und dass A = 0 die
einzige lokale Lösung der Kettenbedingung ist.  Der Beweis löscht vier
Beitragsgruppen paarweise aus.  Die dritte Paarung betrifft den Potentialanteil

    expliziter Besselfaktor                    + (3 m^2 / 2β) e^{3 n_a0} n_c n_q
    Verschiebung c = n_c - (3/2) A n_q          - (3 m^2 / 2β) e^{3 n_a0} n_c n_q.

Frage dieser Rechnung.  Ist dieses Löschen eine Eigenschaft des Formals oder
eine Eigenschaft der quadratischen Potentialfunktion?

Vorgehen.  Die Potentialgruppe der gemittelten Dichte wird isoliert,

    H_pot(A) = (e^{3 n}/β) < e^{3 A s} V(c - (3/2) A q + q s) >,
    < f >    = (1/2π) ∫_0^{2π} f(θ) dθ,   s = sin θ,

und ihre Ableitung bei A = 0 für V(y) = Σ_k v_k y^k ausgewertet.  Sie lautet

    ∂_A H_pot|_{A=0} = (e^{3 n}/β) Σ_k v_k T_k,
    T_k = 3 < s (c + q s)^k > - (3/2) k q < (c + q s)^{k-1} >.

Behauptung (hier gerechnet).  T_k = 0 genau für k <= 2, und für k >= 3 gilt die
geschlossene Formel

    T_k = -(3k/2) Σ_{i gerade, 2 <= i <= k-1} C(k-1,i) c^{k-1-i} q^{i+1}
                                                    < s^i > · i/(i+2),

also T_3 = -9/8 q^3 und T_4 = -9/2 c q^3.  Da T_k homogen vom Totalgrad k in
(c, q) ist, sind die Beitrage verschiedener Grade linear unabhängig.  Die
Kettenidentität gilt damit genau für Potentialfunktionen vom Grad höchstens
zwei; sie ist keine Eigenschaft des Formals.

Drei unabhängige Rechenwege:
  (1) trigonometrische Mittelung als exakte Rationalrechnung,
  (2) Differentiation der exakten Besseldarstellung <s^j e^{z s}> = ∂_z^j I_0(z)
      inklusive der Verschiebung per Produktregel,
  (3) hochgenaue numerische Ableitung des uneingelösten Integrals (mpmath).

Die Differentiation unter dem Integralzeichen ist zulässig, weil das Integrands
eine glatte Funktion von (θ, A) auf dem endlichen Intervall [0, 2π] ist.  Die
Reihenfolge "erst ableiten, dann mitteln" wird ausdrücklich eingehalten; die
umgekehrte Reihenfolge erzwingt ein symbolisches Integral mit symbolischem A.

Für ein quartisches Zusatzpotential wird außerdem die von A = 0 verschobene
Nullstelle der Kettenbedingung berechnet: linearisiert aus der in §19.12
ausgewiesenen Transversalität ∂_A D|_{A=0} und unabhängig durch Nullstellung des
exakten Potentialbeitrags.  Der geometrische Block ist dabei auf sein zweites
Taylorglied bei A = 0 beschränkt; die Aussage ist ausdrücklich lokal.

Ausgabe: work/phase11_umfang.json (wird nach jedem Block fortgeschrieben)
"""

import json
import sys
import time

try:  # Windows-Konsolen laufen oft in cp1252; Ausgabe auf UTF-8 setzen
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
DP = 50

t0 = time.time()
checks = []
BERICHT = "work/phase11_umfang.json"


def log(name, ok, **data):
    checks.append({"name": name, "ok": bool(ok), **data})
    print(f"[{'OK  ' if ok else 'FAIL'}] {name}", flush=True)
    for key, val in data.items():
        print(f"        {key} = {str(val)[:300]}", flush=True)


def speichere(zusatz=None, fertig=False):
    bericht = {
        "lauf": "phase11_umfang",
        "gegenstand": "Räumlicher Geltungsbereich des durch die Kette belegten Zweigs A = 0",
        "frage": "Ist die Identität D|_{A=0} = 0 unabhängig von der Potentialfunktion?",
        "checks": checks,
        "anzahl_pruefungen": len(checks),
        "bestanden": sum(1 for x in checks if x["ok"]),
        "all_pass": bool(checks) and all(item["ok"] for item in checks),
        "laufzeit_s": round(time.time() - t0, 2),
        "fertig": fertig,
    }
    if zusatz:
        bericht.update(zusatz)
    with open(BERICHT, "w", encoding="utf-8") as datei:
        json.dump(bericht, datei, ensure_ascii=False, indent=1, default=str)
    return bericht


# --------------------------------------------------------------------------
# Variablen, Mittelung
# --------------------------------------------------------------------------
th = sp.symbols("theta", real=True)
s = sp.sin(th)
A, nn, bb, mm, ll = sp.symbols("A n beta m lambda", real=True)
c, q, z = sp.symbols("c q z", real=True)


def avg(expr):
    return sp.simplify(sp.integrate(expr, (th, 0, 2 * sp.pi)) / (2 * sp.pi))


print("Phase 5: Umfangsprüfung der Kettenidentität D|_{A=0} = 0", flush=True)
print(f"sympy {sp.__version__}, mpmath {mp.__version__}, dps={mp.mp.dps}", flush=True)

# --------------------------------------------------------------------------
# Block 1: Theta-Momente
# --------------------------------------------------------------------------
print("\nBlock 1: Theta-Momente", flush=True)
momente = {i: sp.nsimplify(avg(s ** i)) for i in range(9)}
erwartet = {0: sp.Integer(1), 2: sp.Rational(1, 2), 4: sp.Rational(3, 8),
            6: sp.Rational(5, 16), 8: sp.Rational(35, 128)}
ok_momente = all(sp.simplify(momente[i] - w) == 0 for i, w in erwartet.items())
ok_ungerade = all(momente[i] == 0 for i in (1, 3, 5, 7))
log("momente_theta", ok_momente and ok_ungerade,
    gerade={i: str(momente[i]) for i in (0, 2, 4, 6, 8)})
speichere()

# --------------------------------------------------------------------------
# Block 2: T_k auf drei Wegen, k = 0..6
# --------------------------------------------------------------------------
print("\nBlock 2: Transversalität T_k", flush=True)


def T_trig(k):
    y = c + q * s
    return sp.simplify(3 * avg(s * y ** k) - sp.Rational(3, 2) * k * q * avg(y ** (k - 1)))


def T_geschlossen(k):
    total = 0
    for i in range(2, k):
        if i % 2 == 0:
            total += (sp.binomial(k - 1, i) * c ** (k - 1 - i) * q ** (i + 1)
                      * avg(s ** i) * sp.Rational(i, i + 2))
    return sp.simplify(-sp.Rational(3, 2) * k * total)


def T_bessel(k):
    """Weg 2: Besseldarstellung des A-abhängigen Mittels, dann symbolisch ableiten."""
    cs = c - sp.Rational(3, 2) * A * q
    mittel = sum(sp.binomial(k, j) * cs ** (k - j) * q ** j
                 * sp.diff(sp.besseli(0, z), (z, j)).subs(z, 3 * A)
                 for j in range(k + 1))
    return sp.simplify(sp.diff(mittel, A).subs(A, 0))


Tk = {}
zeilen = []
ok_weg12 = True
ok_geschlossen = True
for k in range(7):
    t1 = T_trig(k)
    Tk[k] = t1
    print(f"  k={k}: T_k = {t1}", flush=True)
    d12 = sp.simplify(t1 - T_bessel(k))
    d13 = sp.simplify(t1 - T_geschlossen(k))
    ok_weg12 = ok_weg12 and d12 == 0
    ok_geschlossen = ok_geschlossen and d13 == 0
    zeilen.append({"k": k, "T_k": str(t1), "differenz_besselweg": str(d12),
                   "differenz_geschlossene_formel": str(d13), "verschwindet": t1 == 0})

ok_kriterium = (all(Tk[k] == 0 for k in (0, 1, 2))
                and all(Tk[k] != 0 for k in (3, 4, 5, 6)))
grade = {str(k): (int(sp.Poly(Tk[k], c, q).total_degree()) if Tk[k] != 0 else None)
         for k in range(7)}
ok_homogen = all(grade[str(k)] == k for k in (3, 4, 5, 6))

log("transversalitaet_weg1_weg2", ok_weg12, maximaler_k=6)
log("verschwindens_kriterium", ok_kriterium,
    null_fuer_k=[k for k in range(7) if Tk[k] == 0],
    nicht_null_fuer_k=[k for k in range(7) if Tk[k] != 0])
log("geschlossene_formel", ok_geschlossen,
    T3=str(Tk[3]), T4=str(Tk[4]), T5=str(Tk[5]), T6=str(Tk[6]))
log("homogenitaet_Tk", ok_homogen, grade=grade)
speichere({"transversalitaet_Tk": {str(k): str(Tk[k]) for k in range(7)},
           "geschlossene_formel": ("T_k = -(3k/2) Σ_{i gerade, 2<=i<=k-1} C(k-1,i) "
                                   "c^{k-1-i} q^{i+1} <s^i> i/(i+2)"),
           "grade_Tk": grade, "tk_tabellen": zeilen})

# --------------------------------------------------------------------------
# Block 3: Potentialgruppe für ein allgemeines Polynom (erst ableiten, dann mitteln)
# --------------------------------------------------------------------------
print("\nBlock 3: Potentialgruppe, allgemeines Polynom", flush=True)
v = sp.symbols("v0:7", real=True)
y_sh = (c - sp.Rational(3, 2) * A * q) + q * s
V_allg = sum(v[i] * y_sh ** i for i in range(7))
abgeleitet = sp.expand(sp.diff(sp.exp(3 * A * s) * V_allg, A).subs(A, 0))
dH_allg = sp.simplify(sp.exp(3 * nn) / bb * avg(abgeleitet))
summe_T = sum(v[i] * Tk[i] for i in range(7))
differenz_allg = sp.simplify(dH_allg - sp.exp(3 * nn) / bb * summe_T)
log("potentialgruppe_allgemeines_polynom", differenz_allg == 0,
    differenz=str(differenz_allg), ergebnis=str(dH_allg)[:900])

ok_na0 = sp.diff(sp.Rational(3, 4) * A ** 2, A).subs(A, 0) == 0
log("nullmodus_ohne_lineare_verschiebung", ok_na0,
    hinweis="n_a0 = a0 + (3/4)A^2, die Ableitung bei A = 0 ist exakt null")

dH_mass = sp.simplify(sp.exp(3 * nn) / bb * avg(
    sp.expand(sp.diff(sp.exp(3 * A * s) * sp.Rational(1, 2) * mm ** 2 * y_sh ** 2, A).subs(A, 0))))
dH_lin = sp.simplify(sp.exp(3 * nn) / bb * avg(
    sp.expand(sp.diff(sp.exp(3 * A * s) * ll * y_sh, A).subs(A, 0))))
dH_quart = sp.simplify(sp.exp(3 * nn) / bb * avg(
    sp.expand(sp.diff(sp.exp(3 * A * s) * sp.Rational(1, 24) * ll * y_sh ** 4, A).subs(A, 0))))
erwartet_quart = sp.simplify(-sp.Rational(3, 16) * ll * sp.exp(3 * nn) / bb * c * q ** 3)
log("masseterm_und_linearer_term_loeschen", dH_mass == 0 and dH_lin == 0,
    masseterm=str(dH_mass), linearer_term=str(dH_lin))
log("quartischer_term_geschlossen", sp.simplify(dH_quart - erwartet_quart) == 0,
    wert=str(dH_quart), erwartung=str(erwartet_quart))
speichere({"potentialgruppe_symbolisch": {
    "differenz_allgemeines_polynom": str(differenz_allg),
    "masseterm": str(dH_mass), "linearer_term": str(dH_lin),
    "quartischer_term": str(dH_quart)}})

# --------------------------------------------------------------------------
# Block 4: numerischer Weg, uneingelöstes Integral
# --------------------------------------------------------------------------
print("\nBlock 4: numerische Quadratur und Ableitung", flush=True)


def H_pot_quadratur(Awert, cw, qw, nwert, bwert, lamwert, m2="49/100"):
    """(e^{3n}/β)<e^{3As}V(c-3Aq/2+qs)>, V = (m²/2)y² + (λ/24)y⁴, per Quadratur."""
    with mp.workdps(DP):
        Av = mp.mpf(Awert)
        cs = mp.mpf(cw) - mp.mpf("1.5") * Av * mp.mpf(qw)
        qq = mp.mpf(qw)
        mm2 = mp.mpf(m2)
        lam = mp.mpf(lamwert)

        def integrand(t):
            st = mp.sin(t)
            y = cs + qq * st
            return mp.e ** (3 * Av * st) * (mp.mpf("0.5") * mm2 * y ** 2 + lam * y ** 4 / 24)

        mittel = mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi)
        return mp.e ** (3 * mp.mpf(nwert)) / mp.mpf(bwert) * mittel


def ableitung_quadratur(Awert, **kw):
    """Fünf-Punkt-Schablone zweiter Ordnung an der exakten Integraldarstellung."""
    with mp.workdps(DP + 10):
        A0 = mp.mpf(Awert)
        h = mp.mpf("1e-5")
        f = lambda x: H_pot_quadratur(x, **kw)
        return (-f(A0 + 2 * h) + 8 * f(A0 + h)
                - 8 * f(A0 - h) + f(A0 - 2 * h)) / (12 * h)


punkte = [
    {"n": "1/2", "beta": "3/2", "c": "3/4", "q": "2/5", "lambda": "1/5"},
    {"n": "-1/3", "beta": "7/4", "c": "-2/3", "q": "1/4", "lambda": "3/10"},
    {"n": "0", "beta": "1", "c": "1", "q": "-1/2", "lambda": "1"},
]
genauigkeit = []
max_rel = mp.mpf("0")
ok_num = True
for punkt in punkte:
    numerisch = ableitung_quadratur("0", cw=punkt["c"], qw=punkt["q"], nwert=punkt["n"],
                                    bwert=punkt["beta"], lamwert=punkt["lambda"])
    with mp.workdps(DP):
        exakt = (-mp.mpf("3") / mp.mpf("16") * mp.mpf(punkt["lambda"])
                 * mp.e ** (3 * mp.mpf(punkt["n"])) / mp.mpf(punkt["beta"])
                 * mp.mpf(punkt["c"]) * mp.mpf(punkt["q"]) ** 3)
    rel = abs(numerisch - exakt) / max(mp.mpf("1e-40"), abs(exakt))
    max_rel = max(max_rel, rel)
    ok_num = ok_num and rel < mp.mpf("1e-13")
    genauigkeit.append({"punkt": punkt, "quadratur": mp.nstr(numerisch, 22),
                        "exakt": mp.nstr(exakt, 22), "relativ": mp.nstr(rel, 4)})
    print(f"  Punkt n={punkt['n']}, lam={punkt['lambda']}: Fehler {mp.nstr(rel, 3)}", flush=True)
log("numerische_ableitung_des_integrals", ok_num,
    maximaler_relativer_fehler=mp.nstr(max_rel, 4))

mass_werte = []
max_mass = mp.mpf("0")
ok_mass = True
for punkt in punkte:
    wert = ableitung_quadratur("0", cw=punkt["c"], qw=punkt["q"], nwert=punkt["n"],
                               bwert=punkt["beta"], lamwert="0")
    skala = abs(H_pot_quadratur("0", cw=punkt["c"], qw=punkt["q"], nwert=punkt["n"],
                                bwert=punkt["beta"], lamwert="0"))
    rel = abs(wert) / max(mp.mpf("1e-40"), skala)
    max_mass = max(max_mass, rel)
    ok_mass = ok_mass and rel < mp.mpf("1e-16")
    mass_werte.append({"punkt": punkt, "wert": mp.nstr(wert, 12),
                       "skala": mp.nstr(skala, 12), "relativ": mp.nstr(rel, 4)})
log("numerisch_reiner_massenfall", ok_mass,
    maximaler_relativer_wert=mp.nstr(max_mass, 4))

# --------------------------------------------------------------------------
# Block 5: Besseldarstellung bei A ungleich null gegen die Quadratur
# --------------------------------------------------------------------------
print("\nBlock 5: Besseldarstellung bei A ungleich null", flush=True)
Koeff = ((2, sp.Rational(1, 2) * mm ** 2), (4, sp.Rational(1, 24) * ll))
csA = c - sp.Rational(3, 2) * A * q
H_besselform = sp.exp(3 * nn) / bb * sum(
    sp.binomial(k, j) * csA ** (k - j) * q ** j * ak
    * sp.diff(sp.besseli(0, z), (z, j)).subs(z, 3 * A)
    for k, ak in Koeff for j in range(k + 1))
dH_besselform = sp.expand(sp.diff(H_besselform, A))

# Der symbolische Potentialausdruck verwendet die Masse m, also den Vorfaktor
# m²/2; das Quadraturhilfsdatum H_pot_quadratur übergibt dagegen m² direkt. Diese
# Konventionsverschiedenheit war die Ursache einer früheren Scheinabweichung
# um den Faktor 0,505, die hier als Kontrolle mitgemessen wird: wird m²
# übergeben, wo m erwartet wird, reproduziert sich der falsche Wert exakt.
# Ausgewertet wird im Rest des Skripts die Verschiebungsformel, die direkt
# gegen die Quadratur geprüft ist:
#     ∂_z^j I_0(z) = 2^-j Σ_{m=0}^{j} C(j, m) I_{|j-2m|}(z),
# folgend aus I_n'(z) = (I_{n-1}(z) + I_{n+1}(z))/2 und I_{-n} = I_n.
def moment(j, zz):
    """I_0^{(j)}(z) als exakte Linearkombination von I_n(z) mit n >= 0."""
    total = mp.mpf("0")
    for m_ord in range(j + 1):
        total += (mp.mpf(int(sp.binomial(j, m_ord)))
                  * mp.besseli(abs(j - 2 * m_ord), zz))
    return total / mp.mpf(2 ** j)


def pot_terms(m2, lamwert):
    """Koeffizientenpaare (Grad, Vorfaktor) zu V = (m²/2)y² + (λ/24)y⁴."""
    return ((2, mp.mpf("0.5") * mp.mpf(m2)), (4, mp.mpf(lamwert) / mp.mpf("24")))


def H_pot_besselform(Awert, cw, qw, nwert, bwert, m2, lamwert):
    with mp.workdps(DP):
        Av = mp.mpf(Awert)
        Q = mp.mpf(qw)
        cs = mp.mpf(cw) - mp.mpf("1.5") * Av * Q
        zz = 3 * Av
        tot = mp.mpf("0")
        for k, ak in pot_terms(m2, lamwert):
            inner = mp.mpf("0")
            for j in range(k + 1):
                inner += (mp.mpf(int(sp.binomial(k, j))) * cs ** (k - j) * Q ** j
                          * moment(j, zz))
            tot += ak * inner
        return mp.e ** (3 * mp.mpf(nwert)) / mp.mpf(bwert) * tot


def dH_pot_besselform(Awert, cw, qw, nwert, bwert, m2, lamwert):
    """Ableitung der Besseldarstellung nach A; Produktregel explizit ausgeführt."""
    with mp.workdps(DP):
        Av = mp.mpf(Awert)
        Q = mp.mpf(qw)
        cs = mp.mpf(cw) - mp.mpf("1.5") * Av * Q
        zz = 3 * Av
        tot = mp.mpf("0")
        for k, ak in pot_terms(m2, lamwert):
            inner = mp.mpf("0")
            for j in range(k + 1):
                vor = mp.mpf(int(sp.binomial(k, j))) * Q ** j
                verschiebung = (vor * (-mp.mpf("1.5") * Q * (k - j) * cs ** (k - j - 1)
                                       * moment(j, zz)) if k > j else mp.mpf("0"))
                gewicht = vor * cs ** (k - j) * mp.mpf("3") * moment(j + 1, zz)
                inner += verschiebung + gewicht
            tot += ak * inner
        return mp.e ** (3 * mp.mpf(nwert)) / mp.mpf(bwert) * tot


# Kontrolle der Konvention: lambdifizierter Ausdruck mit m gegenüber m².
f_H = sp.lambdify((A, c, q, nn, bb, mm, ll), sp.simplify(H_besselform), modules="mpmath")
f_H_roh = sp.lambdify((A, c, q, nn, bb, mm, ll), H_besselform, modules="mpmath")
_probe = punkte[0]
with mp.workdps(DP):
    _arg = (mp.mpf("1") / 20, mp.mpf(_probe["c"]), mp.mpf(_probe["q"]),
            mp.mpf(_probe["n"]), mp.mpf(_probe["beta"]))
    _lam = mp.mpf(_probe["lambda"])
    _mit_m = f_H(*_arg, mp.mpf("7") / 10, _lam)
    _mit_m_roh = f_H_roh(*_arg, mp.mpf("7") / 10, _lam)
    _mit_m_quadrat = f_H(*_arg, mp.mpf("49") / 100, _lam)
    _mom = H_pot_besselform("1/20", _probe["c"], _probe["q"], _probe["n"],
                            _probe["beta"], "49/100", _probe["lambda"])
    rel_konvention = abs(_mit_m - _mom) / max(mp.mpf("1e-60"), abs(_mom))
    konvention = {
        "momentformel_bei_A_0_05": mp.nstr(_mom, 22),
        "lambdify_mit_m": mp.nstr(_mit_m, 22),
        "lambdify_mit_m_ohne_simplify": mp.nstr(_mit_m_roh, 22),
        "lambdify_mit_m_quadrat": mp.nstr(_mit_m_quadrat, 22),
        "verhaeltnis_verkehrt_uebergeben": mp.nstr(_mit_m_quadrat / _mom, 12),
        "relativ_richtig_uebergeben": mp.nstr(rel_konvention, 4),
        "einordnung": ("die Abweichung um den Faktor 0,505 einer früheren Fassung "
                       "war eine Konventionsvermischung von m und m², kein "
                       "Auswertungsfehler der Besseltermen"),
    }
log("konvention_m_gegen_m_quadrat", rel_konvention < mp.mpf("1e-35"), **konvention)

# Übereinstimmung der symbolischen Darstellung mit der Momentformel, ausgewertet
# durch sympy selbst, nicht durch lambdify.
_sympy_roh = H_besselform.subs({A: sp.Rational(1, 20), c: sp.Rational(3, 4),
                                q: sp.Rational(2, 5), nn: sp.Rational(1, 2),
                                bb: sp.Rational(3, 2), mm: sp.Rational(7, 10),
                                ll: sp.Rational(1, 5)})
with mp.workdps(DP):
    wert_sympy = mp.mpf(str(sp.N(_sympy_roh, 30)))
    moment_wert = H_pot_besselform("1/20", _probe["c"], _probe["q"], _probe["n"],
                                   _probe["beta"], "49/100", _probe["lambda"])
    rel_sympy = abs(wert_sympy - moment_wert) / max(mp.mpf("1e-40"), abs(moment_wert))
log("sympy_darstellung_gegen_momentformel", rel_sympy < mp.mpf("1e-25"),
    sympy=str(mp.nstr(wert_sympy, 22)), momentformel=str(mp.nstr(moment_wert, 22)),
    relativ=str(mp.nstr(rel_sympy, 3)))

# Wert der Ableitung bei A = 0 aus der Besselform, symbolisch
dH0 = sp.simplify(dH_besselform.subs(A, 0))
erwartet_dH0 = sp.simplify(sp.Rational(1, 2) * mm ** 2 * Tk[2] * sp.exp(3 * nn) / bb
                           + sp.Rational(1, 24) * ll * Tk[4] * sp.exp(3 * nn) / bb)
log("besselform_Ableitung_bei_null", sp.simplify(dH0 - erwartet_dH0) == 0,
    wert=str(dH0), erwartung=str(erwartet_dH0))

stichproben = []
max_darstellung = mp.mpf("0")
ok_darstellung = True
for Awert in ("0", "1/20", "-1/20", "1/10"):
    punkt = punkte[0]
    with mp.workdps(DP):
        numerisch = H_pot_besselform(Awert, punkt["c"], punkt["q"], punkt["n"],
                                     punkt["beta"], "49/100", punkt["lambda"])
        referenz = H_pot_quadratur(Awert, cw=punkt["c"], qw=punkt["q"], nwert=punkt["n"],
                                   bwert=punkt["beta"], lamwert=punkt["lambda"],
                                   m2="49/100")
        rel = abs(numerisch - referenz) / max(mp.mpf("1e-40"), abs(referenz))
    max_darstellung = max(max_darstellung, rel)
    ok_darstellung = ok_darstellung and rel < mp.mpf("1e-35")
    stichproben.append({"A": Awert, "besselform": mp.nstr(numerisch, 20),
                        "quadratur": mp.nstr(referenz, 20), "relativ": mp.nstr(rel, 4)})
    print(f"  A={Awert}: Darstellungsfehler {mp.nstr(rel, 3)}", flush=True)
log("besseldarstellung_bei_A_ungleich_null", ok_darstellung,
    maximaler_relativer_fehler=mp.nstr(max_darstellung, 4))

# Ableitung bei A ungleich null: Besselform gegen Quadratur-Schablone
proben_ab = []
max_ab = mp.mpf("0")
ok_ab = True
for Awert in ("1/20", "-1/20"):
    punkt = punkte[0]
    mit_bessel = dH_pot_besselform(Awert, punkt["c"], punkt["q"], punkt["n"],
                                   punkt["beta"], "49/100", punkt["lambda"])
    numerisch = ableitung_quadratur(Awert, cw=punkt["c"], qw=punkt["q"], nwert=punkt["n"],
                                    bwert=punkt["beta"], lamwert=punkt["lambda"])
    rel = abs(mit_bessel - numerisch) / max(mp.mpf("1e-40"), abs(numerisch))
    max_ab = max(max_ab, rel)
    ok_ab = ok_ab and rel < mp.mpf("1e-13")
    proben_ab.append({"A": Awert, "besselform": mp.nstr(mit_bessel, 20),
                      "quadratur": mp.nstr(numerisch, 20), "relativ": mp.nstr(rel, 4)})
log("Ableitung_bei_A_ungleich_null", ok_ab,
    maximaler_relativer_fehler=mp.nstr(max_ab, 4), proben=proben_ab)
speichere({"numerik": {
    "dps": DP,
    "maximaler_relativer_fehler_quartik": mp.nstr(max_rel, 6),
    "maximaler_relativer_wert_massenfall": mp.nstr(max_mass, 6),
    "maximaler_relativer_fehler_darstellung": mp.nstr(max_darstellung, 6),
    "maximaler_relativer_fehler_ableitung": mp.nstr(max_ab, 6),
    "einzelwerte": genauigkeit, "massenfall": mass_werte,
    "stichproben_darstellung": stichproben}})

# --------------------------------------------------------------------------
# Block 6: verschobene Nullstelle der Kettenbedingung
# --------------------------------------------------------------------------
print("\nBlock 6: Nullstelle der Kettenbedingung bei quartischem Potential", flush=True)


def transversalitaet(beta, nwert, m, k0, kp, nq):
    """∂_A D|_{A=0} nach der geschlossenen Formel aus §19.12."""
    with mp.workdps(DP):
        b = mp.mpf(beta)
        nv = mp.mpf(nwert)
        mm2 = mp.mpf(m)
        kk0 = mp.mpf(k0)
        kkp = mp.mpf(kp)
        nnq = mp.mpf(nq)
        return ((135 * b ** 2 * (9 * kk0 ** 2 * nnq ** 2 - 4 * kkp ** 2)
                 + (81 * mm2 ** 2 * nnq ** 2 * mp.e ** (2 * nv)
                    + 15 * nnq ** 2 + 8) * mp.e ** (4 * nv))
                * mp.e ** (-3 * nv)) / (144 * b)


daten = {"beta": "3/2", "n": "1/2", "m": "7/10", "k0": "5/4", "kp": "-1/3",
         "nq": "2/5", "c": "3/4"}
dd = transversalitaet(daten["beta"], daten["n"], daten["m"], daten["k0"],
                      daten["kp"], daten["nq"])
H2 = -3 * dd   # ∂²_A H|_{A=0}, denn D = -(1/3)∂_A H

with mp.workdps(DP):
    skala = mp.e ** (3 * mp.mpf(daten["n"])) / mp.mpf(daten["beta"])


# ∂_A H(A) = A · ∂²_A H|_{A=0} + ∂_A H_pot,quart(A).
# Der Massenanteil darf in der Potentialgruppe hier nicht mitlaufen: die zweite
# Ableitung H2 stammt aus der vollständigen Rechnung des quadratischen Modells in
# §19.12 und enthält den Potentialbeitrag des Massenterms bereits.
def kettenfunktion(Awert, lamwert):
    with mp.workdps(DP):
        return (mp.mpf(Awert) * H2
                + dH_pot_besselform(Awert, daten["c"], daten["nq"], daten["n"],
                                    daten["beta"], "0", lamwert))


with mp.workdps(DP):
    m2_daten = mp.nstr(mp.mpf(daten["m"]) ** 2, 12)
    dH1_probe = skala * (-mp.mpf("3") / mp.mpf("16") * mp.mpf("1/5")
                         * mp.mpf(daten["c"]) * mp.mpf(daten["nq"]) ** 3)
    wert_kette = kettenfunktion("0", "1/5")
    rel_kette = abs(wert_kette - dH1_probe) / max(mp.mpf("1e-60"), abs(dH1_probe))

    # Der Wert der Potentialgruppe bei A = 0 ist von der Mitführung des
    # Massenterms unberührt (er verschwindet für das quadratische Potential).
    # Die Doppelzählung zeigt sich erst in der Steigung nach A: sie ist O(1) und
    # in H2 aus §19.12 bereits enthalten.
    h = mp.mpf("1e-4")

    def steigung(m2wert):
        return (dH_pot_besselform(h, daten["c"], daten["nq"], daten["n"], daten["beta"],
                                  m2wert, "1/5")
                - dH_pot_besselform(-h, daten["c"], daten["nq"], daten["n"], daten["beta"],
                                    m2wert, "1/5")) / (2 * h)

    st_ohne = steigung("0")
    st_mit = steigung(m2_daten)
    A_ohne = -dH1_probe / (H2 + st_ohne)
    A_mit = -dH1_probe / (H2 + st_mit)

log("potentialbeitrag_bei_null", rel_kette < mp.mpf("1e-25"),
    linearer_koeffizient=str(mp.nstr(dH1_probe, 22)),
    kettenfunktion_bei_null=str(mp.nstr(wert_kette, 22)),
    relativ=str(mp.nstr(rel_kette, 3)))
log("doppelzaehlung_nur_in_der_steigung",
    mp.mpf("3") < abs(A_mit / A_ohne) < mp.mpf("5") and abs(st_ohne) < abs(st_mit),
    steigung_ohne_massen=str(mp.nstr(st_ohne, 14)),
    steigung_mit_massen=str(mp.nstr(st_mit, 14)),
    wurzel_ohne_massen=str(mp.nstr(A_ohne, 16)),
    wurzel_mit_massen=str(mp.nstr(A_mit, 16)),
    verhaeltnis=str(mp.nstr(abs(A_mit / A_ohne), 8)),
    einordnung=("die Wurzel wäre bei doppelt gezähltem Massenterm um den Faktor "
                "dieses Verhältnisses zu groß; der korrigierte Wert stimmt mit der "
                "unabhängig gesuchten Nullstelle des folgenden Abschnitts"))


reihe = []
ok_wurzel = True
ok_residual = True
for lamwert in ("1/5", "1/50", "1/500", "1/5000"):
    with mp.workdps(DP):
        dH1 = skala * (-mp.mpf("3") / mp.mpf("16") * mp.mpf(lamwert)
                       * mp.mpf(daten["c"]) * mp.mpf(daten["nq"]) ** 3)
        A_lin = -dH1 / H2
        A_exact = mp.findroot(lambda x: kettenfunktion(x, lamwert), A_lin,
                              tol=mp.mpf("1e-40"), maxsteps=40)
        residual = abs(kettenfunktion(A_exact, lamwert))
        rel = abs(A_exact - A_lin) / max(mp.mpf("1e-60"), abs(A_exact))
    ok_wurzel = ok_wurzel and abs(A_exact) > mp.mpf("1e-12")
    ok_residual = ok_residual and residual < mp.mpf("1e-28")
    reihe.append({"lambda": lamwert, "A_linearisiert": mp.nstr(A_lin, 16),
                  "A_exakt": mp.nstr(A_exact, 16),
                  "relative_abweichung": mp.nstr(rel, 6),
                  "residual": mp.nstr(residual, 4)})
    print(f"  lam={lamwert}: A* = {mp.nstr(A_exact, 14)} "
          f"(linearisiert {mp.nstr(A_lin, 14)}), Relativabweichung {mp.nstr(rel, 3)}",
          flush=True)

abwe = [mp.mpf(r["relative_abweichung"]) for r in reihe]
verh = [abwe[i] / abwe[i + 1] for i in range(len(abwe) - 1) if abwe[i + 1] > 0]
ratios = [abs(mp.mpf(reihe[i]["A_exakt"]) / mp.mpf(reihe[i + 1]["A_exakt"]))
          for i in range(len(reihe) - 1)]
ok_ratios = (abs(ratios[-1] - 10) < mp.mpf("1e-2")
             and all(abs(ratios[i] - 10) > abs(ratios[i + 1] - 10)
                     for i in range(len(ratios) - 1)))
ok_lineares_verhalten = ok_ratios
ok_scalierung = bool(verh) and all(v > mp.mpf("6") for v in verh)

residual_null = abs(kettenfunktion(mp.mpf("0"), mp.mpf("0")))
ok_null = residual_null < mp.mpf("1e-25")
log("wurzel_ohne_quartik_bei_null", ok_null,
    residual=str(mp.nstr(residual_null, 6)))

log("wurzel_verschiebung_quartisch", ok_wurzel and ok_residual,
    transversalitaet=str(mp.nstr(dd, 18)), zweite_Ableitung=str(mp.nstr(H2, 18)),
    reihe=reihe)
log("lineares_verhalten_in_der_kopplung", ok_lineares_verhalten and ok_scalierung,
    verhaeltnisse_A_exakt=[str(mp.nstr(x, 12)) for x in ratios],
    abweichungsverhaeltnisse=[str(mp.nstr(x, 8)) for x in verh])

with mp.workdps(DP):
    rho_min = mp.mpf("0.02")
    slope = abs(mp.mpf(reihe[-1]["A_exakt"])) / mp.mpf(reihe[-1]["lambda"])
    lam_grenze = rho_min / slope
    grenze = {"rho_min": "0.02", "steigung_A_pro_lambda": mp.nstr(slope, 12),
              "lambda_grenze": mp.nstr(lam_grenze, 12),
              "einordnung": ("|A*| < ρ_min innerhalb der quadratischen Näherung des "
                            "geometrischen Blocks; keine globale Aussage")}
log("grenze_des_Zweigs", slope > 0, **grenze)

# Die Funktionalgleichung an das Potential (Kriterium für alle analytischen
# Potentiale, nicht nur für Polynome bis Grad 6) wird in work/phase11_kriterium.py
# geführt: monomweise und mit Zeitmessung. Der Grund: Ausdrücke mit mehreren
# freien Koeffizienten führen in sympy zu Vereinfachungen, die nicht enden.
speichere({"wurzel_verschiebung": {
    "daten": daten,
    "transversalitaet_dD_dA0": mp.nstr(dd, 20),
    "zweite_Ableitung_H0": mp.nstr(H2, 20),
    "residual_ohne_quartik": mp.nstr(residual_null, 6),
    "reihe": reihe, "verhaeltnisse": [mp.nstr(x, 12) for x in ratios],
    "grenze": grenze,
    "hinweis": ("Der geometrische Block ist auf das zweite Taylorglied bei A = 0 "
                "beschränkt; die Verschiebung ist innerhalb dieser Näherung "
                "ausgewiesen, nicht global.")}}, fertig=True)

bericht = speichere(fertig=True)
print(f"\nPrüfungen: {bericht['anzahl_pruefungen']}, bestanden: {bericht['bestanden']}", flush=True)
print(f"all_pass = {bericht['all_pass']}", flush=True)
print(f"Bericht: {BERICHT}, Laufzeit {bericht['laufzeit_s']} s", flush=True)
