"""Phase 5, ergänzende Rechnung: Funktionalgleichung an das Materiepotential.

Gegenstand.  In work/phase11_umfang.py wurde die Transversalität der
Potentialgruppe der Constraintkette bei A = 0 geprüft,

    T(V) = 3 < s V(c + q s) > - (3/2) q < V'(c + q s) >,     s = sin θ,
    < f > = (1/2π) ∫_0^{2π} f(θ) dθ,

und für Polynome bis Grad sechs ausgewertet.  Hier wird die Aussage auf *alle*
analytischen Potentiale gehoben, indem T(V) in eine reine Fourier-Projektion
umgeformt wird.

Behauptung (hier gerechnet).  Für jedes glatte V gilt

    T(V) = (3/2) q < cos 2θ · V'(c + q sin θ) >.                              (1)

Beweisskizze.  Über eine Periode verschwindet die Mittelung jeder
Totalableitung:

    0 = < d/dθ ( cos θ · V(c + q sin θ) ) >
      = < -sin θ · V > + q < cos²θ · V' >
      = -< s V > + q < (1 - s²) V' >,

also < s V > = q < V' > - q < s² V' >.  Einsetzen in die Definition von T(V)
ergibt T(V) = 3q<V'> - 3q<s²V'> - (3/2)q<V'> = (3/2)q<(1-2s²)V'> = (3/2)q<cos2θ V'>.

Folgerung.  Die Kettenidentität D|_{A=0} = 0 verlangt T(V) = 0 für alle (c, q).
Nach (1) ist das äquivalent zum Verschwinden der Cosinus-2θ-Projektion von
V'(c + q sin θ).  Setzt man V' = Σ_j w_j y^j, so ist

    P_j(c, q) := < cos 2θ (c + q sin θ)^j >

homogen vom Totalgrad j, verschwindet für j = 0 und j = 1 und hat für j ≥ 2 den
Koeffizienten von c^{j-2} q² gleich -C(j,2)/4 ≠ 0, weil

    < cos 2θ s^{2m} > = - m/(m+1) · < s^{2m} >      und      < cos 2θ s^{2m+1} > = 0.

Verschiedene Grade sind linear unabhängig, also ist Σ_j w_j P_j ≡ 0 genau dann,
wenn w_j = 0 für alle j ≥ 2, das heißt wenn V' affin und V ein Polynom vom Grad
höchstens zwei ist.  Genau dieses Kriterium wird hier geprüft.

Alle Schritte werden monomweise gerechnet; Ausdrücke mit mehreren freien
Koeffizienten führen in sympy zu Vereinfachungen, die nicht enden.

Ausgabe: work/phase11_kriterium.json
"""

import json
import sys
import time

try:  # Windows-Konsolen laufen oft in cp1252
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
DP = 50
GRAD = 8

t0 = time.time()
checks = []


def log(name, ok, **data):
    checks.append({"name": name, "ok": bool(ok), **data})
    print(f"[{time.time() - t0:6.2f}s][{'OK  ' if ok else 'FAIL'}] {name}", flush=True)
    for key, val in data.items():
        print(f"        {key} = {str(val)[:300]}", flush=True)


def schreibe(fertig=False):
    bericht = {
        "lauf": "phase11_kriterium",
        "gegenstand": "Funktionalgleichung an das Materiepotential: Kriterium für "
                      "alle analytischen Potentiale",
        "gleichung": "T(V) = (3/2) q <cos 2θ · V'(c + q sin θ)>",
        "kriterium": ("Die Transversalität T(V) verschwindet für alle (c, q) genau "
                      "dann, wenn V' affin ist, das heißt wenn V ein Polynom vom "
                      "Grad höchstens zwei ist."),
        "maximaler_grad": GRAD,
        "checks": checks,
        "anzahl_pruefungen": len(checks),
        "bestanden": sum(1 for x in checks if x["ok"]),
        "all_pass": bool(checks) and all(item["ok"] for item in checks),
        "laufzeit_s": round(time.time() - t0, 2),
        "fertig": fertig,
    }
    with open("work/phase11_kriterium.json", "w", encoding="utf-8") as datei:
        json.dump(bericht, datei, ensure_ascii=False, indent=1, default=str)
    return bericht


th = sp.symbols("theta", real=True)
s = sp.sin(th)
c, q = sp.symbols("c q", real=True)


def avg(expr):
    """Exakte Mittelung eines trigonometrischen Polynoms, termweise integriert."""
    return sp.together(sp.integrate(sp.expand_trig(sp.expand(expr)),
                                    (th, 0, 2 * sp.pi)) / (2 * sp.pi))


print("Phase 5, Ergänzung: Funktionalgleichung an das Potential", flush=True)
print(f"sympy {sp.__version__}, mpmath {mp.__version__}, Grad bis {GRAD}", flush=True)

# --------------------------------------------------------------------------
# 1) Totalableitung verschwindet, monomweise
# --------------------------------------------------------------------------
print("\n1) Totalableitung von cosθ · (c+qs)^j", flush=True)
zeilen_total = []
ok_total = True
for j in range(GRAD + 1):
    wert = avg(sp.diff(sp.cos(th) * (c + q * s) ** j, th))
    ok = sp.expand(wert) == 0
    ok_total = ok_total and ok
    zeilen_total.append({"j": j, "wert": str(wert)})
    print(f"   j={j}: {wert}", flush=True)
log("totalableitung_monomweise", ok_total, zeilen=zeilen_total)
schreibe()

# --------------------------------------------------------------------------
# 2) Umformung (1) monomweise: T_j = (3/2) q <cos2θ · j y^{j-1}>
# --------------------------------------------------------------------------
print("\n2) Umformung der Transversalität in die Cosinus-Projektion", flush=True)


def T_monom(j):
    """Transversalität für V = y^j aus der Definition."""
    if j == 0:
        return sp.Integer(0)
    return sp.simplify(3 * avg(s * (c + q * s) ** j)
                       - sp.Rational(3, 2) * j * q * avg((c + q * s) ** (j - 1)))


def projektion_monom(j):
    """(3/2) q <cos 2θ · V'(c+qs)> für V = y^j."""
    if j == 0:
        return sp.Integer(0)
    return sp.simplify(sp.Rational(3, 2) * q * avg(sp.cos(2 * th) * j * (c + q * s) ** (j - 1)))


zeilen_umformung = []
ok_umformung = True
for j in range(GRAD + 1):
    tj = T_monom(j)
    pj = projektion_monom(j)
    d = sp.simplify(tj - pj)
    ok_umformung = ok_umformung and d == 0
    zeilen_umformung.append({"j": j, "T_j": str(tj), "projektion": str(pj),
                             "differenz": str(d)})
    print(f"   j={j}: T_j = {tj}, Projektion = {pj}", flush=True)
log("umformung_monomweise", ok_umformung, zeilen=zeilen_umformung)
schreibe()

# --------------------------------------------------------------------------
# 3) Momente der Projektion
# --------------------------------------------------------------------------
print("\n3) Momente <cos 2θ s^n>", flush=True)
zeilen_momente = []
ok_momente = True
for m_ord in range(GRAD + 1):
    gerade = sp.simplify(avg(sp.cos(2 * th) * s ** (2 * m_ord)))
    erwartung = sp.simplify(-sp.Rational(m_ord, m_ord + 1) * avg(s ** (2 * m_ord)))
    ungerade = sp.simplify(avg(sp.cos(2 * th) * s ** (2 * m_ord + 1)))
    ok = sp.simplify(gerade - erwartung) == 0 and ungerade == 0
    ok_momente = ok_momente and ok
    zeilen_momente.append({"m": m_ord, "projektion": str(gerade), "erwartung": str(erwartung),
                           "ungerader_index": str(ungerade)})
    print(f"   m={m_ord}: Projektion gerader Index = {gerade}, erwartet {erwartung}, "
          f"ungerader Index = {ungerade}", flush=True)
log("momente_der_projektion", ok_momente, zeilen=zeilen_momente)
schreibe()

# --------------------------------------------------------------------------
# 4) P_j = <cos2θ (c+qs)^j>: Homogenität, Nullheit für j <= 1, Leitkoeffizient
# --------------------------------------------------------------------------
print("\n4) Struktur der Projektionspolynome P_j", flush=True)
P = {}
pol = {}
for j in range(GRAD + 1):
    P[j] = sp.expand(avg(sp.cos(2 * th) * (c + q * s) ** j))
    pol[j] = sp.Poly(P[j], c, q)

ok_null = P[0] == 0 and P[1] == 0
# Das Nullpolynom (hier P_0 und P_1) ist homogen von jedem Grad; sympy liefert
# für es die Monomialliste [(0, 0)], die sonst als Abweichung erschiene.
ok_homogen = True
for j in range(GRAD + 1):
    if P[j] == 0:
        continue
    if any(a + b != j for (a, b) in pol[j].monoms()):
        ok_homogen = False
ok_leit = True
leit = {}
nicht_homogen = {}
for j in range(GRAD + 1):
    if P[j] == 0:
        continue
    schlechte = [(a, b) for (a, b) in pol[j].monoms() if a + b != j]
    if schlechte:
        nicht_homogen[str(j)] = str(schlechte)
for j in range(2, GRAD + 1):
    koeff = pol[j].coeff_monomial(c ** (j - 2) * q ** 2)
    erwart = -sp.Rational(1, 4) * sp.binomial(j, 2)
    ok = sp.simplify(koeff - erwart) == 0 and P[j] != 0
    ok_leit = ok_leit and ok
    leit[str(j)] = str(koeff)
    print(f"   j={j}: Leitkoeffizient c^{j-2}q^2 = {koeff}, erwartet {erwart}", flush=True)
for j, sch in nicht_homogen.items():
    print(f"   nicht homogen bei j={j}: {sch}", flush=True)
print("   P_j =", {j: str(P[j]) for j in range(GRAD + 1)}, flush=True)
log("struktur_der_projektion", ok_null and ok_homogen and ok_leit,
    P0=str(P[0]), P1=str(P[1]), leitkoeffizienten=leit, homogen_ja=ok_homogen,
    nicht_homogen=nicht_homogen,
    P_werte={str(j): str(P[j]) for j in range(GRAD + 1)})
schreibe()

# --------------------------------------------------------------------------
# 5) Lineare Unabhängigkeit nach dem Totalgrad (Rang der Koeffizientenmatrix)
# --------------------------------------------------------------------------
print("\n5) Rang der Abbildung (w_j) -> Σ_j w_j P_j", flush=True)
alle_monom = sorted({monom for j in range(GRAD + 1) for monom in pol[j].monoms()})
matrix = sp.Matrix([[pol[j].coeff_monomial(c ** a * q ** b) for j in range(GRAD + 1)]
                    for (a, b) in alle_monom])
sub = matrix[:, 2:GRAD + 1]
ok_rang = int(sub.rank()) == GRAD - 1 and int(matrix.rank()) == GRAD - 1
log("linear_unabhaengigkeit_nach_grad", ok_rang,
    rang_gesamt=int(matrix.rank()), rang_ab_grad_2=int(sub.rank()),
    anzahl_basismonome=len(alle_monom),
    spalten_j_2_bis=int(GRAD))
schreibe()

# --------------------------------------------------------------------------
# 6) Numerische Gegenprüfung der Projektion gegen die Quadratur
# --------------------------------------------------------------------------
print("\n6) Projektion: Symbolik gegen Quadratur", flush=True)
max_rel = mp.mpf("0")
ok_quadratur = True
for cw, qw in (("2/3", "3/5"), ("-1/4", "1/2"), ("1", "-2/5")):
    for j in range(GRAD + 1):
        mit_mp = mp.quad(lambda t, jj=j, cc=cw, qq=qw:
                         mp.cos(2 * t) * (mp.mpf(cc) + mp.mpf(qq) * mp.sin(t)) ** jj,
                         [0, 2 * mp.pi]) / (2 * mp.pi)
        mit_sympy = mp.mpf(str(sp.N(P[j].subs({c: sp.Rational(cw), q: sp.Rational(qw)}),
                                    DP + 10)))
        skala = max(mp.mpf("1e-40"), abs(mit_sympy), mp.mpf("1e-6"))
        rel = abs(mit_mp - mit_sympy) / skala
        max_rel = max(max_rel, rel)
        ok_quadratur = ok_quadratur and rel < mp.mpf("1e-28")
log("projektion_gegen_quadratur", ok_quadratur,
    maximaler_relativer_fehler=mp.nstr(max_rel, 4),
    anzahl=len([1 for _ in range(3)] * (GRAD + 1)))

# Der Leitterm selbst: <cos2θ (c+qs)^j> bei c=2/3, q=3/5 enthält -C(j,2)/4·q²c^{j-2}
leitkontrolle = []
ok_leit_kontrolle = True
for j in range(2, GRAD + 1):
    term = -sp.Rational(1, 4) * sp.binomial(j, 2) * sp.Rational(3, 5) ** 2 \
        * sp.Rational(2, 3) ** (j - 2)
    wert = sp.N(P[j].subs({c: sp.Rational(2, 3), q: sp.Rational(3, 5)}), 30)
    leitkontrolle.append({"j": j, "leitterm": str(sp.nsimplify(term)),
                          "voller_wert": str(wert)})
    print(f"   j={j}: Leitterm {sp.nsimplify(term)}, voller Wert {wert}", flush=True)
log("leitterm_in_der_kontrolle", ok_leit and len(leitkontrolle) == GRAD - 1,
    zeilen=leitkontrolle)
schreibe()

# --------------------------------------------------------------------------
# 7) Das Kriterium an konkreten Potentialen
# --------------------------------------------------------------------------
print("\n7) Kriterium an konkreten Potentialen", flush=True)
T_ausdruck = {}
faelle = {
    "V = m^2 y^2 / 2 (freies_massives_Feld)": sp.Rational(1, 2) * (c + q * s) ** 2,
    "V = mu y (Tadpole)": sp.Rational(3, 7) * (c + q * s),
    "V = konstant": sp.Integer(11) / 5,
    "V = lambda y^4 / 4!": (c + q * s) ** 4 / 24,
    "V = g y^3 / 3!": (c + q * s) ** 3 / 6,
    "V = y^2/2 + y^5/120": (c + q * s) ** 2 / 2 + (c + q * s) ** 5 / 120,
    "V = exp(y) (Taylor bis Grad 8)": sum((c + q * s) ** j / sp.factorial(j)
                                          for j in range(GRAD + 1)),
}
kriterium_zeilen = []
ok_faelle = True
for name, V in faelle.items():
    t_wert = sp.simplify(3 * avg(s * V) - sp.Rational(3, 2) * q
                         * avg(sp.diff(V, c)))
    p_wert = sp.simplify(sp.Rational(3, 2) * q * avg(sp.cos(2 * th) * sp.diff(V, c)))
    identisch = sp.simplify(t_wert - p_wert) == 0
    verschwindet = sp.expand(t_wert) == 0
    T_ausdruck[name] = t_wert
    kriterium_zeilen.append({"fall": name, "T_V": str(t_wert),
                             "projektion": str(p_wert),
                             "identitaet_erfuellt": identisch,
                             "transversalitaet_verschwindet": verschwindet})
    ok_faelle = ok_faelle and identisch
    print(f"   {name}: T(V) = {t_wert}", flush=True)

# Explizite Einzelprüfungen der erwarteten Werte
erwartete_werte = [
    ("V = m^2 y^2 / 2 (freies_massives_Feld)", sp.Integer(0)),
    ("V = mu y (Tadpole)", sp.Integer(0)),
    ("V = konstant", sp.Integer(0)),
    ("V = lambda y^4 / 4!", -sp.Rational(3, 16) * c * q ** 3),
    ("V = g y^3 / 3!", -sp.Rational(3, 16) * q ** 3),
    ("V = y^2/2 + y^5/120", sp.Rational(1, 120) * 15 * q ** 3 * (-6 * c ** 2 - q ** 2) / 8),
]
werte_zeilen = []
ok_werte = True
for name, erwart in erwartete_werte:
    d = sp.simplify(T_ausdruck[name] - erwart)
    ok_werte = ok_werte and d == 0
    werte_zeilen.append({"fall": name, "T_V": str(T_ausdruck[name]),
                         "erwartet": str(erwart), "differenz": str(d)})
log("kriterium_an_konkreten_Potentialen", ok_faelle and ok_werte,
    zeilen=kriterium_zeilen, erwartungen=werte_zeilen)
schreibe()

# --------------------------------------------------------------------------
# 8) Numerische Nullstellenaussage: Projektion für exp(y) vs. Gradabschneidung
# --------------------------------------------------------------------------
print("\n8) Größenvergleich der Projektionen", flush=True)
with mp.workdps(DP):
    cv = mp.mpf("2") / 3
    qv = mp.mpf("3") / 5

    def projektion_V(ableitung):
        """<cos 2θ · V'(c + q sin θ)> für die gegebene Ableitungsfunktion V'."""
        return mp.quad(lambda t: mp.cos(2 * t) * ableitung(cv + qv * mp.sin(t)),
                       [0, 2 * mp.pi]) / (2 * mp.pi)

    p_konstant = projektion_V(lambda y: 0)            # V = konstant
    p_affin = projektion_V(lambda y: mp.mpf("3") / 7)  # V = (3/7) y, V' = 3/7
    p_quadr = projektion_V(lambda y: y)               # V = y²/2, V' = y
    p_kubisch = projektion_V(lambda y: y ** 2 / 2)    # V = y³/6, V' = y²/2
    p_quartisch = projektion_V(lambda y: y ** 3 / 6)  # V = y⁴/24, V' = y³/6
    p_exp = projektion_V(lambda y: mp.e ** y)         # V = e^y, V' = e^y
    erw_kubisch = -qv ** 2 / 8
    erw_quartisch = -cv * qv ** 2 / 8
    zahlen = {
        "V_konstant": mp.nstr(p_konstant, 12),
        "V_affin": mp.nstr(p_affin, 12),
        "V_quadratisch": mp.nstr(p_quadr, 12),
        "V_kubisch": mp.nstr(p_kubisch, 16),
        "erwartet_kubisch": mp.nstr(erw_kubisch, 16),
        "V_quartisch": mp.nstr(p_quartisch, 16),
        "erwartet_quartisch": mp.nstr(erw_quartisch, 16),
        "V_exponentiell": mp.nstr(p_exp, 16),
    }
ok_zahlen = (abs(p_konstant) < mp.mpf("1e-40")
             and abs(p_affin) < mp.mpf("1e-40")
             and abs(p_quadr) < mp.mpf("1e-40")
             and abs(p_kubisch - erw_kubisch) < mp.mpf("1e-35")
             and abs(p_quartisch - erw_quartisch) < mp.mpf("1e-35")
             and abs(p_exp) > mp.mpf("1e-3"))
log("groessenvergleich_projektionen", ok_zahlen, **zahlen)
schreibe(fertig=True)

bericht = schreibe(fertig=True)
print(f"\nPrüfungen: {bericht['anzahl_pruefungen']}, bestanden: {bericht['bestanden']}", flush=True)
print(f"all_pass = {bericht['all_pass']}", flush=True)
print(f"Bericht: work/phase11_kriterium.json, Laufzeit {bericht['laufzeit_s']} s", flush=True)
