"""Phase 3 (q3, quant_state): lokale Zustandsloesung der Constraintgleichung.

Gegenstand ist das in 19.13 gedruckte quantisierte Symbol des homogenen Zweigs

  H_q psi = -(hbar^2/2) (1/mu) sum_i d_i ( mu G^{ii} d_i psi ) + V psi,  i in {n, c, q}

mit G^{nn} = -beta e^{-3n}, G^{cc} = beta e^{-3n}(1 - 9q^2/2), G^{qq} = 2 beta e^{-3n},
mu = e^{9n/2}/(sqrt2 beta^{3/2} sqrt(1 - 9q^2/2)) und
V = e^n q^2/(4 beta) + m^2 e^{3n}(c^2 + q^2/2)/(2 beta).

Rechenorganisation. Die Cauchy-Daten sind gauessisch, psi = f * A mit
f = exp(-(c^2 + q^2)/(2 L^2)) und rationaler Amplitude A. Da f die Gleichung nur
durch die fest bekannten rationalen Terme stoert, wird der Operator exakt auf A
uebertragen:

  H_q(f A) = f * L[A],
  L[A] = -(hbar^2/2)[ G^{nn} A_,nn + G^{cc}(A_,cc - 2(c/L^2)A_,c + (c^2/L^4 - 1/L^2)A)
                      + G^{qq}(A_,qq - 2(q/L^2)A_,q + (q^2/L^4 - 1/L^2)A)
                      + b^n A_,n + b^q (A_,q - (q/L^2)A) ] + V A.

Diese Uebertragung wird EXAKT gegen die gedruckte Divergenzform gerechnet. Danach
laeuft die Rekursion auf den Taylor-Koeffizienten von A in x = n - n_* als reine
Koeffizientenarithmetik (keine Polynome in x, kein volles simplify).

Geprueft wird:

  Block 1  Nichcharakteristik: Koeffizient von d_n^2 ist +(hbar^2 beta/2)e^{-3n} > 0,
           d_c^2 und d_q^2 haben das Gegenzeichen; die Gleichung ist im n-Anteil
           wellentypisch. d_c^2 entaertet genau bei q^2 = 2/9.

  Block 2  Drift b^i = (1/mu)d_i(mu G^{ii}) erfuellt die gedruckten Werte; expandierte
           Form = Divergenzform am Testfeld; faktorisierter Operator L = gedruckte
           Divergenzform am Testfeld; Koeffizientenrekursion = Reihenarithmetik.

  Block 3  Cauchy-Kowalewska. Fuer analytische komplexe Daten psi| = f, d_n psi| = i w0 f
           bestimmt die Gleichung die Taylor-Koeffizienten eindeutig; Vorfaktor von
           A_{k+2} im Residual ist exakt (hbar^2 beta/2) e^{-3 n_*}(k+2)(k+1) ungleich null.
           Nach Einsetzen verschwinden die Residualkoeffizienten x^0..x^{KST-1}; der
           fuehrende ist nicht null. Mit allgemeinen Parametern bis Ordnung KST_A, mit
           rationaler Parameterbelegung bis Ordnung KST_B. Zusaetzlich: Exaktheit der
           Divergenzform auf der Anfangsflaeche, Polstruktur (q-Pole nur bei 1-9q^2/2),
           hbar-Nur-Geradheit, Quotiententest.

  Block 4  Exakte Stromidentitaet und Polarschreibung j^i = mu R^2 G^{ii} d_i S,
           Fuehrung v^i = G^{ii} d_i S ohne zusaetzliches hbar.

  Block 5  Gefuehrte Zwangsbedingung, numerisch unabhaengig mit mpmath (50 Stellen):
           Madelung-Zerlegung in Quanten-Hamilton-Jacobi-Zwangsfunktion C =
           (1/2)G^{ii}d_i S d_i S + V + Q und Kontinuitaetsgleichung; Skalengesetz des
           Residuals der lokalen Loesung ueber drei Schrittweiten; Stromidentitaet an der
           lokalen Loesung; exakte Ordnung der Stromdivergenz dieser Loesung durch eine
           rationale Punktprobe; Nichttrivialitaet am generischen Feld.
           Fuehrung der konstruierten Loesung auf n = n_* ist exakt normal zur Flaeche.
"""

import json
import sys
import time

import mpmath as mp
import sympy as sp

KST_A = 3                                                   # Ordnung mit freien Parametern
KST_B = int(sys.argv[1]) if len(sys.argv) > 1 else 7        # Ordnung mit Parameterbelegung

mp.mp.dps = 50
t0 = time.time()
ERG = []


def pruefe(name, ok, **daten):
    ERG.append({"name": name, "pass": bool(ok),
                "daten": {k: str(v)[:300] for k, v in daten.items()}})
    print(("  ok   " if ok else "  FEHLT ") + name, flush=True)
    for k, v in daten.items():
        print("         %s = %s" % (k, str(v)[:200]), flush=True)
    print("         [t = %.1f s]" % (time.time() - t0), flush=True)


def split_real(ak):
    """Zerlegung eines linear in I0 gebauten Ausdrucks in Real- und Imaginaerteil."""
    uu = sp.cancel((ak.subs(I0, 1) + ak.subs(I0, -1)) / 2)
    vv = sp.cancel((ak.subs(I0, 1) - ak.subs(I0, -1)) / 2)
    return uu, vv


# ---------------------------------------------------------------- Modell
x, c, q = sp.symbols("x c q", real=True)              # x = n - n_*
nstar, L, w0 = sp.symbols("n_star L omega_0", positive=True)
beta, m, hbar = sp.symbols("beta m hbar", positive=True)
I0 = sp.Symbol("I0")                                  # formale Einheitsimaginariaet

n = x + nstar
D = 1 - sp.Rational(9, 2) * q ** 2

mu = sp.exp(sp.Rational(9, 2) * n) / (sp.sqrt(2) * beta ** sp.Rational(3, 2) * sp.sqrt(D))
Gnn = -beta * sp.exp(-3 * n)
Gcc = beta * sp.exp(-3 * n) * D
Gqq = 2 * beta * sp.exp(-3 * n)
Vpot = sp.exp(n) * q ** 2 / (4 * beta) + m ** 2 * sp.exp(3 * n) * (c ** 2 + q ** 2 / 2) / (2 * beta)
GG = [Gnn, Gcc, Gqq]
KD = [x, c, q]
f0 = sp.exp(-(c ** 2 + q ** 2) / (2 * L ** 2))        # ganz, nirgends null


def Hq_div(psi):
    """Gedruckte Divergenzform des Operators (exakt)."""
    return (-hbar ** 2 / 2
            * sum(sp.diff(mu * GG[i] * sp.diff(psi, KD[i]), KD[i]) for i in range(3)) / mu
            + Vpot * psi)


# ------------------------------------------------- Block 1: Nichcharakteristik
print("\nBlock 1: Nichcharakteristik der Flaeche n = n_*", flush=True)
a2n = sp.simplify(-hbar ** 2 / 2 * Gnn)
a2c = sp.simplify(-hbar ** 2 / 2 * Gcc)
a2q = sp.simplify(-hbar ** 2 / 2 * Gqq)

pruefe("Koeffizient von d_n^2 ist +(hbar^2 beta/2) e^{-3n}, also positiv und ungleich null",
       sp.simplify(a2n - hbar ** 2 * beta / 2 * sp.exp(-3 * n)) == 0
       and a2n.is_positive is True, koeff=a2n)
pruefe("Vorzeichenstruktur: d_c^2 und d_q^2 stehen entgegen gesetzt zu d_n^2 (wellentypisch in n)",
       sp.simplify(a2q + 2 * a2n) == 0 and sp.simplify(a2c + a2n * D) == 0
       and a2q.is_negative is True,
       verhaeltnis_d2q=sp.simplify(a2q / a2n), verhaeltnis_d2c=sp.simplify(a2c / a2n))
pruefe("Hauptymbol auf der Konormalrichtung dn: G^{nn}(dn,dn) = -beta e^{-3n} ungleich null",
       sp.simplify(-Gnn - beta * sp.exp(-3 * n)) == 0, koeff=Gnn)
pruefe("Koeffizient von d_c^2 entaertet genau auf 1 - 9q^2/2 = 0, d. h. q^2 = 2/9",
       sp.simplify(a2c + hbar ** 2 * beta / 2 * sp.exp(-3 * n) * D) == 0
       and sp.simplify(sp.solve(sp.Eq(D, 0), q)[0] ** 2 - sp.Rational(2, 9)) == 0,
       entartung_q_quadrat=sp.Rational(2, 9))

# ------------------------------- Block 2: Drift, expandierte und faktorierte Form
print("\nBlock 2: Drift, expandierte Form, faktorisierter Operator", flush=True)
bd = [sp.simplify(sp.diff(mu * GG[i], KD[i]) / mu) for i in range(3)]
b_soll = [-sp.Rational(3, 2) * beta * sp.exp(-3 * n), sp.Integer(0),
          9 * beta * sp.exp(-3 * n) * q / D]
pruefe("Drift b^i = (1/mu) d_i(mu G^{ii}) erfuellt exakt die gedruckten Werte",
       all(sp.simplify(bd[i] - b_soll[i]) == 0 for i in range(3)),
       bn=bd[0], bc=bd[1], bq=bd[2])


def Hq_exp(psi):
    return sp.expand(-hbar ** 2 / 2 * (Gnn * sp.diff(psi, x, 2)
                                       + Gcc * sp.diff(psi, c, 2)
                                       + Gqq * sp.diff(psi, q, 2)
                                       + bd[0] * sp.diff(psi, x)
                                       + bd[1] * sp.diff(psi, c)
                                       + bd[2] * sp.diff(psi, q)) + Vpot * psi)


chi_test = sp.exp(-c ** 2 - q ** 2) * sp.exp(x * q) + I0 * (c * q * x ** 2 + sp.sin(q) * x)
pruefe("Divergenzform und expandierte Form sind am konkreten Testfeld identisch",
       sp.simplify(sp.expand(Hq_div(chi_test) - Hq_exp(chi_test))) == 0)


def make_beside(Lpar):
    """Ableitungsoperatoren der faktorisierten Amplitude (psi = f * A)."""
    Lsq = Lpar ** 2

    def Bcc(A):
        return sp.expand(A.diff(c, 2) - 2 * c / Lsq * A.diff(c)
                         + (c ** 2 / Lsq ** 2 - 1 / Lsq) * A)

    def Bqq(A):
        return sp.expand(A.diff(q, 2) - 2 * q / Lsq * A.diff(q)
                         + (q ** 2 / Lsq ** 2 - 1 / Lsq) * A)

    def Bq(A):
        return sp.expand(A.diff(q) - q / Lsq * A)

    return Bcc, Bqq, Bq


Bcc, Bqq, Bq = make_beside(L)


def Lop_exact(A):
    """Faktorisierter Operator mit exakten Koeffizientenfunktionen: H_q(f A) = f L[A]."""
    return sp.expand(-hbar ** 2 / 2 * (Gnn * A.diff(x, 2) + Gcc * Bcc(A) + Gqq * Bqq(A)
                                       + bd[0] * A.diff(x) + bd[2] * Bq(A)) + Vpot * A)


A_test = 1 + c * q * x + I0 * (q ** 2 + x ** 2 + c * x)
pruefe("faktorisierter Operator erfuellt H_q(f*A) = f*L[A) exakt am Testfeld",
       sp.simplify(sp.expand(Hq_div(f0 * A_test) - f0 * Lop_exact(A_test))) == 0)

# Koeffizientenarithmetik: alle Koeffizientenfunktionen sind (Basis)*alpha^p/p!
PAR_SYM = dict(beta=beta, m=m, hbar=hbar, nstar=nstar, L=L)


def make_L(beta_, m_, hbar_, nstar_, L_):
    """Liefert L_k(A) = Koeffizient von x^k in L[A] als Koeffizientenliste."""
    Bcc_, Bqq_, Bq_ = make_beside(L_)
    g0n = -beta_ * sp.exp(-3 * nstar_)
    g0c = beta_ * sp.exp(-3 * nstar_) * D
    g0q = 2 * beta_ * sp.exp(-3 * nstar_)
    b0n = -sp.Rational(3, 2) * beta_ * sp.exp(-3 * nstar_)
    b0q = 9 * beta_ * sp.exp(-3 * nstar_) * q / D
    v0a = sp.exp(nstar_) * q ** 2 / (4 * beta_)
    v0b = m_ ** 2 * sp.exp(3 * nstar_) * (c ** 2 + q ** 2 / 2) / (2 * beta_)

    def conv(base, alpha, series, k):
        tot = 0
        for p in range(k + 1):
            j = k - p
            if 0 <= j < len(series):
                tot = tot + base * alpha ** p / sp.factorial(p) * series[j]
        return tot

    def L_coeff(A, k):
        """Koeffizient x^k von L[A] fuer A = sum_j A[j] x^j.

        Die Liste A kann kuerzer als k+3 sein. Fehlende Eintraege zahlen nicht: dann ist
        der Rueckgabewert der Residualterm des abgebrochenen Polynoms in Ordnung x^k
        (ohne den von A_{k+2} getragenen Anteil).

        Achtung: Nur der kinetische Anteil und der Drift tragen den Faktor -hbar^2/2;
        das Potential V tritt in L[A] ohne diesen Faktor auf.
        """
        Ae = list(A) + [sp.Integer(0)] * (k + 2 - len(A))
        kin = 0
        for p in range(k + 1):
            j = k - p
            if j + 2 < len(A):
                kin = kin + g0n * (-3) ** p / sp.factorial(p) * (j + 2) * (j + 1) * A[j + 2]
        kin = kin + conv(g0c, -3, [Bcc_(a) for a in Ae[:k + 1]], k)
        kin = kin + conv(g0q, -3, [Bqq_(a) for a in Ae[:k + 1]], k)
        kin = kin + conv(b0n, -3, [(j + 1) * Ae[j + 1] for j in range(k + 1)], k)
        kin = kin + conv(b0q, -3, [Bq_(a) for a in Ae[:k + 1]], k)
        pot = conv(v0a, 1, Ae[:k + 1], k) + conv(v0b, 3, Ae[:k + 1], k)
        return sp.expand(-hbar_ ** 2 / 2 * kin + pot)

    def Kfac(k):
        """Vorfaktor, mit dem A_{k+2} in der Klammer von x^k eingeht."""
        return g0n * (k + 2) * (k + 1)

    def step(A, k):
        """Loest den Residualkoeffizienten x^k nach A_{k+2} auf.

        Rueckgabe (Vorfaktor von A_{k+2} im Operator, neuer Koeffizient). Der Vorfaktor
        verwendet hbar_ des Operators, nicht ein globales Symbol.
        """
        known = L_coeff(A, k)
        op_coef = -hbar_ ** 2 / 2 * Kfac(k)
        return op_coef, sp.cancel(-known / op_coef)

    return L_coeff, Kfac, step


Ls, Kf, StA = make_L(beta, m, hbar, nstar, L)

# Querkontrolle der Koeffizientenarithmetik gegen Reihenarithmetik
NMAX = KST_A + 3


def ex(a, order):
    return sum((a * x) ** p / sp.factorial(p) for p in range(order + 1))


E3, E1, E3p = ex(-3, NMAX), ex(1, NMAX), ex(3, NMAX)
sGnn = -beta * sp.exp(-3 * nstar) * E3
sGcc = beta * sp.exp(-3 * nstar) * E3 * D
sGqq = 2 * beta * sp.exp(-3 * nstar) * E3
sbn = -sp.Rational(3, 2) * beta * sp.exp(-3 * nstar) * E3
sbq = 9 * beta * sp.exp(-3 * nstar) * E3 * q / D
sV = (sp.exp(nstar) * E1 * q ** 2 / (4 * beta)
      + m ** 2 * sp.exp(3 * nstar) * E3p * (c ** 2 + q ** 2 / 2) / (2 * beta))


def Hser_f(A):
    return sp.expand(-hbar ** 2 / 2 * (sGnn * A.diff(x, 2) + sGcc * Bcc(A) + sGqq * Bqq(A)
                                       + sbn * A.diff(x) + sbq * Bq(A)) + sV * A)


Aprobe = [c ** j + q ** (j + 1) + sp.Rational(j + 1, 7) * q for j in range(NMAX + 1)]
Asym = sum(Aprobe[j] * x ** j for j in range(len(Aprobe)))
diffk = [sp.expand(Hser_f(Asym).coeff(x, k) - Ls(Aprobe, k)) for k in range(KST_A + 1)]
cancelk = [sp.cancel(d.subs(nstar, 0)) for d in diffk]
relnum = []
for k in range(KST_A + 1):
    lam_d = sp.lambdify((beta, m, hbar, L, nstar, c, q), diffk[k], "mpmath")
    lam_h = sp.lambdify((beta, m, hbar, L, nstar, c, q),
                        sp.simplify(Hser_f(Asym).coeff(x, k)), "mpmath")
    pts = (mp.mpf("1.3"), mp.mpf("0.7"), mp.mpf("0.9"), mp.mpf("1.1"),
           mp.mpf("0.35"), mp.mpf("0.41"), mp.mpf("0.22"))
    relnum.append(abs(lam_d(*pts)) / max(abs(lam_h(*pts)), mp.mpf(1)))
pruefe("Koeffizientenrekursion = Reihenarithmetik: rationale Identitaet bei n_*=0 und "
       "numerische Uebereinstimmung in den Ordnungen 0..%d" % KST_A,
       all(kk == 0 for kk in cancelk)
       and all(r < mp.mpf(10) ** (-25) for r in relnum),
       cancel_null=[str(kk)[:40] for kk in cancelk],
       relative_abweichung=[mp.nstr(r, 6) for r in relnum])


# --------------------------------------------------- Rekursion (allgemein)
def rekursion(Stepfun, A0, A1, ksteps, label):
    """Taylor-Koeffizienten: Schritt k loest den Residualkoeffizienten x^k nach A_{k+2} auf.

    Rueckgabe: Koeffizientenliste [A_0 ... A_{ksteps+1}], Vorfaktoren, Laufzeiten.
    """
    A = [A0, A1]
    fakt = []
    zeiten = []
    for k in range(ksteps):
        ts = time.time()
        op_coef, Anew = Stepfun(A, k)
        fakt.append(op_coef)
        A.append(Anew)
        zeiten.append(round(time.time() - ts, 1))
        print("      [%s] Schritt k=%d fertig, %.1f s (gesamt %.1f s)"
              % (label, k, zeiten[-1], time.time() - t0), flush=True)
    return A, fakt, zeiten


print("\nBlock 3: Cauchy-Kowalewska-Rekursion", flush=True)
print("  Teil A: allgemeine Parameter, Ordnung KST_A = %d" % KST_A, flush=True)
AA, faktA, zeitA = rekursion(StA, sp.Integer(1), I0 * w0, KST_A, "A")

pruefe("Cauchy-Daten psi| = f und d_n psi| = i omega_0 f sind analytisch und nichttrivial",
       sp.simplify(sp.exp((c ** 2 + q ** 2) / (2 * L ** 2)) * f0 - 1) == 0
       and sp.simplify((AA[1] / I0) - w0) == 0, f=f0, g=I0 * w0)
pruefe("Vorfaktor von A_{k+2} ist exakt (hbar^2 beta/2)e^{-3 n_*}(k+2)(k+1), damit nie null",
       all(sp.simplify(faktA[k]
                       - hbar ** 2 * beta * sp.exp(-3 * nstar) * (k + 2) * (k + 1) / 2) == 0
           for k in range(len(faktA))),
       k=0, wert=str(faktA[0])[:150])

resA_full = [sp.cancel(Ls(AA, k)) for k in range(KST_A)]
pruefe("allgemeine Parameter: Residualkoeffizienten x^0..x^{KST_A-1} verschwinden exakt",
       all(rr == 0 for rr in resA_full),
       anzahl=len(resA_full), nichtnull=[str(rr)[:60] for rr in resA_full if rr != 0])
fuehrendA = sp.cancel(Ls(AA, KST_A))
pruefe("allgemeine Parameter: fuehrender Residualkoeffizient x^{KST_A} der abgebrochenen "
       "Loesung ist nicht null (Pruefung nicht leer)",
       fuehrendA != 0, fuehrend=str(fuehrendA)[:220])

hbar_info = []
hbar_ok = []
for k in range(1, len(AA)):
    numk, denk = sp.fraction(sp.together(sp.expand(sp.simplify(AA[k] * hbar ** (2 * k)))))
    try:
        exps = sorted({int(mmk[0]) for mmk in sp.Poly(sp.expand(numk), hbar).monoms()})
    except Exception:
        exps = []
    ok = (not denk.has(hbar)) and bool(exps) and all(e % 2 == 0 for e in exps)
    hbar_ok.append(ok)
    hbar_info.append({"k": k, "exponenten": exps, "nur_gerade": ok})
pruefe("hbar-Struktur: A_k * hbar^{2k} enthaelt nur gerade Potenzen von hbar",
       all(hbar_ok), struktur=str(hbar_info)[:290])

# exakte Divergenzform auf der Anfangsflaeche (ohne jede Reihenarithmetik)
Psi4 = f0 * sum(AA[j] * x ** j for j in range(4))
Rex = Hq_div(Psi4)
pruefe("exakte Divergenzform: Residual und erste x-Ableitung verschwinden auf n = n_*",
       sp.simplify(Rex.subs(x, 0)) == 0 and sp.simplify(sp.diff(Rex, x).subs(x, 0)) == 0,
       ordnung_0=str(sp.simplify(Rex.subs(x, 0))), ordnung_1=str(sp.simplify(sp.diff(Rex, x).subs(x, 0)))[:150])

# Fuehrung der Loesung auf der Anfangsflaeche, exakt (nur A_0..A_2 noetig)
spA = [split_real(ak) for ak in AA[:3]]
U3 = sum(spA[k][0] * x ** k for k in range(3))
V3 = sum(spA[k][1] * x ** k for k in range(3))
Sfull = hbar * sp.atan2(V3, U3)      # psi = R e^{iS/hbar} => S = hbar * arg(psi)
v0 = [sp.simplify(GG[i].subs(x, 0) * sp.diff(Sfull, KD[i]).subs(x, 0)) for i in range(3)]
pruefe("auf n = n_* fuehrt die Loesung exakt normal zur Flaeche: v^c = v^q = 0, "
       "v^n = -beta e^{-3 n_*} hbar omega_0",
       sp.simplify(v0[1]) == 0 and sp.simplify(v0[2]) == 0
       and sp.simplify(v0[0] + beta * sp.exp(-3 * nstar) * hbar * w0) == 0,
       vn=v0[0], vc=v0[1], vq=v0[2])

# --------------------------------------------------- Rekursion (rationale Werte)
print("  Teil B: rationale Parameterbelegung, Ordnung KST_B = %d" % KST_B, flush=True)
PAR = {beta: sp.Rational(13, 10), m: sp.Rational(7, 10), hbar: sp.Rational(9, 10),
       nstar: sp.Rational(1, 2), L: sp.Rational(11, 10), w0: sp.Rational(3, 2)}
Lb, Kb, StB = make_L(PAR[beta], PAR[m], PAR[hbar], PAR[nstar], PAR[L])
AB, faktB, zeitB = rekursion(StB, sp.Integer(1), I0 * PAR[w0], KST_B, "B")
NPOLY = len(AB)
pruefe("Teil B: Vorfaktoren der Parameterbelegung = (hbar^2 beta/2)e^{-3n_*}(k+2)(k+1) "
       "und keine freien Symbole in den Koeffizienten",
       all(sp.simplify(faktB[k] - PAR[hbar] ** 2 * PAR[beta] * sp.exp(-3 * PAR[nstar])
                       * (k + 2) * (k + 1) / 2) == 0 for k in range(len(faktB)))
       and all(a.has(hbar) is False and a.has(beta) is False for a in AB),
       wert=str(faktB[0])[:150])

resB = [sp.cancel(Lb(AB, k)) for k in range(KST_B)]
pruefe("Parameterbelegung: Residualkoeffizienten x^0..x^{KST_B-1} verschwinden exakt "
       "(Loesung vom Grad N = %d in x)" % (NPOLY - 1),
       all(rr == 0 for rr in resB), anzahl=len(resB),
       nichtnull=[str(rr)[:60] for rr in resB if rr != 0])
fuehrendB = sp.cancel(Lb(AB, KST_B))
pruefe("Parameterbelegung: fuehrender Residualkoeffizient x^{KST_B} ist nicht null",
       fuehrendB != 0, fuehrend=str(fuehrendB)[:200])

strukturen = []
pol_ok = []
for k in range(2, NPOLY):
    num, den = sp.fraction(sp.together(AB[k]))
    ist_poly, grad = False, -1
    for dom in ("QQ", "EX"):
        try:
            poly = sp.Poly(sp.expand(num), c, q, domain=dom)
            ist_poly, grad = True, int(poly.total_degree())
            break
        except Exception:
            continue
    fak = sp.factor_list(den)
    pole_q = sorted({str(base) for base, e in fak[1] if base.has(q)})
    strukturen.append({"k": k, "poly": ist_poly, "grad": grad, "pole_q": pole_q})
    pol_ok.append(ist_poly and all("q**2" in p for p in pole_q))
pruefe("Amplitudenkoeffizienten: Polynome in (c,q) mit q-Polen nur bei 1 - 9q^2/2 = 0",
       all(pol_ok), struktur=str(strukturen)[:290])

# 5. Eindeutigkeit und Endlichkeit der Rekursion an einer Teststelle.
#    Eine Aussage ueber den Konvergenzradius der Reihe in x wird hier NICHT getroffen;
#    sie folgt aus dem Satz von Cauchy-Kowalewskaja, well der Operator fir |q| < sqrt(2)/3
#    analytisch in allen Variablen ist. Geprueft wird die effektiv durchfuehrbare Ordnung.
qs = []
for k in range(NPOLY):
    uu, vv = split_real(AB[k])
    fu = sp.N(uu.subs({c: sp.Rational(3, 10), q: sp.Rational(1, 5)}), 20)
    fv = sp.N(vv.subs({c: sp.Rational(3, 10), q: sp.Rational(1, 5)}), 20)
    endl = bool(fu.is_finite and fv.is_finite)
    qs.append({"k": k, "betrag": float((fu ** 2 + fv ** 2) ** 0.5), "endlich": endl})
pruefe("Rekursion bis Ordnung %d eindeutig durchfuehrbar: alle Koeffizienten an der "
       "Teststelle (c,q) = (3/10, 1/5) endlich" % KST_B,
       all(d["endlich"] for d in qs),
       koeffizienten=str([(d["k"], d["endlich"]) for d in qs])[:250])

# ------------------------------------------------ Block 4: Stromidentitaet
print("\nBlock 4: exakte Stromidentitaet und Polarschreibung", flush=True)
A = sp.Function("A", real=True)(x, c, q)
B = sp.Function("B", real=True)(x, c, q)
jAB = [hbar * mu * GG[i] * (A * sp.diff(B, KD[i]) - B * sp.diff(A, KD[i])) for i in range(3)]
divAB = sp.expand(sum(sp.diff(jAB[i], KD[i]) for i in range(3)))
rhsAB = (2 / hbar) * mu * (A * Hq_div(B) - B * Hq_div(A))
strom_res = sp.simplify(divAB + rhsAB)
pruefe("exakte Identitaet sum_i d_i j^i = -(2/hbar) Im(conj(psi) mu H_q psi) fuer psi = A + iB",
       strom_res == 0, residual=strom_res, strom_x=str(sp.simplify(jAB[0]))[:180])

R = sp.Function("R", real=True)(x, c, q)
S = sp.Function("S", real=True)(x, c, q)
Ap = R * sp.cos(S / hbar)
Bp = R * sp.sin(S / hbar)
pol_res = []
for i in range(3):
    ji = hbar * mu * GG[i] * (Ap * sp.diff(Bp, KD[i]) - Bp * sp.diff(Ap, KD[i]))
    pol_res.append(sp.simplify(sp.trigsimp(ji - mu * R ** 2 * GG[i] * sp.diff(S, KD[i]))))
pruefe("Polarschreibung: j^i = mu R^2 G^{ii} d_i S in allen drei Richtungen exakt",
       all(rr == 0 for rr in pol_res), residual=str([str(r)[:50] for r in pol_res]))

fuehrung = [sp.simplify(GG[i] * sp.diff(S, KD[i])) for i in range(3)]
pruefe("Fuehrungsgeschwindigkeit v^i = G^{ii} d_i S enthaelt kein zusaetzliches hbar",
       all(fh.has(hbar) is False for fh in fuehrung),
       vn=fuehrung[0], vc=fuehrung[1], vq=fuehrung[2])
konti_links = sp.expand(sum(sp.diff(mu * R ** 2 * GG[i] * sp.diff(S, KD[i]), KD[i])
                            for i in range(3)))
pruefe("Dichte rho = mu R^2, Strom j^i = rho v^i: Kontinuitaet ist dieselbe Groesse",
       sp.simplify(sum(sp.diff(mu * R ** 2 * fuehrung[i], KD[i]) for i in range(3))
                   - konti_links) == 0 and strom_res == 0,
       kontinuitaet=str(konti_links)[:180])

# --------------------------------- Block 5: numerische Pruefungen (mpmath)
print("\nBlock 5: unabhaengige numerische Pruefungen (mpmath, 50 Stellen)", flush=True)
mp.mp.dps = 50
be_n, me_n, hb_n, ns_n, Ln = (mp.mpf(13) / 10, mp.mpf(7) / 10, mp.mpf(9) / 10,
                              mp.mpf(1) / 2, mp.mpf(11) / 10)
HALF9 = mp.mpf(9) / 2


def mu_n(t, u, v):
    return (mp.exp(mp.mpf(9) / 2 * (t + ns_n))
            / (mp.sqrt(2) * be_n ** mp.mpf("1.5") * mp.sqrt(1 - HALF9 * v ** 2)))


def mug_n(i, t, u, v):
    e = mp.exp(-3 * (t + ns_n))
    Gi = [-be_n * e, be_n * e * (1 - HALF9 * v ** 2), 2 * be_n * e][i]
    return mu_n(t, u, v) * Gi


def V_n(t, u, v):
    return (mp.exp(t + ns_n) * v ** 2 / (4 * be_n)
            + me_n ** 2 * mp.exp(3 * (t + ns_n)) * (u ** 2 + v ** 2 / 2) / (2 * be_n))


def H_num(fun, xx, cc, qq):
    """H_q in der gedruckten Divergenzform, alle Ableitungen numerisch."""
    tot = mp.mpf(0)
    for i in range(3):
        def fj(t, ii=i):
            pt = [(t, cc, qq), (xx, t, qq), (xx, cc, t)][ii]
            return mug_n(ii, *pt) * mp.diff(lambda s: fun(*pt[:ii], s, *pt[ii + 1:]), t)
        tot += mp.diff(fj, [xx, cc, qq][i])
    return -(hb_n ** 2) / 2 * tot / mu_n(xx, cc, qq) + V_n(xx, cc, qq) * fun(xx, cc, qq)


def Rf(t, u, v):
    return 1 + mp.mpf("0.3") * mp.exp(-u ** 2 - v ** 2) + mp.mpf("0.2") * t * u


def Sf(t, u, v):
    return (u - mp.mpf("0.5") * v ** 2 + mp.mpf("0.7") * t * u
            + mp.mpf("0.3") * t ** 2 + mp.mpf("1.1") * v)


def psi_pol(t, u, v):
    return Rf(t, u, v) * mp.exp(mp.j * Sf(t, u, v) / hb_n)


xx0, cc0, qq0 = mp.mpf("0.13"), mp.mpf("0.41"), mp.mpf("0.22")
Hval = H_num(psi_pol, xx0, cc0, qq0)
ph = mp.exp(-mp.j * Sf(xx0, cc0, qq0) / hb_n)
Hr = (ph * Hval).real
Hi = (ph * Hval).imag

Gd = [-be_n * mp.exp(-3 * (xx0 + ns_n)),
      be_n * mp.exp(-3 * (xx0 + ns_n)) * (1 - HALF9 * qq0 ** 2),
      2 * be_n * mp.exp(-3 * (xx0 + ns_n))]
dS = [mp.diff(lambda t: Sf(t, cc0, qq0), xx0),
      mp.diff(lambda t: Sf(xx0, t, qq0), cc0),
      mp.diff(lambda t: Sf(xx0, cc0, t), qq0)]
eiksum = sum(Gd[i] * dS[i] ** 2 for i in range(3))
Vv = V_n(xx0, cc0, qq0)

lap = mp.mpf(0)
for i in range(3):
    def rf(t, ii=i):
        pt = [(t, cc0, qq0), (xx0, t, qq0), (xx0, cc0, t)][ii]
        return mug_n(ii, *pt) * mp.diff(lambda s: Rf(*pt[:ii], s, *pt[ii + 1:]), t)
    lap += mp.diff(rf, [xx0, cc0, qq0][i])
Qnum = -(hb_n ** 2) / 2 * lap / (mu_n(xx0, cc0, qq0) * Rf(xx0, cc0, qq0))
CJ = eiksum / 2 + Vv + Qnum          # Quanten-Hamilton-Jacobi-Zwangsfunktion
rhs_re = Rf(xx0, cc0, qq0) * CJ

cont = mp.mpf(0)
for i in range(3):
    def cf(t, ii=i):
        pt = [(t, cc0, qq0), (xx0, t, qq0), (xx0, cc0, t)][ii]
        return mug_n(ii, *pt) * Rf(*pt) ** 2 * mp.diff(lambda s: Sf(*pt[:ii], s, *pt[ii + 1:]), t)
    cont += mp.diff(cf, [xx0, cc0, qq0][i])
rhs_im = -hb_n / (2 * mu_n(xx0, cc0, qq0) * Rf(xx0, cc0, qq0)) * cont

rel_re = abs((Hr - rhs_re) / max(abs(Hr), mp.mpf(10) ** (-30)))
rel_im = abs((Hi - rhs_im) / max(abs(Hi), mp.mpf(10) ** (-30)))
pruefe("Madelung: Re(e^{-iS/hbar}H_q psi) = R*( (1/2)G^{ii}d_i S d_i S + V + Q ) numerisch",
       rel_re < mp.mpf(10) ** (-22), links=mp.nstr(Hr, 18), rechts=mp.nstr(rhs_re, 18),
       abweichung=mp.nstr(rel_re, 6), zwangsfunktion_C=mp.nstr(CJ, 16),
       eikonalterm_half=mp.nstr(eiksum / 2, 14), potentialterm=mp.nstr(Vv, 14),
       quantenpotential=mp.nstr(Qnum, 14))
pruefe("Madelung: Im(e^{-iS/hbar}H_q psi) = -(hbar/(2 mu R)) d_i(mu R^2 G^{ii} d_i S) numerisch",
       rel_im < mp.mpf(10) ** (-22), links=mp.nstr(Hi, 18), rechts=mp.nstr(rhs_im, 18),
       abweichung=mp.nstr(rel_im, 6), kontinuitaet=mp.nstr(cont, 14))

# lokale Loesung: Skalengesetze (psi = f * sum A_k x^k)
urec, vrec = [], []
for k in range(NPOLY):
    uu, vv = split_real(AB[k])
    urec.append(sp.lambdify((c, q), uu, "mpmath"))
    vrec.append(sp.lambdify((c, q), vv, "mpmath"))


def gauss(u, v):
    return mp.exp(-(u ** 2 + v ** 2) / (2 * Ln ** 2))


def uv_num(t, u, v):
    U = mp.mpf(0)
    V = mp.mpf(0)
    tk = mp.mpf(1)
    for k in range(NPOLY):
        U += urec[k](u, v) * tk
        V += vrec[k](u, v) * tk
        tk *= t
    g = gauss(u, v)
    return U * g, V * g


def psi_loes(t, u, v):
    U, V = uv_num(t, u, v)
    return U + mp.j * V


def div_j(fun, xx, cc, qq):
    """Divergenz des gefuehrten Stroms j^i = hbar mu G^{ii}(U d_i V - V d_i U), direkt."""
    tot = mp.mpf(0)
    for i in range(3):
        def fj(t, ii=i):
            pt = [(t, cc, qq), (xx, t, qq), (xx, cc, t)][ii]
            U, V = fun(*pt).real, fun(*pt).imag
            dU = mp.diff(lambda s: fun(*pt[:ii], s, *pt[ii + 1:]).real, t)
            dV = mp.diff(lambda s: fun(*pt[:ii], s, *pt[ii + 1:]).imag, t)
            return hb_n * mug_n(ii, *pt) * (U * dV - V * dU)
        tot += mp.diff(fj, [xx, cc, qq][i])
    return tot


cc_t, qq_t = mp.mpf("0.41"), mp.mpf("0.22")
hs = [mp.mpf(1) / 2 ** s for s in (6, 7, 8)]
Hs = [abs(H_num(psi_loes, h, cc_t, qq_t)) for h in hs]
Ds = [abs(div_j(psi_loes, h, cc_t, qq_t)) for h in hs]
ordH = [mp.log(Hs[i + 1] / Hs[i]) / mp.log(mp.mpf(1) / 2) for i in range(len(hs) - 1)]
ordD = [mp.log(Ds[i + 1] / Ds[i]) / mp.log(mp.mpf(1) / 2) for i in range(len(hs) - 1)]
ziel = mp.mpf(NPOLY - 2)
pruefe("numerisch: |H_q Psi| der lokalen Loesung skaelt wie x^{N-2} (drei Schrittweiten)",
       all(abs(o - ziel) < mp.mpf("0.6") for o in ordH) and Hs[-1] > mp.mpf(10) ** (-35),
       residualwerte=[mp.nstr(v, 10) for v in Hs],
       gemessene_ordnung=[mp.nstr(o, 8) for o in ordH], erwartet=str(ziel))
# Stromidentitaet an der lokalen Loesung (numerisch, unabhaengige Auswertung)
idw = []
for h in hs:
    dv = div_j(psi_loes, h, cc_t, qq_t)
    Hv = H_num(psi_loes, h, cc_t, qq_t)
    rechte = -(2 / hb_n) * (psi_loes(h, cc_t, qq_t).conjugate()
                            * mu_n(h, cc_t, qq_t) * Hv).imag
    idw.append([mp.nstr(dv, 12), mp.nstr(rechte, 12), mp.nstr(abs(dv - rechte), 6)])
pruefe("Stromidentitaet auch an der lokalen Loesung: div j = -(2/hbar)Im(conj Psi mu H_q Psi)",
       all(mp.mpf(t[2]) < mp.mpf(10) ** (-16) for t in idw),
       werte=str(idw)[:280])

# Exakte Ordnung der Stromdivergenz der lokalen Loesung (rationale Punktprobe in (c,q))
c0e, q0e = sp.Rational(2, 5), sp.Rational(1, 5)
mu_e = mu.subs(PAR)
GG_e = [g.subs(PAR) for g in GG]
fg = sp.exp(-(c ** 2 + q ** 2) / (2 * PAR[L] ** 2))
Ue = fg * sum(split_real(AB[k])[0] * x ** k for k in range(NPOLY))
Ve = fg * sum(split_real(AB[k])[1] * x ** k for k in range(NPOLY))
je = [PAR[hbar] * mu_e * GG_e[i] * (Ue * sp.diff(Ve, KD[i]) - Ve * sp.diff(Ue, KD[i]))
      for i in range(3)]
dive_pt = sp.expand(sum(sp.diff(je[i], KD[i]) for i in range(3)).subs({c: c0e, q: q0e}))
try:
    dser = sp.series(dive_pt, x, 0, KST_B + 1).removeO()
    dkoeff = [sp.simplify(dser.coeff(x, k)) for k in range(KST_B)]
    ser_next = sp.series(dive_pt, x, 0, KST_B + 2).removeO()
    erstee = None
    for k in range(KST_B + 2):
        if sp.simplify(ser_next.coeff(x, k)) != 0:
            erstee = k
            break
except Exception as exc:
    dkoeff, erstee = [exc], None
pruefe("exakt: die Stromdivergenz der lokalen Loesung verschwindet in den Ordnungen "
       "x^0..x^{KST_B-1} (Punktprobe c=2/5, q=1/5)",
       all(dk == 0 for dk in dkoeff),
       anzahl=len(dkoeff), erste_nichtnull_ordnung=str(erstee))


def psi_gen(t, u, v):
    return mp.exp(-(u ** 2 + v ** 2) / 2) * ((1 + mp.mpf("0.4") * t * u)
                                             + mp.j * (u + mp.mpf("0.3") * v + t ** 2))


pg = (mp.mpf("0.11"), mp.mpf("0.37"), mp.mpf("0.19"))
gen = div_j(psi_gen, *pg)
Hgen = H_num(psi_gen, *pg)
rechte = -(2 / hb_n) * (psi_gen(*pg).conjugate() * mu_n(*pg) * Hgen).imag
pruefe("Nichttrivialitaet: generisches Feld verletzt die Kontinuitaet genau um "
       "-(2/hbar)Im(conj psi mu H_q psi)",
       abs(gen) > mp.mpf("1e-6") and abs(gen - rechte) < mp.mpf(10) ** (-20),
       divergence=mp.nstr(gen, 18), rechte_seite=mp.nstr(rechte, 18),
       abweichung=mp.nstr(gen - rechte, 8))

# ---------------------------------------------------------------- Bericht
alle = [e["pass"] for e in ERG]
bericht = {
    "lauf": "phase15_zustandsloesung",
    "pruefungen": len(ERG),
    "bestanden": int(sum(alle)),
    "all_pass": all(alle),
    "modell": {"G_kontravariant": {"Gnn": str(Gnn), "Gcc": str(Gcc), "Gqq": str(Gqq)},
               "mass": str(mu), "potential": str(Vpot),
               "drift": {"bn": str(bd[0]), "bc": str(bd[1]), "bq": str(bd[2])}},
    "faktorisierung": "psi = f*A, f = exp(-(c^2+q^2)/(2L^2)); H_q(fA) = f*L[A]",
    "ordnung_allgemein": KST_A,
    "ordnung_belebt": NPOLY - 1,
    "zeiten_allgemein_s": zeitA,
    "zeiten_belebt_s": zeitB,
    "amplitudenkoeffizienten_belebt": [str(a)[:220] for a in AB],
    "koeffizientenstruktur": strukturen,
    "hbar_struktur": hbar_info,
    "quotiententest": qs,
    "fuehrung_anfangsflaeche": {"vn": str(v0[0]), "vc": str(v0[1]), "vq": str(v0[2])},
    "madelung": {"re_links": mp.nstr(Hr, 18), "re_rechts": mp.nstr(rhs_re, 18),
                 "re_rel": mp.nstr(rel_re, 6), "im_links": mp.nstr(Hi, 18),
                 "im_rechts": mp.nstr(rhs_im, 18), "im_rel": mp.nstr(rel_im, 6),
                 "zwangsfunktion_C": mp.nstr(CJ, 16),
                 "eikonalterm_half": mp.nstr(eiksum / 2, 16),
                 "potentialterm": mp.nstr(Vv, 16),
                 "quantenpotential": mp.nstr(Qnum, 16)},
    "stromidentitaet_loesung": idw,
    "stromdivergenz_exakt": {"verschwinden_bis_x^{KST_B-1}":
                             all(dk == 0 for dk in dkoeff),
                             "erste_nichtnull_ordnung": str(erstee)},
    "skalengesetz": {"schrittweiten": [mp.nstr(h, 8) for h in hs],
                     "H_werte": [mp.nstr(v, 12) for v in Hs],
                     "D_werte": [mp.nstr(v, 12) for v in Ds],
                     "ordnung_H": [mp.nstr(o, 10) for o in ordH],
                     "ordnung_D": [mp.nstr(o, 10) for o in ordD],
                     "erwartet": str(ziel)},
    "details": ERG,
    "laufzeit_s": round(time.time() - t0, 2),
    "fertig": True,
}
with open("work/phase15_zustandsloesung.json", "w", encoding="utf-8") as fh:
    json.dump(bericht, fh, ensure_ascii=False, indent=2)

print("\n%s/%d Pruefungen bestanden, all_pass=%s, Laufzeit %.2f s"
      % (sum(alle), len(ERG), all(alle), time.time() - t0), flush=True)
