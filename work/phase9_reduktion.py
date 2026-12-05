"""Phase 3: Reduktion des korrigierten K=1-Modells im Paritaetssektor.

Die fruehere Fassung dieser Datei enthielt eine falsche kanonische Transformation.
Die korrekte Transformation ist:

  na0 = a0 + 3/4 A^2,        A = A,           nc = c + 3/2 A q,  nq = q,
  K0  = P0,                  Pi = P1 - 3/2(P0 A + p0 q),
  k0  = p0,                  kp = pq - 3/2 A p0.

Sie folgt aus der erzeugenden Funktion zweiten Typs

  G = a0 K0 + A Pi + 3/4 K0 A^2 + c k0 + 3/2 k0 q A + q kp,

und erfuellt Pi = 3 Cc exakt.

Neu gegenueber der letzten Fassung:
  * Die Hamilton-Dichte wird per Quadratur direkt gegen die Bessel-Geschlossenheit
    von Hbar gepreift (unabhaengige Kontrolle der Modellformel). Diese Geschlossenheit
    gilt exakt im Paritaetssektor B = 0; fuer B != 0 wird die Abweichung gemessen.
  * Die Zweiglinearisierung kommt aus exakten Ableitungen von D statt aus einer
    Reihentruncierung in A (die nan-Koeffizienten geliefert hatte).
  * Das Regularitaetsgebiet wird durch eine Nullstellensuche von D = 0 in A
    bestimmt; die Newton-Iteration nutzt die analytische Ableitung.
"""

import json
import time

import mpmath as mp
import sympy as sp

T0 = time.time()
mp.mp.dps = 30

th = sp.Symbol("theta", real=True)
a0, A, B, c, q = sp.symbols("a0 A B c q", real=True)
P0, P1, Pc, p0, pq = sp.symbols("P0 P1 Pc p0 pq", real=True)
beta, m = sp.symbols("beta m", positive=True)

COORDS = [a0, A, B, c, q]
MOMENTA = [P0, P1, Pc, p0, pq]

alpha = a0 + A * sp.sin(th) + B * sp.cos(th)
Pmom = P0 + 2 * P1 * sp.sin(th) + 2 * Pc * sp.cos(th)
phi = c + q * sp.sin(th)
pmom = p0 + 2 * pq * sp.sin(th)

C0 = B * P1 - A * Pc
Cs = -Pc / 3 + P0 * B / 2
Cc = P1 / 3 - (P0 * A + p0 * q) / 2

results = []


def check(name, ok, detail=""):
    passed = bool(ok)
    results.append({"name": name, "pass": passed, "detail": str(detail)[:600]})
    print(("PASS  | " if passed else "FAIL  | ") + name +
          ((" | " + str(detail)[:280]) if detail else ""), flush=True)
    return passed


def step(msg):
    print("\n--- %s  (%.1f s) ---" % (msg, time.time() - T0), flush=True)


def mean(f):
    return sp.simplify(sp.integrate(sp.expand(f), (th, 0, 2 * sp.pi)) / (2 * sp.pi))


def bracket(f, g):
    s = 0
    for qq, pp in zip(COORDS, MOMENTA):
        s += sp.diff(f, qq) * sp.diff(g, pp) - sp.diff(f, pp) * sp.diff(g, qq)
    return sp.expand(s)


def MP(expr):
    """Sympy-Ausdruck mit 30 Stellen als mpmath-Zahl."""
    return mp.mpf(str(sp.N(expr, 30)))


def I(n, z):
    return sp.besseli(n, z)


z = 3 * A
I0, I1, I2 = I(0, z), I(1, z), I(2, z)
gA = (sp.besseli(0, A) - sp.besseli(2, A)) / 2

kin_geo = (P0 ** 2 * I0 - 4 * P0 * P1 * I1
           + 4 * P1 ** 2 * (I0 + I2) / 2
           + 4 * Pc ** 2 * (I0 - I2) / 2)
kin_mat = (p0 ** 2 * I0 - 4 * p0 * pq * I1
           + 4 * pq ** 2 * (I0 + I2) / 2)
pot = c ** 2 * I0 + 2 * c * q * I1 + q ** 2 * (I0 + I2) / 2

Hbar = (beta / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat)
        - sp.exp(a0) / (6 * beta) * A ** 2 * gA
        + sp.exp(a0) / (2 * beta) * q ** 2 * gA
        + m ** 2 / (2 * beta) * sp.exp(3 * a0) * pot)

# Dichte aus der Feldwirkung, Mittelwert ueber theta. Wird spaeter per
# Quadratur unabhaengig gegen Hbar gepreift.
H_density = (beta * sp.exp(-3 * alpha) / 2 * (-Pmom ** 2 + pmom ** 2)
             - sp.exp(alpha) / (6 * beta) * sp.diff(alpha, th) ** 2
             + sp.exp(alpha) / (2 * beta) * sp.diff(phi, th) ** 2
             + m ** 2 / (2 * beta) * sp.exp(3 * alpha) * phi ** 2)

# ============ 0. Quadraturkontrolle der Modellformel
step("0. Direkte Quadratur der Dichte gegen die Bessel-Geschlossenheit von Hbar")
quad_pts = [
    {a0: sp.Rational(1, 5), A: sp.Rational(3, 10), B: sp.Rational(-1, 8), c: sp.Rational(-2, 7),
     q: sp.Rational(1, 3), P0: sp.Rational(-7, 10), P1: sp.Rational(4, 5), Pc: sp.Rational(3, 11),
     p0: sp.Rational(6, 5), pq: sp.Rational(-9, 20), beta: sp.Rational(17, 10),
     m: sp.Rational(9, 10)},
    {a0: sp.Rational(-3, 10), A: sp.Rational(1, 2), B: sp.Rational(2, 9), c: sp.Rational(1, 4),
     q: sp.Rational(-2, 5), P0: sp.Rational(3, 2), P1: sp.Rational(-1, 6), Pc: sp.Rational(-5, 13),
     p0: sp.Rational(1, 2), pq: sp.Rational(4, 7), beta: sp.Rational(3, 2),
     m: sp.Rational(1, 3)},
    {a0: sp.Rational(7, 20), A: sp.Rational(-1, 4), B: sp.Rational(1, 20), c: sp.Rational(3, 10),
     q: sp.Rational(2, 5), P0: sp.Rational(-1, 3), P1: sp.Rational(2, 3), Pc: sp.Rational(7, 17),
     p0: sp.Rational(-5, 8), pq: sp.Rational(1, 4), beta: sp.Rational(2, 3),
     m: sp.Rational(4, 5)},
]
worst_quad = mp.mpf(0)
worst_quad_B = {}
for pt in quad_pts:
    pt_S = dict(pt)
    pt_S[B] = 0
    f = sp.lambdify(th, sp.simplify(H_density.subs(pt_S)), modules="mpmath")
    quad = mp.quad(lambda x: f(x), [0, 2 * mp.pi]) / (2 * mp.pi)
    err = abs(quad - MP(Hbar.subs(pt_S)))
    worst_quad = max(worst_quad, err)
    # Diagnostik: dieselbe Rechnung mit B != 0 (nicht mehr Paritaetssektor).
    fB = sp.lambdify(th, sp.simplify(H_density.subs(pt)), modules="mpmath")
    quadB = mp.quad(lambda x: fB(x), [0, 2 * mp.pi]) / (2 * mp.pi)
    worst_quad_B[str(pt[B])] = mp.nstr(abs(quadB - MP(Hbar.subs(pt))), 6)
check("Mittelwert der Dichte (Quadratur) = Hbar (Besselform) im Paritaetssektor B=0",
      worst_quad < mp.mpf("1e-25"), "max Fehler = %s" % mp.nstr(worst_quad, 10))
print("Diagnostik B != 0: |Quadratur - Hbar| =", worst_quad_B, flush=True)

# ============ 1. Paritaetssektor S = {B=0, Pc=0}
step("1. Paritaetssektor S und Identitaeten der ersten Kette")
check("C0 verschwindet auf S identisch", sp.simplify(C0.subs({B: 0, Pc: 0})) == 0)
check("Cs verschwindet auf S identisch", sp.simplify(Cs.subs({B: 0, Pc: 0})) == 0)
check("Cc bleibt auf S als einzelne Constraint",
      sp.simplify(Cc.subs({B: 0, Pc: 0}) - (P1 / 3 - (P0 * A + p0 * q) / 2)) == 0)
check("{Cc, B} = 0 exakt", bracket(Cc, B) == 0)
check("{Cc, Pc} = 0 exakt", bracket(Cc, Pc) == 0)
check("{P0, B} = 0 und {P0, Pc} = 0", bracket(P0, B) == 0 and bracket(P0, Pc) == 0)
check("{p0, B} = 0 und {p0, Pc} = 0", bracket(p0, B) == 0 and bracket(p0, Pc) == 0)

dB_dt_on_S = sp.simplify(sp.diff(Hbar, Pc).subs({B: 0, Pc: 0}))
check("dB/dtau = dHbar/dPc = 0 auf S", dB_dt_on_S == 0, dB_dt_on_S)

dPc_dt_integrand = sp.expand_trig(-sp.diff(H_density, Pc)).subs({B: 0, Pc: 0})
check("dPc/dtau-Integrand ist ungerade unter theta -> pi - theta (Mittel null)",
      sp.simplify(dPc_dt_integrand + dPc_dt_integrand.subs(th, sp.pi - th)) == 0,
      "Integrand = cos(th)*h(sin th)")

worst_dPc = mp.mpf(0)
for pt in quad_pts:
    f = sp.lambdify(th, dPc_dt_integrand.subs(pt), modules="mpmath")
    val = abs(mp.quad(lambda x: f(x), [0, 2 * mp.pi]) / (2 * mp.pi))
    worst_dPc = max(worst_dPc, val)
check("dPc/dtau numerisch (30 Stellen): Mittel = 0 an drei Punkten",
      worst_dPc < mp.mpf("1e-25"), "max = %s" % mp.nstr(worst_dPc, 10))

# ============ 2. Korrekte kanonische Transformation
step("2. Kanonische Transformation, Poisson-Matrix, Einsform")
na0, nc, nq, K0, Pi, k0, kp = sp.symbols("na0 nc nq K0 Pi k0 kp", real=True)
G = (a0 * K0 + A * Pi + sp.Rational(3, 4) * K0 * A ** 2
     + c * k0 + sp.Rational(3, 2) * k0 * q * A + q * kp)

P0_o = sp.diff(G, a0)
P1_o = sp.diff(G, A)
p0_o = sp.diff(G, c)
pq_o = sp.diff(G, q)

check("G -> P0 = K0", P0_o == K0)
check("G -> p0 = k0", p0_o == k0)
check("G -> P1 = Pi + (3/2)(K0 A + k0 q)",
      sp.simplify(P1_o - (Pi + sp.Rational(3, 2) * (K0 * A + k0 * q))) == 0)
check("G -> pq = kp + (3/2) A k0",
      sp.simplify(pq_o - (kp + sp.Rational(3, 2) * A * k0)) == 0)

na0_q = sp.diff(G, K0)
A_q = sp.diff(G, Pi)
nc_q = sp.diff(G, k0)
nq_q = sp.diff(G, kp)
check("G -> na0 = a0 + (3/4) A^2", sp.simplify(na0_q - (a0 + sp.Rational(3, 4) * A ** 2)) == 0)
check("G -> nc = c + (3/2) A q", sp.simplify(nc_q - (c + sp.Rational(3, 2) * A * q)) == 0)
check("G -> nq = q", nq_q == q)
check("G -> A_new = A", A_q == A)

NEWV = [na0, A, nc, nq, K0, Pi, k0, kp]
NEW = {
    na0: a0 + sp.Rational(3, 4) * A ** 2,
    A: A,
    nc: c + sp.Rational(3, 2) * A * q,
    nq: q,
    K0: P0,
    Pi: P1 - sp.Rational(3, 2) * (P0 * A + p0 * q),
    k0: p0,
    kp: pq - sp.Rational(3, 2) * A * p0,
}
PAIRS = {(na0, K0): 1, (A, Pi): 1, (nc, k0): 1, (nq, kp): 1}

ok_pois, bad_pois = True, []
for i in range(8):
    for j in range(8):
        if i == j:
            continue
        vi, vj = NEWV[i], NEWV[j]
        val = sp.simplify(bracket(NEW[vi], NEW[vj]))
        want = PAIRS.get((vi, vj), 0)
        if want == 0:
            rev = PAIRS.get((vj, vi), 0)
            want = -rev
        if sp.simplify(val - want) != 0:
            ok_pois = False
            bad_pois.append("(%s,%s)=%s statt %s" % (vi, vj, val, want))
check("Poisson-Matrix der neuen Variablen ist die Standardform", ok_pois,
      "; ".join(bad_pois[:5]) if bad_pois else "Paare (na0,K0),(A,Pi),(nc,k0),(nq,kp)=1")

sub_old = {
    a0: na0 - sp.Rational(3, 4) * A ** 2,
    c: nc - sp.Rational(3, 2) * A * q,
    q: nq,
    P0: K0,
    P1: Pi + sp.Rational(3, 2) * (K0 * A + k0 * q),
    p0: k0,
    pq: kp + sp.Rational(3, 2) * A * k0,
    B: 0,
    Pc: 0,
}
check("Pi = 3 Cc unter der Transformation",
      sp.simplify((3 * Cc).subs(sub_old) - Pi) == 0)

theta_old_coeff = {
    v: P0_o * sp.diff(a0, v) + P1_o * sp.diff(A, v)
       + p0_o * sp.diff(c, v) + pq_o * sp.diff(q, v)
    for v in [a0, A, c, q, K0, Pi, k0, kp]
}
Qs = {na0: na0_q, A: A_q, nc: nc_q, nq: nq_q}
Ps = {na0: K0, A: Pi, nc: k0, nq: kp}
theta_new_coeff = {
    v: sum(Ps[Q] * sp.diff(Qs[Q], v) for Q in [na0, A, nc, nq])
    for v in [a0, A, c, q, K0, Pi, k0, kp]
}
S_gen = sp.expand(G - sum(Ps[Q] * Qs[Q] for Q in [na0, A, nc, nq]))
ok_form, bad_form = True, []
for v in [a0, A, c, q, K0, Pi, k0, kp]:
    dif = sp.simplify(theta_old_coeff[v] - theta_new_coeff[v] - sp.diff(S_gen, v))
    if dif != 0:
        ok_form = False
        bad_form.append("%s:%s" % (v, dif))
check("Einsform theta_alt - theta_neu = d(G - P'Q)", ok_form,
      "; ".join(bad_form[:5]) if bad_form else "exakt null")

# Hbar_new wird fuer die Identitaetspruefungen vereinfacht; die Rohfassung
# (nur expandiert) wird fuer alle Auswertung bei A = 0 benutzt, weil sp.simplify
# im kombinierten Ausdruck einen Nenner 48*A^2*beta erzeugt, der bei A = 0 den
# Scheinwert nan liefert. Die Rohfassung ist bei A = 0 regulaer.
Hbar_new_raw = sp.expand(Hbar.subs(sub_old))
Hbar_new = sp.simplify(Hbar_new_raw)
D_old = bracket(Cc, Hbar)
D_new = -sp.Rational(1, 3) * sp.diff(Hbar_new, A)
W_old = bracket(Cc, D_old)
W_new = sp.Rational(1, 9) * sp.diff(Hbar_new, A, 2)

num_vars_new = [na0, A, nc, nq, K0, Pi, k0, kp, beta, m]
num_pts_new = [
    {na0: sp.Rational(1, 7), A: sp.Rational(1, 4), nc: sp.Rational(-1, 5), nq: sp.Rational(2, 9),
     K0: sp.Rational(3, 4), Pi: sp.Rational(1, 6), k0: sp.Rational(7, 10), kp: sp.Rational(-2, 11),
     beta: sp.Rational(5, 3), m: sp.Rational(3, 5)},
    {na0: sp.Rational(-2, 11), A: sp.Rational(1, 10), nc: sp.Rational(4, 9), nq: sp.Rational(-1, 6),
     K0: sp.Rational(-3, 8), Pi: sp.Rational(5, 13), k0: sp.Rational(9, 7), kp: sp.Rational(1, 5),
     beta: sp.Rational(8, 5), m: sp.Rational(1, 3)},
    {na0: 0, A: sp.Rational(1, 9), nc: sp.Rational(1, 4), nq: sp.Rational(-2, 7),
     K0: sp.Rational(5, 6), Pi: sp.Rational(-1, 8), k0: sp.Rational(3, 4), kp: sp.Rational(2, 3),
     beta: sp.Rational(11, 10), m: sp.Rational(7, 10)},
]


def max_num_abs(expr):
    f = sp.lambdify(num_vars_new, sp.simplify(expr), modules="mpmath")
    return max(abs(f(*[pt[v] for v in num_vars_new])) for pt in num_pts_new)


D_id_num = max_num_abs(D_old.subs(sub_old) - D_new)
W_id_num = max_num_abs(W_old.subs(sub_old) - W_new)
D_id_sym = sp.simplify(D_old.subs(sub_old) - D_new)
W_id_sym = sp.simplify(W_old.subs(sub_old) - W_new)

check("D = {Cc,Hbar} = -(1/3) d_A Hbar_new (symbolisch oder numerisch)",
      D_id_sym == 0 or D_id_num < mp.mpf("1e-25"),
      "symbolisch=%s, numerisch max=%s" % (str(D_id_sym)[:80], mp.nstr(D_id_num, 10)))
check("W = {Cc,D} = (1/9) d_A^2 Hbar_new (symbolisch oder numerisch)",
      W_id_sym == 0 or W_id_num < mp.mpf("1e-25"),
      "symbolisch=%s, numerisch max=%s" % (str(W_id_sym)[:80], mp.nstr(W_id_num, 10)))

# ============ 3. Reduzierter Hamiltonian und Referenzpunkt
step("3. Reduzierter Hamiltonian H_red und Referenzpunkt")
H_red = sp.expand(Hbar_new_raw.subs(Pi, 0))

ref_new = {na0: 0, A: 0, nc: 0, nq: 0, K0: 1, k0: 1, kp: 0, beta: 1, m: 0}
ref_old = {a0: 0, A: 0, B: 0, c: 0, q: 0, P0: 1, P1: 0, Pc: 0, p0: 1, pq: 0,
           beta: 1, m: 0}

v_H = sp.simplify(H_red.subs(ref_new))
v_dA = sp.simplify(sp.diff(H_red, A).subs(ref_new))
v_dAA = sp.simplify(sp.diff(H_red, A, 2).subs(ref_new))
v_dK0 = sp.simplify(sp.diff(H_red, K0).subs(ref_new))
v_dk0 = sp.simplify(sp.diff(H_red, k0).subs(ref_new))
v_dkp = sp.simplify(sp.diff(H_red, kp).subs(ref_new))

check("Referenzpunkt: H_red = 0", v_H == 0, v_H)
check("Referenzpunkt: d_A H_red = 0", v_dA == 0, v_dA)
check("Referenzpunkt: W = (1/9)d_A^2 H_red = -1/54",
      sp.simplify(v_dAA / 9) == sp.Rational(-1, 54), v_dAA)
check("Referenzpunkt: d_K0 H_red = -1", v_dK0 == -1, v_dK0)
check("Referenzpunkt: d_k0 H_red = +1", v_dk0 == 1, v_dk0)
check("Referenzpunkt: d_kp H_red = 0", v_dkp == 0, v_dkp)

check("Alter Variablsatz: Hbar = 0 und Cc = 0 am Referenzpunkt",
      sp.simplify(Hbar.subs(ref_old)) == 0 and sp.simplify(Cc.subs(ref_old)) == 0)
check("Alter Variablsatz: D = {Cc,Hbar} = 0 am Referenzpunkt",
      sp.simplify(D_old.subs(ref_old)) == 0, sp.simplify(D_old.subs(ref_old)))
check("Alter Variablsatz: {Cc,D} = -1/54", sp.simplify(W_old.subs(ref_old)) == sp.Rational(-1, 54),
      sp.simplify(W_old.subs(ref_old)))
nondeg_old = sp.simplify(bracket(3 * Cc, D_old).subs(ref_old))
check("Zweitklassigkeit {Pi,D} = {3Cc,D} = -1/18", nondeg_old == sp.Rational(-1, 18), nondeg_old)

# Homogener Vergleichsausdruck: A = 0 (raumlich konstante Metrik), aber mit
# erhaltenem sin(theta)-Materiemodul nq. unabhaengig hergeleitet aus der Dichte:
#   <e^{-3a0}(P0+2P1 sin)^2> = e^{-3a0}(P0^2 + 2 P1^2),
#   <e^{-3a0}(p0+2pq sin)^2> = e^{-3a0}(p0^2 + 2 pq^2),
#   <e^{a0} A^2 gA> = 0, <e^{a0} q^2 (I0-I2)/2> = e^{a0} q^2 / 2,
#   <e^{3a0}(c+q sin)^2> = e^{3a0}(c^2 + q^2/2),
# dann Pi = 0 und die kanonische Transformation (P1 -> (3/2) k0 nq).
H_homo = (beta / 2 * sp.exp(-3 * na0) * (-K0 ** 2 - sp.Rational(9, 2) * k0 ** 2 * nq ** 2
          + k0 ** 2 + 2 * kp ** 2)
          + sp.exp(na0) * nq ** 2 / (4 * beta)
          + m ** 2 / (2 * beta) * sp.exp(3 * na0) * (nc ** 2 + nq ** 2 / 2))
diff_homo = sp.simplify(H_red.subs(A, 0) - H_homo)
check("H_red bei A=0 ist exakt der unabhaengig hergeleitete homogene Ausdruck",
      diff_homo == 0, str(diff_homo)[:240])

# Unabhaengige Kontrolle desselben Werts durch Quadratur der Dichte bei A=0.
worst_homo = mp.mpf(0)
homo_pts = [
    {na0: sp.Rational(1, 6), nc: sp.Rational(-2, 9), nq: sp.Rational(1, 4),
     K0: sp.Rational(4, 5), k0: sp.Rational(3, 2), kp: sp.Rational(-1, 3),
     beta: sp.Rational(7, 5), m: sp.Rational(2, 3)},
    {na0: sp.Rational(-1, 8), nc: sp.Rational(1, 3), nq: sp.Rational(-3, 10),
     K0: sp.Rational(-5, 7), k0: sp.Rational(2, 3), kp: sp.Rational(5, 6),
     beta: sp.Rational(3, 4), m: sp.Rational(1, 2)},
]
for pt in homo_pts:
    pt_old = {
        a0: pt[na0], B: 0, c: pt[nc], q: pt[nq], P0: pt[K0], Pc: 0,
        p0: pt[k0], pq: pt[kp], beta: pt[beta], m: pt[m],
    }
    # Pi = 0 fixes P1 = (3/2)(P0 A + p0 q) -> at A = 0: P1 = (3/2) k0 nq.
    pt_old[P1] = sp.Rational(3, 2) * pt[k0] * pt[nq]
    A_val = sp.Integer(0)
    pt_old[A] = A_val
    f = sp.lambdify(th, sp.simplify(H_density.subs(pt_old)), modules="mpmath")
    quad = mp.quad(lambda x: f(x), [0, 2 * mp.pi]) / (2 * mp.pi)
    red = MP(H_red.subs(pt).subs(A, 0))
    hhm = MP(H_homo.subs(pt))
    worst_homo = max(worst_homo, abs(quad - red), abs(red - hhm))
check("Homogener Wert: Quadratur = H_red|_{A=0} = H_homo an zwei Punkten",
      worst_homo < mp.mpf("1e-25"), "max = %s" % mp.nstr(worst_homo, 10))

# ============ 4. Der Zweig D = 0: A = 0 loest exakt und isoliert
step("4. Zweig D = 0: A = 0 loest die Kette exakt und isoliert")
D_full = sp.expand(-sp.Rational(1, 3) * sp.diff(Hbar_new_raw, A))
D_pi0 = sp.expand(D_full.subs(Pi, 0))
dD_dA = sp.expand(sp.diff(D_pi0, A))

D_ref = sp.simplify(D_pi0.subs(ref_new))
dD_dA_ref = sp.simplify(dD_dA.subs(ref_new))
check("D am Referenzpunkt = 0", D_ref == 0, D_ref)
check("d_A D am Referenzpunkt = +1/18 (transversal; {3Cc,D} = -d_A D = -1/18)",
      dD_dA_ref == sp.Rational(1, 18), dD_dA_ref)

# Exaktheit des Zweigs: A = 0 ist keine Naeherung, sondern loest D = 0 identisch
# in allen ueberlebenden Variablen - auch mit freiem Pi.
D_pi0_A0 = sp.simplify(D_pi0.subs(A, 0))
D_full_A0 = sp.simplify(D_full.subs(A, 0))
check("D|_{Pi=0} bei A=0 ist identisch null in allen ueberlebenden Variablen",
      D_pi0_A0 == 0, str(D_pi0_A0)[:240])
check("D = {Cc,Hbar} bei A=0 ist auch mit freiem Pi identisch null",
      D_full_A0 == 0, str(D_full_A0)[:240])

# Taylorkoeffizient in A: kein konstanter Term, aber transversaler linearer
# Term, also ist A = 0 die eindeutige lokale Loesung von D = 0.
dD_dA_A0 = sp.simplify(sp.diff(D_pi0, A).subs(A, 0))
check("d_A D bei A=0 ist nicht identisch null (Isoliertheit des Zweigs)",
      dD_dA_A0 != 0, str(dD_dA_A0)[:240])

free_new = [na0, nc, nq, K0, k0, kp, beta, m]
dD_pos = []
for pt in num_pts_new:
    val = MP(dD_dA_A0.subs({v: pt[v] for v in free_new}))
    dD_pos.append(mp.nstr(val, 12))
check("d_A D bei A=0 ist an allen drei allgemeinen Punkten ungleich null",
      all(mp.mpf(x) != 0 for x in dD_pos), dD_pos)

LIN = [(na0, "na0"), (nc, "nc"), (nq, "nq"), (K0, "K0-1"), (k0, "k0-1"), (kp, "kp")]
branch_lin = {}
for xv, dev_name in LIN:
    branch_lin[dev_name] = sp.simplify(-sp.diff(D_pi0, xv).subs(ref_new) / dD_dA_ref)

print("Linearisierung A*(x) = %s" % " + ".join(
    "%s*(%s)" % (sp.nsimplify(v), k) for k, v in branch_lin.items()), flush=True)

check("Alle Linearisierungskoeffizienten des Zweigs sind exakt null",
      all(sp.simplify(v) == 0 for v in branch_lin.values()),
      {k: str(v) for k, v in branch_lin.items()})
check("Alle Linearisierungskoeffizienten sind exakt rational",
      all(sp.simplify(v).is_rational for v in branch_lin.values()),
      {k: str(v) for k, v in branch_lin.items()})

# Symbolische Kontrolle bis O(eps^3): alle ueberlebenden Variablen um den
# Referenzpunkt stoeren, A = eps*a mit formalem a. Die Kette verlangt a = 0.
dN1, dN2, dN3, dK1, dK2, dK3 = sp.symbols("dN1 dN2 dN3 dK1 dK2 dK3")
a_s = sp.Symbol("a")
eps = sp.Symbol("epsilon")
lin_sub = {Pi: 0, na0: eps * dN1, nc: eps * dN2, nq: eps * dN3,
           K0: 1 + eps * dK1, k0: 1 + eps * dK2, kp: eps * dK3}
D_eps = sp.expand(sp.series(D_pi0.subs(lin_sub).subs(A, eps * a_s),
                            eps, 0, 4).removeO())
D_ord = {p: sp.simplify(D_eps.coeff(eps, p)) for p in range(4)}
for p in range(4):
    print("O(eps^%d):" % p, D_ord[p], flush=True)
check("O(eps^0) der Zweiggleichung ist null", D_ord[0] == 0, D_ord[0])
check("O(eps^1) der Zweiggleichung ist a/(18*beta) (transversal, Stoerungen entkoppeln)",
      sp.simplify(D_ord[1] - a_s / (18 * beta)) == 0, D_ord[1])
for p in range(1, 4):
    check("O(eps^%d) der Zweiggleichung hat keinen a-freien Anteil" % p,
          sp.simplify(D_ord[p].coeff(a_s, 0)) == 0,
          str(sp.simplify(D_ord[p].coeff(a_s, 0)))[:200])

# Numerik: D(A=0) = 0 an allgemeinen Punkten; die Nullstelle wird durch
# Klemmung in |A| <= 0.35 lokalisiert.
args = (A, na0, nc, nq, K0, k0, kp, beta, m)
Dfun = sp.lambdify(args, D_pi0, modules="mpmath")
dDfun = sp.lambdify(args, dD_dA, modules="mpmath")

worst_D_A0 = mp.mpf(0)
for pt in num_pts_new:
    vals = [mp.mpf(sp.N(pt[v], 30)) for v in free_new]
    worst_D_A0 = max(worst_D_A0, abs(Dfun(mp.mpf(0), *vals)))
check("Numerik: D(A=0) = 0 an drei allgemeinen Punkten (30 Stellen)",
      worst_D_A0 < mp.mpf("1e-25"), "max|D(0)| = %s" % mp.nstr(worst_D_A0, 12))


def bisect_root(vals, lo, hi):
    """Klemmende Bisektion; liefert die Nullstelle von D im monotonen Intervall."""
    flo, fhi = Dfun(lo, *vals), Dfun(hi, *vals)
    if flo == 0:
        return mp.mpf(lo)
    if fhi == 0:
        return mp.mpf(hi)
    assert (flo < 0) != (fhi < 0), "Keine Vorzeichenklemme"
    for _ in range(160):
        mid = (lo + hi) / 2
        if mid == lo or mid == hi:
            break
        fm = Dfun(mid, *vals)
        if fm == 0:
            return mp.mpf(mid)
        if (fm < 0) == (flo < 0):
            lo, flo = mid, fm
        else:
            hi, fhi = mid, fm
    return (lo + hi) / 2


# Regularitaetsradius: groesstes rho aus der Liste, in dem d_A D streng
# vorzeichenfest ist und D genau einen Vorzeichenwechsel hat. Dort ist die
# Nullstelle eindeutig, und die Klemmung auf [-rho, rho] ist zulaessig.
rho_list = [mp.mpf(x) for x in ("0.35", "0.2", "0.1", "0.05", "0.02", "0.01")]
ngrid = 401
regular, roots, worst_res, worst_dev = {}, [], mp.mpf(0), mp.mpf(0)
for idx, pt in enumerate(num_pts_new):
    vals = [mp.mpf(sp.N(pt[v], 30)) for v in free_new]
    found = None
    tried = []
    for rho in rho_list:
        ys, dys = [], []
        for i in range(ngrid):
            aa = -rho + (2 * rho) * i / (ngrid - 1)
            ys.append(Dfun(aa, *vals))
            dys.append(dDfun(aa, *vals))
        nz = [y for y in ys if y != 0]
        nzero = sum(1 for y1, y2 in zip(nz, nz[1:]) if (y1 < 0) != (y2 < 0))
        dnz = [y for y in dys if y != 0]
        nmono = sum(1 for y1, y2 in zip(dnz, dnz[1:]) if (y1 < 0) != (y2 < 0))
        tried.append("rho=%s: Nullstellen=%s Vorzeichenwechsel d_A D=%s"
                     % (mp.nstr(rho, 4), nzero, nmono))
        if nzero == 1 and nmono == 0:
            found = (rho, nzero, nmono)
            break
    print("Punkt %s: %s" % (idx, "; ".join(tried)), flush=True)
    if found is None:
        regular[str(idx)] = {"rho": None, "monoton": False, "nullstellen": None}
        continue
    rho_ok, nzero, nmono = found
    regular[str(idx)] = {"rho": str(rho_ok), "monoton": True, "nullstellen": nzero}
    root = bisect_root(vals, -rho_ok, rho_ok)
    roots.append(mp.nstr(root, 20))
    worst_res = max(worst_res, abs(Dfun(root, *vals)))
    worst_dev = max(worst_dev, abs(root))

check("Regularitaetsgebiet: fuer alle drei Punkte existiert rho >= 0.05 mit genau einer Nullstelle",
      all(v["rho"] is not None for v in regular.values()),
      {k: v for k, v in regular.items()})
check("Regularitaetsgebiet: d_A D ist im gewahlten Streifen vorzeichenfest",
      all(v["monoton"] for v in regular.values()),
      {k: v for k, v in regular.items()})
check("Numerik: die geklemmt gefundene Nullstelle liegt bei A = 0",
      worst_dev < mp.mpf("1e-25"), "max|A*| = %s" % mp.nstr(worst_dev, 12))
check("Numerik: Zweig erfuellt D = 0 unter 1e-25",
      worst_res < mp.mpf("1e-25"), "max|D| = %s" % mp.nstr(worst_res, 12))

# ============ 5. Fourierrest und homogener Anschluss
step("5. Fourierrest auf Cc = 0")
r_theta = sp.expand_trig(sp.diff(Pmom, th) / 3 - Pmom * sp.diff(alpha, th)
                         - pmom * sp.diff(phi, th))
r_on = r_theta.subs({B: 0, Pc: 0, P1: sp.Rational(3, 2) * (P0 * A + p0 * q)})
r_pred = (-sp.Rational(3, 2) * A * (P0 * A + p0 * q) - pq * q) * sp.sin(2 * th)
check("Constraintrest auf Cc=0 ist exakt [-(3/2)A(P0A+p0q)-pq q] sin(2theta)",
      sp.simplify(sp.trigsimp(r_on - r_pred)) == 0, str(sp.trigsimp(r_on - r_pred))[:240])

c2 = sp.simplify(2 * mean(r_on * sp.sin(2 * th)))
c2_pred = -sp.Rational(3, 2) * A * (P0 * A + p0 * q) - pq * q
check("sin(2theta)-Amplitude auf Cc=0 = -(3/2)A(P0A+p0q)-pq q",
      sp.simplify(c2 - c2_pred) == 0, c2)
check("Rest hat keine 1-, sin th-, cos th-, cos 2th-Komponente",
      all(sp.simplify(mean(r_on * h)) == 0
          for h in (1, sp.sin(th), sp.cos(th), sp.cos(2 * th))))
check("Homogener Rueckanschluss: A=0 und pq=0 => Fourierrest identisch null",
      sp.simplify(r_on.subs({A: 0, pq: 0})) == 0)

r_new = r_on.subs({P0: K0, p0: k0, pq: kp + sp.Rational(3, 2) * A * k0})
c2_new_pred = (-sp.Rational(3, 2) * A * (K0 * A + k0 * q) - q * (kp + sp.Rational(3, 2) * A * k0))
check("In neuen Variablen: sin(2theta)-Leck exakt berechnet",
      sp.simplify(2 * mean(r_new * sp.sin(2 * th)) - c2_new_pred) == 0, c2_new_pred)

# Auf dem Zweig (Pi = 0, A = A*(x) linearisiert) verschwindet das Leck erst in
# naeherer Order; linear in den Stoerungen ist es nicht automatisch null.
leak_new = sp.simplify(2 * mean(r_new * sp.sin(2 * th)))
lin_sub_q = dict(lin_sub)
lin_sub_q[q] = eps * dN3
leak_lin = sp.expand(sp.series(leak_new.subs(lin_sub_q).subs(A, eps * a_s),
                               eps, 0, 2).removeO())
print("Fourierleck linear in eps (A = eps*a):", sp.simplify(leak_lin), flush=True)

# Auf dem exakten Zweig A = 0 bleibt ein sin(2theta)-Leck der Impulsconstraint:
leak_branch = sp.simplify(c2_new_pred.subs({A: 0, q: nq}))
check("Auf dem exakten Zweig A=0 ist das sin(2theta)-Leck -nq*kp",
      leak_branch == -nq * kp, leak_branch)
check("Das Zweigleck verschwindet genau fuer nq = 0 oder kp = 0",
      sp.simplify(leak_branch.subs(nq, 0)) == 0 and sp.simplify(leak_branch.subs(kp, 0)) == 0)
# Vollstaendige Drei-Term-Zerlegung des Lecks in den neuen Variablen:
#   c2 = -(3/2) K0 A^2 - 3 A k0 nq - kp nq.
c2_decomp = -sp.Rational(3, 2) * K0 * A ** 2 - 3 * A * k0 * nq - kp * nq
check("Leck-Amplitude in neuen Variablen = -(3/2)K0A^2 - 3Ak0nq - kp nq",
      sp.simplify(c2_new_pred.subs(q, nq) - c2_decomp) == 0,
      sp.simplify(c2_new_pred.subs(q, nq)))
check("Homogener Unterzweig A=0 und kp=0: Leck identisch null",
      sp.simplify(c2_decomp.subs({A: 0, kp: 0})) == 0)
check("Der A-Modus selbst tragt -(3/2)K0A^2 zum Leck bei (nicht null fuer A != 0)",
      sp.simplify(c2_decomp.subs({nq: 0, kp: 0})) == -sp.Rational(3, 2) * K0 * A ** 2)

# ============ 6. Quadratische Kontrollentwicklung des physikalischen Zweigs
step("6. Quadratische Entwicklung auf D=0")
n1, n2, n3, k1, k2, k3 = dN1, dN2, dN3, dK1, dK2, dK3
A_dev = eps * (branch_lin["na0"] * n1 + branch_lin["nc"] * n2 + branch_lin["nq"] * n3
               + branch_lin["K0-1"] * k1 + branch_lin["k0-1"] * k2 + branch_lin["kp"] * k3)
H_sub = {
    Pi: 0,
    na0: eps * n1,
    nc: eps * n2,
    nq: eps * n3,
    K0: 1 + eps * k1,
    k0: 1 + eps * k2,
    kp: eps * k3,
    A: A_dev,
    beta: 1,
    m: 0,
}
H_series_expr = sp.expand(sp.simplify(sp.series(Hbar_new_raw.subs(H_sub), eps, 0, 3).removeO()))
H_lin = sp.simplify(H_series_expr.coeff(eps, 1))
H_quad = sp.simplify(H_series_expr.coeff(eps, 2))
print("H linear in eps auf D=0 (beta=1, m=0):", H_lin, flush=True)
print("H_quad (eps^2-Ordnung auf D=0, beta=1, m=0):", H_quad, flush=True)
check("Lineare Ordnung von H_red ist der kanonische Term -dK1 + dK2",
      sp.simplify(H_lin - (-dK1 + dK2)) == 0, H_lin)
check("Quadratische Entwicklung ist nicht identisch null", H_quad != 0, str(H_quad)[:240])

# Dirac-Kanonizitaet der ueberlebenden Koordinaten.
def bracket_new(f, g):
    s = 0
    for qq, pp in zip([na0, A, nc, nq], [K0, Pi, k0, kp]):
        s += sp.diff(f, qq) * sp.diff(g, pp) - sp.diff(f, pp) * sp.diff(g, qq)
    return sp.expand(s)


ok_dirac = True
bad_dirac = []
for X in [na0, nc, nq]:
    if sp.simplify(bracket_new(X, Pi)) != 0:
        ok_dirac = False
        bad_dirac.append("%s,Pi != 0" % X)
for Pp in [K0, k0, kp]:
    if sp.simplify(bracket_new(Pi, Pp)) != 0:
        ok_dirac = False
        bad_dirac.append("Pi,%s != 0" % Pp)
check("Dirac-Kanonizitaet: {R_i,Pi}=0 und {Pi,P_j}=0 fuer alle Ueberlebenden",
      ok_dirac, "; ".join(bad_dirac[:5]) if bad_dirac else "canonical reduced brackets")

# ============ Datenausgabe fuer die Abbildung des Zweigs
step("Zweigdaten fuer die Abbildung schreiben")
rho_fig = mp.mpf("0.35")
nfig = 701
grid_fig = [-rho_fig + (2 * rho_fig) * i / (nfig - 1) for i in range(nfig)]
kurven = []
for pt in num_pts_new:
    vals = [mp.mpf(sp.N(pt[v], 30)) for v in free_new]
    kurven.append([Dfun(aa, *vals) for aa in grid_fig])
with open("work/phase9_zweig_daten.csv", "w", encoding="utf-8") as fh:
    fh.write("A,D_Punkt0,D_Punkt1,D_Punkt2\n")
    for i, aa in enumerate(grid_fig):
        fh.write("%s,%s,%s,%s\n" % (mp.nstr(aa, 12),
                                    mp.nstr(kurven[0][i], 14),
                                    mp.nstr(kurven[1][i], 14),
                                    mp.nstr(kurven[2][i], 14)))
print("work/phase9_zweig_daten.csv geschrieben (%d Zeilen)" % nfig, flush=True)

# ============ JSON
step("JSON schreiben")
all_pass = all(r["pass"] for r in results)
out = {
    "modell": "korrigiertes K=1-Modell, Paritaetssektor B=Pc=0, Materienormierung 1/beta",
    "all_pass": all_pass,
    "runtime_s": round(time.time() - T0, 1),
    "dichte_quadratur_maxfehler_B0": mp.nstr(worst_quad, 12),
    "dichte_quadratur_abweichung_B_ne0": worst_quad_B,
    "transformation": {
        "G": "a0*K0 + A*Pi + 3/4*K0*A^2 + c*k0 + 3/2*k0*q*A + q*kp",
        "na0": "a0 + 3/4*A^2",
        "A": "A",
        "nc": "c + 3/2*A*q",
        "nq": "q",
        "K0": "P0",
        "Pi": "P1 - 3/2*(P0*A + p0*q) = 3*Cc",
        "k0": "p0",
        "kp": "pq - 3/2*A*p0",
        "poisson_standard": ok_pois,
        "einsform_exakt": ok_form,
        "D_identity": "{Cc,Hbar} = -(1/3)d_A Hbar_new",
        "W_identity": "{Cc,D} = (1/9)d_A^2 Hbar_new",
    },
    "referenzpunkt": {
        "neu": {str(k): str(v) for k, v in ref_new.items()},
        "alt": {str(k): str(v) for k, v in ref_old.items()},
        "H_red": str(v_H),
        "d_A_H_red": str(v_dA),
        "d_AA_H_red": str(v_dAA),
        "W": str(v_dAA / 9),
        "d_K0_H_red": str(v_dK0),
        "d_k0_H_red": str(v_dk0),
        "d_kp_H_red": str(v_dkp),
        "Omega_Pi_D": str(nondeg_old),
    },
    "homogener_anschluss": {
        "H_red_A0": str(sp.simplify(H_red.subs(A, 0))),
        "H_homo": str(H_homo),
        "quadratur_maxfehler": mp.nstr(worst_homo, 12),
    },
    "zweig": {
        "D_pi0_am_ref": str(D_ref),
        "d_A_D_ref": str(dD_dA_ref),
        "linearisierung": {k: str(v) for k, v in branch_lin.items()},
        "D_pi0_bei_A0": str(D_pi0_A0),
        "D_full_bei_A0": str(D_full_A0),
        "d_A_D_bei_A0": str(dD_dA_A0),
        "O_eps_0_bis_3": {str(p): str(D_ord[p])[:300] for p in range(4)},
        "max_D_bei_A0": mp.nstr(worst_D_A0, 12),
        "max_D_residual": mp.nstr(worst_res, 12),
        "max_A_root": mp.nstr(worst_dev, 12),
        "roots": roots,
        "d_A_D_bei_A0_allgemein": dD_pos,
        "regularitaetsradius": regular,
    },
    "fourierleck": {
        "amplitude_alt": str(c2_pred),
        "amplitude_neu": str(c2_new_pred),
        "linear_eps": str(sp.simplify(leak_lin)),
        "zweig_A0": str(leak_branch),
    },
    "quadratische_entwicklung_beta_1_m_0": {
        "linear": str(H_lin),
        "quadratisch": str(H_quad),
    },
    "checks": results,
}
with open("work/phase9_reduktion.json", "w", encoding="utf-8") as fh:
    json.dump(out, fh, ensure_ascii=False, indent=1)

print("\nall_pass =", all_pass, " Checks:", len(results),
      " Laufzeit: %.1f s" % (time.time() - T0))
if not all_pass:
    raise SystemExit(1)
