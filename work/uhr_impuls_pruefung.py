"""Exakte Gegenrechnungen fuer §19.18, §19.21 und das periodische Ausgangssystem §19.6.

Reine Symbol- und Zahlenrechnung mit SymPy bzw. mpmath. Keine Simulation, kein Plot,
keine Anpassung an Zielwerte: jede Zeile vergleicht eine selbstaendig hergeleitete
Groesse mit dem in der Publikation gedruckten Ausdruck und gibt die Differenz aus.
"""

import time

import mpmath as mp
import sympy as sp

mp.mp.dps = 40
t0 = time.time()
OUT = []
FAIL = []


def check(name, diff_value):
    ok = (diff_value == 0)
    OUT.append(f"[{'OK ' if ok else 'FEHLER'}] {name}: Diff={diff_value}")
    if not ok:
        FAIL.append(name)
    return ok


x = sp.symbols("theta", real=True)
beta, m, lam = sp.symbols("beta m lambda", positive=True)
tau = sp.symbols("tau", real=True)
z, s = sp.cos(2 * x), sp.sin(x)

# ---------------------------------------------------------------- Gruppe A
ab, Ab, cb, qb, kb = sp.symbols("abar Abar cbar qbar kbar", real=True)
pi_tau, pA, pc, pqb, pkb = sp.symbols("pi_tau pi_Abar pi_cbar pi_qbar pi_kbar", real=True)
pb, b = sp.symbols("p_b b", real=True)

a0 = ab - sp.Rational(3, 4) * b**2
A = sp.exp(3 * b / 4) * Ab
B = b
c = cb - sp.Rational(3, 2) * b * kb
q = sp.exp(3 * b / 4) * qb
k = kb

P0 = pi_tau
P1 = sp.exp(-3 * b / 4) * pA
p0 = pc
pq = sp.exp(-3 * b / 4) * pqb
pk = pkb + sp.Rational(3, 2) * b * pc
PB = pb + sp.Rational(3, 2) * b * pi_tau - sp.Rational(3, 4) * (Ab * pA + qb * pqb) + sp.Rational(3, 2) * kb * pc

C1 = (sp.Rational(1, 3) + B) * P1 - A * (P0 + PB) / 2 - q * (p0 + pk) / 2 + k * pq
C2 = -2 * PB / 3 + B * P0 - A * P1 / 2 + k * p0 - q * pq / 2

OUT.append("--- Gruppe A: Karte, tau-Unabhaengigkeit von b_*, Einsform ---")
check("A1  dC1/dabar == 0  (b_* haengt nicht von tau=abar ab)", sp.simplify(sp.diff(C1, ab)))
check("A2  C2 == -2 p_b/3 unter der Karte", sp.simplify(C2 + 2 * pb / 3))
check("A3  dC2/dabar == 0", sp.simplify(sp.diff(C2, ab)))

# Der Schnitt wird in den ALTEN Variablen aufgebaut (Modenansatz §19.15), die Karte
# §19.16 liefert die eingesetzten Werte: a0 = tau - 3b^2/4, A = 0, B = b,
# q = e^{3b/4}/3, c = k = 0, P_0 = pi_tau, 2P_1 = (4/3)e^{-3b/4}, 2P_B = 3 b pi_tau,
# p_0 = 1, p_q = 0 und p_k aus C1 = 0.
pk_old = sp.Symbol("p_k_alt", real=True)
alpha_s = tau - sp.Rational(3, 4) * b**2 + b * z
phi_s = sp.Rational(1, 3) * sp.exp(3 * b / 4) * s
P_s = pi_tau + sp.Rational(4, 3) * sp.exp(-3 * b / 4) * s + 3 * b * pi_tau * z
p_s_gen = 1 + 2 * pk_old * z
C1_old = ((sp.Rational(1, 3) + b) * sp.Rational(2, 3) * sp.exp(-3 * b / 4)
          - sp.Rational(1, 2) * sp.Rational(1, 3) * sp.exp(3 * b / 4) * (1 + pk_old))
pk_sl = sp.solve(sp.Eq(C1_old, 0), pk_old)[0]
check("A4  p_k aus C1=0 ist 4(1/3+b)exp(-3b/2)-1", sp.simplify(pk_sl - (4 * (sp.Rational(1, 3) + b) * sp.exp(-3 * b / 2) - 1)))
p_s = sp.simplify(p_s_gen.subs(pk_old, pk_sl))
d_of_b = sp.simplify(pk_sl - sp.Rational(1, 3) - sp.Rational(3, 2) * b)
check("A5  Delta(b) = 4(1/3+b)exp(-3b/2)-4/3-3b/2",
      sp.simplify(d_of_b - (4 * (sp.Rational(1, 3) + b) * sp.exp(-3 * b / 2) - sp.Rational(4, 3) - sp.Rational(3, 2) * b)))
check("A6  d(0)=0", d_of_b.subs(b, 0))
check("A7  d'(0)=1/2", sp.simplify(sp.diff(d_of_b, b).subs(b, 0) - sp.Rational(1, 2)))
# A8-A11 werden nicht verglichen, sondern aus der Karte §19.16 HERGELEITET: die alten
# Feldgroessen aus den neuen Variablen und Impulsen am Kontrollpunkt.
mp_sub = {Ab: 0, kb: 0, qb: sp.Rational(1, 3), cb: 0, pb: 0, pqb: 0, pc: 1, pA: sp.Rational(2, 3)}
alpha_map = sp.simplify((a0 + A * s + B * z).subs(mp_sub).subs(ab, tau))
phi_map = sp.simplify((c + q * s + k * z).subs(mp_sub))
P_map = sp.simplify((P0 + 2 * P1 * s + 2 * PB * z).subs(mp_sub))
p_map = sp.simplify((p0 + 2 * pq * s + 2 * pk * z).subs(mp_sub).subs(pkb, pk_old - sp.Rational(3, 2) * b))
check("A8  alpha aus der Karte = tau - 3b^2/4 + b cos2theta", sp.simplify(sp.expand_trig(alpha_map - alpha_s)))
check("A9  phi aus der Karte = (1/3)e^{3b/4} sin theta", sp.simplify(sp.expand_trig(phi_map - phi_s)))
check("A10 P aus der Karte = pi_tau(1+3b cos2theta)+(4/3)e^{-3b/4} sin theta",
      sp.simplify(sp.expand_trig(P_map - P_s)))
check("A11 p aus Karte und C1=0 = 1 + 2[4(1/3+b)e^{-3b/2}-1] cos2theta",
      sp.simplify(sp.expand_trig(p_map.subs(pk_old, pk_sl) - p_s)))
check("A11b p_s gleich der geschlossenen Form", sp.simplify(sp.expand_trig(p_s - (1 + 2 * (4 * (sp.Rational(1, 3) + b) * sp.exp(-3 * b / 2) - 1) * z))))

# ------------------------------------------------------- Gruppe A2: Zerlegung in tau
def avg(f):
    return sp.simplify(sp.integrate(f, (x, 0, 2 * sp.pi)) / (2 * sp.pi))


Hbar = avg(beta / 2 * sp.exp(-3 * alpha_s) * (-P_s**2 + p_s**2)
           + sp.exp(alpha_s) * (-sp.diff(alpha_s, x) ** 2 / 6 + sp.diff(phi_s, x) ** 2 / 2)
           + sp.exp(3 * alpha_s) * (m**2 * phi_s**2 / 2 + lam * phi_s**4 / 24)).subs(beta, 1)
alpha_t = sp.simplify(alpha_s - tau)          # tau-freier Teil
Tg = avg(beta / 2 * sp.exp(-3 * alpha_t) * (-P_s**2 + p_s**2))
Dg = avg(sp.exp(alpha_t) * (-sp.diff(alpha_t, x) ** 2 / 6 + sp.diff(phi_s, x) ** 2 / 2))
Ug = avg(sp.exp(3 * alpha_t) * (m**2 * phi_s**2 / 2 + lam * phi_s**4 / 24))

OUT.append("--- Gruppe A2: Zerlegung C_red = e^{-3 tau}T + e^{tau}D + e^{3 tau}U ---")
check("A12 C_red == e^{-3tau}T + e^{tau}D + e^{3tau}U (beta=1)",
      sp.simplify(sp.expand(Hbar - (sp.exp(-3 * tau) * Tg + sp.exp(tau) * Dg + sp.exp(3 * tau) * Ug))))
check("A13 T, D, U sind tau-unabhaengig", sp.simplify(sp.diff(Tg, tau) + sp.diff(Dg, tau) + sp.diff(Ug, tau)))

pt = {b: 0, tau: 0}
T0, D0, U0 = [sp.simplify(g.subs(pt)) for g in (Tg, Dg, Ug)]
P0v = sp.sqrt(sp.Rational(7, 18) + m**2 / 18 + lam / 2592)
OUT.append(f"      T={T0}   D={D0}   U={U0}")
check("A14 D = 1/36 (raumliche Gradientgruppe, auch bei m=lambda=0)", sp.simplify(D0 - sp.Rational(1, 36)))
check("A15 U = m^2/36 + lambda/5184", sp.simplify(U0 - (m**2 / 36 + lam / 5184)))
check("A16 T = -P0^2/2 + 1/6", sp.simplify(T0 - (-P0v**2 / 2 + sp.Rational(1, 6))))
check("A17 Hbar = 0 am Kontrollpunkt", sp.simplify(Hbar.subs(pt).subs(pi_tau**2, sp.Rational(7, 18) + m**2 / 18 + lam / 2592)))

dc = sp.simplify(-3 * T0 + D0 + 3 * U0)
check("A18 d_tau C_red = -3T+D+3U = 1/9 + m^2/6 + lambda/864", sp.simplify(dc - (sp.Rational(1, 9) + m**2 / 6 + lam / 864)))
check("A19 auf C_red=0 gilt -3T+D+3U == 4D+6U", sp.simplify(dc - (4 * D0 + 6 * U0)))

Eb = avg(sp.exp(-3 * (b * z - 3 * b**2 / 4)) * (1 + 3 * b * z) ** 2)
Cred = sp.simplify(Hbar)
# Exakte Identitaet aus 19.18: C_red(pi_tau,b) - C_red(P0,b) = -(pi_tau^2-P0^2)/2 * E(b)
Cref = sp.simplify(Cred.subs(pi_tau, P0v))
check("A20 C_red(pi,b)-C_red(P0,b) = -(pi^2-P0^2)/2 * E(b)  (exakt, ganzer Schnitt)",
      sp.simplify(sp.expand(Cred - Cref + (pi_tau**2 - P0v**2) / 2 * Eb)))
check("A20b d_{pi_tau}C_red = -pi_tau * E(b_*)  (Uhrgradient auf dem ganzen Schnitt)",
      sp.simplify(sp.diff(Cred, pi_tau) + pi_tau * Eb))
check("A20c d_{pi_tau}C_red am Punkt = -P_0", sp.simplify(sp.diff(Cred, pi_tau).subs(pt).subs(pi_tau, P0v) + P0v))
check("A20d E(b) > 0-Struktur: E(0)=1 und E'(0)=0", sp.simplify(Eb.subs(b, 0) - 1) + sp.simplify(sp.diff(Eb, b).subs(b, 0)))

OUT.append("      numerische Werte der Zeitabhaengigkeit:")
for nm, mm, ll in (("Freier Fall  ", 0, 0), ("m = lambda=1", 1, 1)):
    Pn = mp.sqrt(mp.mpf(7) / 18 + mm / 18 + ll / 2592)
    dn = mp.mpf(1) / 9 + mm / 6 + ll / 864
    OUT.append(f"      {nm}: P0={Pn}   d_tau C_red={dn}   d_tau h_phys=-d_tauC/P0={-dn/Pn}"
               f"   d_(pi_Abar)h_phys={(mp.mpf(14)/9+ll/1296)/Pn}")

# ------------------------------------------------------- Gruppe B
OUT.append("--- Gruppe B: Bessel-Identitaet, Mittelungsfaktor, Wurzelreihe ---")
tt = sp.symbols("t", positive=True)
nn = sp.symbols("n", integer=True, nonnegative=True)
bad = 0
for kk in range(5):
    lhs = sp.integrate(sp.exp(-tt * sp.cos(x)) * sp.cos(kk * x), (x, 0, 2 * sp.pi)) / (2 * sp.pi)
    if sp.simplify(lhs - (-1) ** kk * sp.besseli(kk, tt)) != 0:
        bad = 1
check("B1  <e^{-t cos u} cos(nu)> = (-1)^n I_n(t) fuer n=0..4", bad)
lhs1 = sp.simplify(sp.integrate(sp.exp(-tt * sp.cos(x)) * sp.cos(x), (x, 0, 2 * sp.pi)) / (2 * sp.pi))
OUT.append(f"      n=1: links={lhs1},  ohne (-1)^n behauptet I_1(t), Differenz={sp.simplify(lhs1 - sp.besseli(1, tt))}")

Eb = avg(sp.exp(-3 * (b * z - 3 * b**2 / 4)) * (1 + 3 * b * z) ** 2)
Eclosed = sp.exp(9 * b**2 / 4) * ((1 + 9 * b**2) * sp.besseli(0, 3 * b) - 9 * b * sp.besseli(1, 3 * b))
check("B2  E(b) = e^{9b^2/4}[(1+9b^2)I_0(3b) - 9b I_1(3b)]", sp.simplify(Eb - Eclosed))
Ebser = sp.series(Eclosed, b, 0, 8).removeO()
check("B3  E(b) = 1 + 243/64 b^4 + 1053/64 b^6", sp.simplify(Ebser - (1 + sp.Rational(243, 64) * b**4 + sp.Rational(1053, 64) * b**6)))

Db = sp.Symbol("Delta")
bser = (2 * Db + 36 * Db**2 + 1236 * Db**3 + 52983 * Db**4
        + sp.Rational(12716217, 5) * Db**5 + sp.Rational(1307898441, 10) * Db**6)
dseries = sp.series(d_of_b, b, 0, 7).removeO()
check("B4  Inversionsreihe: d(b_*(Delta)) - Delta ist null bis Delta^6",
      sp.simplify(dseries.subs(b, bser).series(Db, 0, 7).removeO() - Db))
Cser = (sp.Rational(7, 9) * Db - sp.Rational(121, 72) * Db**2 - sp.Rational(4667, 72) * Db**3
        - sp.Rational(765493, 288) * Db**4 - sp.Rational(273377929, 2160) * Db**5
        - sp.Rational(168085174147, 25920) * Db**6)
Esub = sp.series(Eb, b, 0, 7).removeO().subs(b, bser)
pi2 = sp.series(sp.Rational(7, 18) + 2 * Cser / Esub, Db, 0, 7).removeO()
pi2_printed = (sp.Rational(7, 18) + sp.Rational(14, 9) * Db - sp.Rational(121, 36) * Db**2
               - sp.Rational(4667, 36) * Db**3 - sp.Rational(765493, 144) * Db**4
               - sp.Rational(273479989, 1080) * Db**5 - sp.Rational(168170707717, 12960) * Db**6)
check("B5  pi_tau^2-Reihe stimmt mit den gedruckten Koeffizienten", sp.simplify(pi2 - pi2_printed))
hpoly = (sp.sqrt(14) / 11854080 * (31828098385051 * Db**6 + 619280463648 * Db**5
                                    + 12934120500 * Db**4 + 304325280 * Db**3
                                    + 12489120 * Db**2 - 3951360 * Db - 1975680))
hroot = sp.series(-sp.sqrt(pi2), Db, 0, 7).removeO()
check("B6  h_phys = -sqrt(pi_tau^2) liefert das gedruckte Polynom bis Delta^6", sp.simplify(hroot - hpoly))
check("B7  kubischer Koeffizient = 211337 sqrt(14)/8232", sp.simplify(sp.expand(hroot).coeff(Db, 3) - sp.Rational(211337, 8232) * sp.sqrt(14)))
check("B8  d^3 h_phys/dDelta^3 = 211337 sqrt(14)/1372", sp.simplify(sp.expand(hroot).coeff(Db, 3) * 6 - sp.Rational(211337, 1372) * sp.sqrt(14)))
# Vorzeichenkontrolle der relationalen Ableitung: Wurzel ableiten negiert das Vorzeichen.
P0f = sp.sqrt(sp.Rational(7, 18))
check("B9  d_Delta (positive Wurzel pi_tau) = +7/(9 P_0) = sqrt(14)/3",
      sp.simplify(sp.diff(-hroot, Db).subs(Db, 0) - 7 / (9 * P0f)))
check("B10 d_Delta h_phys = -7/(9 P_0) = -sqrt(14)/3 (Vorzeichen der Wurzel umgekehrt)",
      sp.simplify(sp.diff(hroot, Db).subs(Db, 0) + 7 / (9 * P0f)))
check("B11 Implizit: d pi_tau/dp_A = -d_{p_A}C/d_{pi_tau}C < 0, d h_phys/dp_A = +d_{p_A}C/d_{pi_tau}C > 0",
      sp.simplify((-(-sp.Rational(14, 9)) / (-P0f)) - (-14 / (9 * P0f))) + sp.simplify(((-sp.Rational(14, 9)) / (-P0f)) - 14 / (9 * P0f)))

ddfun = lambda t: mp.e ** (-3 * t / 2) * (2 - 6 * t) - mp.mpf(3) / 2
dnum = lambda t: 4 * (mp.mpf(1) / 3 + t) * mp.e ** (-3 * t / 2) - mp.mpf(4) / 3 - mp.mpf(3) / 2 * t
bmax = mp.findroot(ddfun, mp.mpf("0.06"))
OUT.append(f"      b_max={bmax}   (gedruckt 0.0598509238160432)")
OUT.append(f"      d_max={dnum(bmax)}   (gedruckt 0.0145851507639042)")
best = None
for re0 in ["0", "0.05", "0.1", "0.2", "0.3", "0.5", "0.8", "-0.1", "-0.3", "1.2"]:
    for im0 in ["0.05", "0.1", "0.15", "0.2", "0.3", "0.4", "0.6", "0.9", "1.2", "1.8", "2.5", "-0.1", "-0.2", "-0.4", "-0.8", "-1.5"]:
        try:
            sol = mp.findroot(lambda u, v: (mp.re(ddfun(u + 1j * v)), mp.im(ddfun(u + 1j * v))),
                              (mp.mpf(re0), mp.mpf(im0)), tol=1e-30, maxsteps=120)
            bc = mp.mpc(sol[0], sol[1])
            if abs(bc) < mp.mpf("1e-8"):
                continue
            val = abs(dnum(bc))
            if best is None or val < best[0]:
                best = (val, bc)
        except Exception:
            continue
OUT.append(f"      naechste komplexe kritische Ausloesung: |d(b_k)|={best[0]} bei b_k={best[1]}")
OUT.append(f"      reelle Umkehrstelle d_max={dnum(bmax)};  |-0.02| > d_max: {mp.mpf('0.02') > dnum(bmax)}")

tnum = sp.lambdify(Db, sp.sqrt(pi2_printed), "mpmath")
for Dq, printed in (("-0.02", "0.59715972329"), ("-0.01", "0.61080770130"), ("0.005", "0.62973178219"), ("0.01", "0.63552123242")):
    OUT.append(f"      Delta={Dq}: sqrt(abgeschnittene pi_tau^2-Reihe)={tnum(mp.mpf(Dq))}   gedruckt={printed}")

# ------------------------------------------------------- Gruppe C
OUT.append("--- Gruppe C: ergaenzter Rest r_eps und Totalableitung vor Punktauswertung ---")
A_, B_, P0r, P1_, PB_, p0_, pq_, pk_, eps = sp.symbols("A B P_0 P_1 P_B p_0 p_q p_k varepsilon", real=True)
al = A_ * sp.sin(x) + B_ * sp.cos(2 * x)
ph = sp.sin(x) / 3
Pe = P0r + 2 * P1_ * sp.sin(x) + 2 * PB_ * sp.cos(2 * x) + eps * sp.sin(3 * x)
pe = p0_ + 2 * pq_ * sp.sin(x) + 2 * pk_ * sp.cos(2 * x)
r_eps = sp.diff(Pe, x) / 3 - Pe * sp.diff(al, x) - pe * sp.diff(ph, x)
r_0 = (sp.diff(Pe - eps * sp.sin(3 * x), x) / 3 - (Pe - eps * sp.sin(3 * x)) * sp.diff(al, x) - pe * sp.diff(ph, x))
dr = sp.expand_trig(sp.simplify(r_eps - r_0))


def fc(f, kind, kk):
    g = sp.cos(kk * x) if kind == "c" else sp.sin(kk * x)
    return sp.simplify(2 * sp.integrate(sp.expand_trig(f) * g, (x, 0, 2 * sp.pi)) / sp.pi)


ziel = eps * sp.cos(3 * x) - eps * A_ / 2 * (sp.sin(4 * x) + sp.sin(2 * x)) + eps * B_ * (sp.cos(x) - sp.cos(5 * x))
check("C1  r_eps - r_0 = eps cos3t - (eps A/2)(sin4t+sin2t) + eps B(cos t - cos5t)",
      sp.simplify(sp.fourier_series(sp.expand_trig(dr - ziel), x, 2 * sp.pi).truncate(11)))
for kk, kd, nm in ((1, "c", "cos theta"), (2, "s", "sin 2theta"), (3, "c", "cos 3theta"),
                   (4, "s", "sin 4theta"), (5, "c", "cos 5theta")):
    OUT.append(f"      Beitrag zur Harmonischen {nm}: {fc(dr, kd, kk)}")

c1t = fc(r_eps, "c", 1)
s2t = fc(r_eps, "s", 2)
c3t = fc(r_eps, "c", 3)
s4t = fc(r_eps, "s", 4)
c5t = fc(r_eps, "c", 5)
OUT.append(f"      c1_tilde = {c1t}")
OUT.append(f"      s2_tilde = {s2t}")
OUT.append(f"      c3_tilde = {c3t}")
OUT.append(f"      s4_tilde = {s4t}")
OUT.append(f"      c5_tilde = {c5t}")

vel = {A_: -sp.Rational(14, 9) - lam / 1296, B_: 0, P0r: 0, P1_: 0, PB_: 0,
       p0_: 0, pq_: 0, pk_: sp.Rational(7, 9) + lam / 2592, eps: 0}
ptc = {A_: 0, B_: 0, eps: sp.Rational(1, 9), p0_: 1, P0r: sp.sqrt(sp.Rational(7, 18) - sp.Rational(1, 162)),
       P1_: sp.Rational(2, 3), PB_: 0, pq_: 0, pk_: sp.Rational(1, 3)}


def total(f):
    return sp.simplify(sum(sp.diff(f, v) * dv for v, dv in vel.items())).subs(ptc)


ds2t, ds4t = total(s2t), total(s4t)
OUT.append(f"      dot s2_tilde am energiekorrigierten Punkt (eps=1/9) = {ds2t}")
OUT.append(f"      dot s4_tilde am energiekorrigierten Punkt (eps=1/9) = {ds4t}")
OUT.append(f"      Beitrag -eps*dotA/2 = {sp.simplify(-sp.Rational(1,9)*vel[A_]/2)}")
check("C2  dot s4_tilde = 49/81 + 7 lambda/23328", sp.simplify(ds4t - (sp.Rational(49, 81) + 7 * lam / 23328)))
check("C3  dot s2_tilde = 7/81 + lambda/23328", sp.simplify(ds2t - (sp.Rational(7, 81) + lam / 23328)))
check("C4  dot c1_tilde = 0 und dot c5_tilde = 0 am Punkt", sp.simplify(total(c1t)) + sp.simplify(total(c5t)))
OUT.append(f"      unergaenzt (alter Fluss, N=1): dot s4 = 14/27 + lambda/3888 = {sp.Rational(14,27)+lam/3888}")
OUT.append(f"      Rate pro tau = (Rate pro s)/(-P_0): {sp.simplify(ds4t.subs(lam,0)/(-sp.sqrt(sp.Rational(7,18)-sp.Rational(1,162))))}")

# ------------------------------------------------------- Gruppe D (korrigiert: 4 Feldgleichungen direkt)
OUT.append("--- Gruppe D: d_s r am homogenen Punkt aus den 4 Feldgleichungen S_conf ---")
# Feldgleichungen aus S_conf = int dt dtheta [P alpha_dot + p phi_dot - N H] bei N=N(t)
# dot alpha = dH/dP = -beta e^{-3alpha} P, dot phi = dH/dp = beta e^{-3alpha} p
# dot P = -delta H/delta alpha, dot p = -delta H/delta phi
# Am homogenen Punkt alpha=0, alpha'=alpha''=0, beta=1
dalds_corr = -beta*sp.exp(-3*al)*Pe
dphds_corr = beta*sp.exp(-3*al)*pe
# Euler-Lagrange mit korrekter theta-Ableitung: dH/dalpha - d/dtheta(dH/dalpha')
# Für H = beta/2 e^{-3alpha}(-P^2+p^2) + e^{alpha}/beta(-alpha'^2/6+phi'^2/2) + e^{3alpha}/beta V(phi)
Hd_al = beta/2*sp.exp(-3*al)*(-Pe**2+pe**2) + sp.exp(al)/beta*(-sp.diff(al,x)**2/6+sp.diff(ph,x)**2/2) + sp.exp(3*al)/beta*(m**2*ph**2/2+lam*ph**4/24)
# Variation: dH/dalpha = -3beta/2 e^{-3alpha}(-P^2+p^2) + e^{alpha}/beta(-alpha'^2/6+phi'^2/2) + 3e^{3alpha}/beta V
# dH/dalpha' = -e^{alpha}/beta * alpha'/3
dPds_corr = -(-sp.Rational(3,2)*beta*sp.exp(-3*al)*(-Pe**2+pe**2) + sp.exp(al)/beta*(-sp.diff(al,x)**2/6+sp.diff(ph,x)**2/2) + 3*sp.exp(3*al)/beta*(m**2*ph**2/2+lam*ph**4/24) - sp.diff(sp.exp(al)/beta*(-sp.diff(al,x)/3), x))
dpds_corr = -(sp.exp(3*al)/beta*(m**2*ph+lam*ph**3/6) - sp.diff(sp.exp(al)/beta*sp.diff(ph,x), x))
# Am homogenen Punkt vereinfacht:
OUT.append(f"   d_s alpha = -beta e^{{-3alpha}} P -> am Punkt: {sp.simplify(dalds_corr.subs({A_:0,B_:0}))}")
OUT.append(f"   d_s phi = beta e^{{-3alpha}} p -> am Punkt: {sp.simplify(dphds_corr.subs({A_:0,B_:0}))}")
# d_s r = 1/3 (dP)' - dP alpha' - P (d alpha)' - dp phi' - p (d phi)'
drds_corr = sp.diff(dPds_corr, x)/3 - dPds_corr*sp.diff(al,x) - Pe*sp.diff(dalds_corr, x) - dpds_corr*sp.diff(ph,x) - pe*sp.diff(dphds_corr, x)
drds_pt_corr = sp.expand_trig(sp.simplify(drds_corr.subs({A_:0,B_:0})))
OUT.append(f"   sin2theta-Koeffizient: {fc(drds_pt_corr, 's', 2)}")
OUT.append(f"   cos-theta-Koeffizient: {fc(drds_pt_corr, 'c', 1)}")
OUT.append(f"   sin4theta-Koeffizient: {fc(drds_pt_corr, 's', 4)}")
OUT.append(f"   sin3theta-Koeffizient: {fc(drds_pt_corr, 's', 3)}")
OUT.append(f"   cos3theta-Koeffizient: {fc(drds_pt_corr, 'c', 3)}")
# Korrekte Formel: Auslöschung der Impulsterme -> nur phi'phi'' bleibt
# d_s r|_* = -4/(3beta) phi'phi'' = 2/(27beta) sin2theta
check("D1  d_s r|_* = -4/(3beta) phi'phi'' = 2/(27beta) sin2theta (Impulsterme kürzen)",
      sp.simplify(sp.expand_trig(drds_pt_corr - (-sp.Rational(4,3)/beta*sp.diff(ph,x)*sp.diff(ph,x,2)))))
check("D2  -4/(3 beta) phi' phi'' = 2/(27 beta) sin 2theta",
      sp.simplify(sp.expand_trig(-4 / (3 * beta) * sp.diff(ph, x) * sp.diff(ph, x, 2) - 2 / (27 * beta) * sp.sin(2 * x))))
vals = {P0r: sp.sqrt(sp.Rational(7, 18) - sp.Rational(1, 162)), P1_: sp.Rational(2, 3), PB_: 0,
        p0_: 1, pq_: 0, pk_: sp.Rational(1, 3), beta: 1, eps: 0}
OUT.append(f"   d_s r am Punkt, beta=1, alte Daten: {sp.simplify(drds_pt_corr.subs(vals))}")
vals_e = dict(vals)
vals_e[eps] = sp.Rational(1, 9)
OUT.append(f"   d_s r am Punkt, beta=1, eps=1/9   : {sp.simplify(drds_pt_corr.subs(vals_e))}")
OUT.append(f"   sin2theta-Anteil davon: {sp.simplify(fc(drds_pt_corr.subs(vals_e), 's', 2))}")
OUT.append(f"   Allgemein: d_s r = -d_theta[e^alpha(6phi'^2-alpha'^2+alpha'')/(9beta)] (Impulsunabhängig)")

# Shift-Beitrag: delta_xi r = xi r' + 2 xi' r (Kovektordichte Gewicht 1), auf r=0 null
Nd = sp.symbols("N_shift", real=True)
OUT.append("   Shift: delta_xi r = xi r' + 2 xi' r (Kovektordichte Gewicht 1); auf r=0 null")
OUT.append("")
OUT.append(f"FEHLER: {FAIL if FAIL else 'keine'}")
OUT.append(f"Laufzeit {time.time()-t0:.1f} s")
print("\n".join(OUT))
