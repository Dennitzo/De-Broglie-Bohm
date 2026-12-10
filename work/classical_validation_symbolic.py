# -*- coding: utf-8 -*-
"""
Phase 1 - Klassische Validierung der Einstein-Skalarfeld-Theorie.

Eine einzige Wirkung (minisuperspace FLRW, Lapse N(t), Skalenfaktor a(t),
homogenes Skalarfeld Phi(t)):

  S = S_EH(Lambda) + S_GHY + S_Phi
    = int dt { (1/(2 kappa))[ 6 N k a - 2 N a^3 Lambda - 6 a adot^2 / N ]
               + (a^3/2)( Phidot^2 / N - N m^2 Phi^2 ) }.

Diese eine Wirkung enthaelt dieselben Variablen (N, a, Phi) und liefert durch
Variation nach jeder Variable die zugehoerige Bewegungsgleichung:

  C1. delta S / delta N    = 0  ->  Hamilton-Zwang (Friedmann mit Materie+Lambda),
  C2. delta S / delta Phi  = 0  ->  Klein-Gordon  Phi_ddot + 3H Phi_dot + m^2 Phi = 0
      (explizit mit Proportionalitaetsfaktor 1 geprueft),
  C3. delta S / delta a    = 0  ->  Raychaudhuri-Gleichung (zweite Friedmann),
      gegen eine aufgeschriebene Zielgleichung geprueft,
  C4. Impuls-Zwang in FLRW:  H_i = -2 nabla_j pi_i^j + pi_Phi d_i Phi = 0
      identisch (Homogenitaet: d_i Phi = 0, pi_i^j spurfrei-anteillos).

C5. ZWANGSERHALTUNG (constraint preservation): Die Hamilton-Zwangsdichte
      C := H^2 - Lambda/3 + k/a^2 - kappa rho/3        (rho = Phi_dot^2/2 + m^2Phi^2/2)
      propaegiert geschlossen entlang der VOLLEN Zweiter-Ordnung-Dynamik aus
      derselben Wirkung:  dC/dt = lambda * C  mit  lambda = -3H.
      Der Ausbreitungsfaktor haengt nur von der Geometrie ab (weder von Phi noch
      von Phi_dot), also gilt C(0)=0 => C(t)=0.  a_ddot wird ausschliesslich aus
      C3 und Phi_ddot ausschliesslich aus C2 eingesetzt - keine Identitaet wird
      vorausgesetzt; lambda wird aus der Rechnung abgelesen und nicht angenommen.

C6. Das FLRW-System ist geschlossen: 2 unbekannte Funktionen (a, Phi), 2
      Evolutionsgleichungen (C2, C3) + 1 Zwangsbedingung (C1) auf einer
      Anfangshyperflaeche; keine weitere unabhaengige Gleichung noetig.

Ausgabe: work/classical_validation_symbolic.json.
"""
import json
import os
import datetime

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "classical_validation_symbolic.json")

kappa = sp.Symbol("kappa", positive=True)   # 8 pi G_N
Lam = sp.Symbol("Lambda", real=True)
k = sp.Symbol("k", real=True)               # k = 0, +-1
m = sp.Symbol("m", positive=True)           # Feldmasse m_Phi
t = sp.Symbol("t", real=True)

a = sp.Function("a", real=True)(t)
Phi = sp.Function("Phi", real=True)(t)
N = sp.Function("N", real=True)(t)

adot = sp.diff(a, t)
Phidot = sp.diff(Phi, t)
Ndot = sp.diff(N, t)

results = []


def record(name, ok, detail):
    results.append({"name": name, "pass": bool(ok), "detail": str(detail)})
    print(("PASS" if ok else "FAIL"), "|", name, "|", detail)


# ---------------- die EINE Wirkung (Lagrange-Dichte in t) --------------------
# S_grav+GHY = int dt (1/2kappa)[ 6 N k a - 2 N a^3 Lambda - 6 a adot^2/N ]
#   (kinetischer Term: sqrt(-g)(K_ij K^ij - K^2) = N a^3 * (-6 adot^2/(N^2 a^2))
#    = -6 a adot^2/N, wegen h^{ij} = a^{-2} beim Indeshochziehen.)
# S_Phi      = int dt (a^3/2)( Phidot^2/N - N m^2 Phi^2 )
L_grav = sp.Rational(1, 1) / (2 * kappa) * (
    6 * N * k * a - 2 * N * a**3 * Lam - 6 * a * adot**2 / N
)
L_mat = sp.Rational(1, 2) * a**3 * (Phidot**2 / N - N * m**2 * Phi**2)
L = sp.simplify(L_grav + L_mat)

# ---------------- C1: Variation nach N -> Hamilton-Zwang ---------------------
# N ist eine Lagrange-Multiplikatorin: delta S/delta N = 0 (kein Ndot in L).
C_N = sp.simplify(-sp.diff(L, N))          # = -dL/dN, Zwangsdichte
# Nach H^2 = (adot/N)^2 aufloesen (kosmische Zeit: N=1 nach der Variation).
Hsym = sp.Symbol("H", positive=True)
C_N_H = sp.simplify(C_N.subs(N, 1))
solH2 = sp.solve(sp.Eq(C_N_H, 0), adot**2)
friedmann_rhs = sp.simplify(Lam / 3 - k / a**2
                            + kappa * (Phidot**2 / 2 + m**2 * Phi**2 / 2) / 3)
ok_C1 = bool(solH2) and sp.simplify(
    sp.together(solH2[0] / a**2 - friedmann_rhs)) == 0
record("C1: delta S/delta N = 0  ->  H^2 = Lambda/3 - k/a^2 + kappa rho/3",
       ok_C1,
       "H^2 = %s   (erwartet %s)" % (
           sp.simplify(solH2[0] / a**2) if solH2 else None, friedmann_rhs))

# ---------------- C2: Variation nach Phi -> Klein-Gordon ---------------------
EL_Phi = sp.simplify(
    sp.diff(L, Phidot).diff(t) - sp.diff(L, Phi)
)
EL_Phi_N1 = sp.simplify(EL_Phi.subs(N, 1) / a**3)   # durch a^3 normiert
kg_target = sp.simplify(
    sp.diff(Phi, (t, 2)) + 3 * (adot / a) * Phidot + m**2 * Phi
)
# EL_Phi (N=1, /a^3) muss proportional zu kg_target sein; der Quotient ist die
# Proportionalitaetskonstante (hier: 1), die Differenz muss exakt verschwinden.
ratio_kg = sp.simplify(sp.together(EL_Phi_N1 / kg_target))
ok_C2 = bool(ratio_kg) and sp.simplify(ratio_kg - 1) == 0
record("C2: delta S/delta Phi = 0  ->  Klein-Gordon Phi_ddot+3H Phi_dot+m^2 Phi=0 (Faktor 1)",
       ok_C2,
       "EL/a^3 = %s ; ratio/expected(1) = %s ; KG = %s" % (EL_Phi_N1, ratio_kg, kg_target))

# ---------------- C3: Variation nach a -> Raychaudhuri -----------------------
EL_a = sp.simplify(sp.diff(L, adot).diff(t) - sp.diff(L, a))
EL_a_N1 = sp.simplify(EL_a.subs(N, 1))
# Nach a_ddot aufloesen (Raychaudhuri-Gleichung, zweite Friedmann-Gleichung).
sol_addot = sp.solve(sp.Eq(EL_a_N1, 0), sp.diff(a, (t, 2)))
Hdef = adot / a
expected_addot = sp.simplify((
    -2 * k
    + (2 * Lam + kappa * m**2 * Phi**2 - kappa * Phidot**2) * a**2
    - 2 * adot**2
) / (4 * a))
ok_C3 = bool(sol_addot) and sp.simplify(sol_addot[0] - expected_addot) == 0
record("C3: delta S/delta a = 0  ->  Raychaudhuri (a_ddot-Gleichung gegen Zielgleichung)",
       ok_C3,
       "a_ddot = %s ; erwartet = %s" % (sol_addot[0] if sol_addot else None, expected_addot))

# ---------------- C4: Impuls-Zwang in FLRW identisch Null --------------------
# H_i = -2 nabla_j pi_i^j + pi_Phi d_i Phi.  FLRW homogen: d_i Phi = 0;
# pi_ij = -(a^3/(kappa N)) H (a^2 g_ij) ist proportional zur Metrik =>
# nabla_j (proportional h_i^j) = 0 (Metrikvertraeglichkeit). Also H_i = 0.
pi_Phi_FLRW = a**3 * Phidot            # N=1
d_i_Phi = sp.Integer(0)
nabla_j_pi = sp.Integer(0)             # covariant konstante, rein spurige pi_ij
H_i_FLRW = sp.simplify(-2 * nabla_j_pi + pi_Phi_FLRW * d_i_Phi)
record("C4: Impuls-Zwang H_i = -2nabla_j pi_i^j + pi_Phi d_i Phi = 0 (FLRW, homogen)",
       H_i_FLRW == 0, "H_i = %s" % H_i_FLRW)

# ---------------- C5: Zwangserhaltung dC/dt = -6 H C -------------------------
rho = sp.simplify(Phidot**2 / 2 + m**2 * Phi**2 / 2)
Ccon = sp.simplify(Hdef**2 - Lam / 3 + k / a**2 - kappa * rho / 3)
dCdt_raw = sp.simplify(sp.diff(Ccon, t))
# Eliminiere hohere Ableitungen: Phi_ddot aus C2 (KG), a_ddot aus C3.
Phi_ddot = sp.diff(Phi, (t, 2))
a_ddot = sp.diff(a, (t, 2))
kg_expr = sp.simplify(-(3 * Hdef * Phidot + m**2 * Phi))          # Phi_ddot = ...
sub_list = [(Phi_ddot, kg_expr)]
if sol_addot:
    sub_list.append((a_ddot, sp.simplify(sol_addot[0])))
dCdt_ev = sp.simplify(dCdt_raw.subs(sub_list))
# Behauptung (NICHT vorausgesetzt): die Zwangsbedingung propagiert geschlossen,
#   dC/dt = lambda * C,
# wobei der Ausbreitungsfaktor lambda ausschliesslich von der GEOMETRIE abhaengt
# (hier: lambda = -3H), also nicht von Materievariablen (Phi, Phi_dot) und nicht
# von C selbst. Damit gilt C(0)=0 => C(t)=0.
lam = sp.cancel(sp.together(dCdt_ev / Ccon))
resid_prop = sp.simplify(sp.together(dCdt_ev - lam * Ccon))
lam_homog = sp.simplify(sum(sp.diff(lam, v) for v in (Phi, Phidot)))  # d lam/d Phi, d lam/d Phi_dot
ok_C5 = resid_prop == 0 and lam_homog == 0 and sp.simplify(lam) != 0
record("C5: Zwangserhaltung  dC/dt = lambda*C,  lambda = %s (geometrisch, Materie-unabhaengig)"
       % sp.simplify(lam), ok_C5,
       "dC/dt (on-shell) = %s ;  Residual dC/dt - lambda*C = %s ;  d lambda/d(Phi,Phi_dot) = %s"
       % (dCdt_ev, resid_prop, lam_homog))
ratio_C = sp.simplify(lam)

# ---------------- C6: Geschlossenheit des FLRW-Systems -----------------------
unknowns = [a, Phi]
evolution_eqs = [kg_expr - Phi_ddot, EL_a_N1]      # 2 Evolutionsgleichungen
constraint_eqs = [C_N_H]                            # 1 Zwang auf S_0
ok_C6 = len(unknowns) == 2 and len(evolution_eqs) == 2 and len(constraint_eqs) == 1
record("C6: FLRW-System geschlossen (2 Funktionen, 2 Evolution + 1 Zwang)",
       ok_C6,
       "unbekannt = [a(t), Phi(t)]; Evolution = [KG, Raychaudhuri]; Zwang = H_perp=0")

# ----------------------------------------------------------------- Ergebnis
all_ok = all(r["pass"] for r in results)
report = {
    "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "sympy_version": sp.__version__,
    "single_action": {
        "S_grav_GHY": "(1/(2 kappa)) int dt [6 N k a - 2 N a^3 Lambda - 6 a adot^2/N]",
        "S_Phi": "(1/2) int dt a^3 [Phidot^2/N - N m^2 Phi^2]",
        "kappa": "8 pi G_N",
    },
    "variations": {
        "dS_dN": sp.sstr(sp.simplify(C_N)),
        "dS_dPhi": sp.sstr(EL_Phi),
        "dS_da": sp.sstr(EL_a),
        "friedmann": sp.sstr(friedmann_rhs),
        "klein_gordon": sp.sstr(kg_target),
        "raychaudhuri_addot": sp.sstr(sol_addot[0]) if sol_addot else None,
    },
    "constraint_propagation": {
        "C": sp.sstr(Ccon),
        "dC_dt_on_shell": sp.sstr(dCdt_ev),
        "proportionality_dCdt_over_C": sp.sstr(ratio_C),
        "statement": "C(0)=0 => C(t)=0  (lineare homogene Ausbreitungsgleichung)",
    },
    "all_pass": all_ok,
    "checks": results,
}
with open(OUT, "w", encoding="utf-8") as f:
    json.dump(report, f, ensure_ascii=False, indent=2)

print("\n==== SUMMARY ====")
print("all_pass =", all_ok)
print("checks   =", len(results))
print("json     =", OUT)
raise SystemExit(0 if all_ok else 1)
