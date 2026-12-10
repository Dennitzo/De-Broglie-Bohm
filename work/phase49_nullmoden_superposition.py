# -*- coding: utf-8 -*-
"""Phase 49 (Kapitel 24.3): Superpositionen im Nullmoden-Sektor und Status der Flaechenzeit.

C1  Hamiltonsche Gleichungen des (R,nu)-Sektors aus dem Constraint C.
C2  Vakuum-Teilsektor: u = nu + ln R/4 ist klassisch erhalten.
C3  Eigenzustand epsilon: Phase S = epsilon u, Rdot = -kappa epsilon.
C4  Superposition zweier epsilon: geschlossene Form von d_u S.
C5  u-Erhaltung fuer beliebige Superpositionen im Vakuum-Teilsektor.
C6  Gegenbeispiel: Vorzeichenwechsel von d_u S und damit von Rdot.
C7  Dichte auf R = const: positiv ausser in Knoten.
C8  Hinreichende Bedingung: festes Vorzeichen genau im Eigenzustand.
C9  Numerische Bahnen mit vorwaerts und rueckwaerts laufender Flaechenzeit.
"""
from pathlib import Path
import sys

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pruefrahmen import Pruefung, is_zero  # noqa: E402

pr = Pruefung(Path(__file__).stem)

# ---------------------------------------------------------------- Symbole
R, nu, kappa, hbar, u, pR, pnu = sp.symbols(
    "R nu kappa hbar u pR pnu", positive=True)
eps, eps1, eps2 = sp.symbols("eps eps1 eps2", real=True)
r1, r2 = sp.symbols("r1 r2", positive=True)
d1, d2 = sp.symbols("d1 d2", real=True)

# ------------------------------------------------- C1 Hamiltonsche Gleichungen
Cg = -kappa * pR * pnu + kappa * pnu**2 / (4 * R)
Rdot = sp.diff(Cg, pR)
nudot = sp.diff(Cg, pnu)
pr.check("C1.1", "Rdot = -kappa pnu aus C = -kappa pR pnu + kappa pnu^2/(4R)",
         is_zero(Rdot + kappa * pnu), str(Rdot))
pr.check("C1.2", "nudot = -kappa pR + kappa pnu/(2R)",
         is_zero(nudot - (-kappa * pR + kappa * pnu / (2 * R))), str(nudot))

# ------------------------------------------------------- C2 Vakuum-Teilsektor
# P = Phi = 0, epsilon = -1/kappa: Rdot = 1, nudot = -1/(4R)
udot_vakuum = sp.Rational(-1, 4) / R + 1 / (4 * R)
pr.check("C2.1", "Vakuum: u = nu + ln R/4 ist erhalten (udot = 0)",
         is_zero(udot_vakuum), str(udot_vakuum))

# --------------------------------------------------------- C3 Eigenzustand
S_eps = eps * (nu + sp.log(R) / 4)
dRS = sp.diff(S_eps, R)
dnuS = sp.diff(S_eps, nu)
Rdot_eps = -kappa * dnuS
nudot_eps = -kappa * dRS + kappa * dnuS / (2 * R)
pr.check("C3.1", "Eigenzustand: Rdot = -kappa eps, nudot = kappa eps/(4R)",
         is_zero(Rdot_eps + kappa * eps) and is_zero(nudot_eps - kappa * eps / (4 * R)),
         str(Rdot_eps) + " ; " + str(nudot_eps))
Rdot_konf = Rdot_eps.subs({eps: -1 / kappa})
nudot_konf = nudot_eps.subs({eps: -1 / kappa})
pr.check("C3.2", "Konforme Flaechezeit eps = -1/kappa: Rdot = 1, nudot = -1/(4R)",
         is_zero(Rdot_konf - 1) and is_zero(nudot_konf + 1 / (4 * R)),
         str(Rdot_konf) + " ; " + str(nudot_konf))

# ------------------------------------------------ C4 Phasenformel
phi1 = (eps1 * u + d1) / hbar
phi2 = (eps2 * u + d2) / hbar
A1 = r1 * sp.exp(sp.I * phi1)
A2 = r2 * sp.exp(sp.I * phi2)
Sprime = sp.im((eps1 * A1 + eps2 * A2) / (A1 + A2))
Delta = phi1 - phi2
formel = r1 * r2 * sp.sin(Delta) * (eps1 - eps2) / (
    r1**2 + r2**2 + 2 * r1 * r2 * sp.cos(Delta))
differenz = sp.simplify(sp.expand_complex(Sprime - formel))
pr.check("C4.1", "Phasenformel: d_u S = r1 r2 sin(Delta)(eps1-eps2)/N",
         is_zero(differenz), str(differenz))

# ------------------------------------------- C5 u-Erhaltung der Superposition
Rdot_sup = -kappa * Sprime
nudot_sup = -kappa * (Sprime / (4 * R)) + kappa * Sprime / (2 * R)
udot_sup = sp.simplify(nudot_sup + Rdot_sup / (4 * R))
pr.check("C5.1", "Superposition: udot = nudot + Rdot/(4R) = 0 exakt",
         is_zero(udot_sup), str(udot_sup))

# ------------------------------------------------ C6 Gegenbeispiel
werte = {eps1: -1, eps2: -2, r1: 1, r2: 1, d1: 0, d2: 0, hbar: 1, kappa: 1}
Sprime_num = sp.lambdify(u, Sprime.subs(werte), "mpmath")


def Sprime_mp(uu):
    return mp.mpf(Sprime_num(mp.mpf(uu)))


s_plus = Sprime_mp(mp.pi / 2)
s_minus = Sprime_mp(-mp.pi / 2)
pr.check("C6.1", "Gegenbeispiel: d_u S wechselt das Vorzeichen (S'(pi/2) > 0 > S'(-pi/2))",
         s_plus > 0 > s_minus,
         mp.nstr(s_plus, 15) + " > 0 > " + mp.nstr(s_minus, 15))
Rdot_plus = -1 * s_plus
Rdot_minus = -1 * s_minus
pr.check("C6.2", "Rdot wechselt mit: Rdot(pi/2) < 0 < Rdot(-pi/2)",
         Rdot_plus < 0 < Rdot_minus,
         mp.nstr(Rdot_plus, 15) + " < 0 < " + mp.nstr(Rdot_minus, 15))

# --------------------------------------------------------- C7 Dichte
N_phase = r1**2 + r2**2 + 2 * r1 * r2 * sp.cos(Delta)
dichte = N_phase.subs(werte)
d_plus = dichte.subs(u, sp.pi / 2)
d_knoten = dichte.subs(u, sp.pi)
pr.check("C7.1", "Dichte auf R=const positiv bei u=pi/2: |Psi|^2 = 2",
         is_zero(d_plus - 2), str(d_plus))
pr.check("C7.2", "Dichte verschwindet im Knoten u=pi: |Psi|^2 = 0",
         is_zero(d_knoten), str(d_knoten))
pr.check("C7.3", "Dichte positiv und Rdot wechselnd schliessen sich nicht aus",
         d_plus > 0 and (Rdot_plus < 0 < Rdot_minus),
         "Dichte " + str(d_plus) + ", Rdot " + mp.nstr(Rdot_plus, 8) + " / " + mp.nstr(Rdot_minus, 8))

# ------------------------------------- C8 Hinreichende Bedingung
# Eigenzustand: r2 = 0, dann ist der Quotient (eps1 A1)/A1 = eps1.
# Die Zwei-Term-Formel ist bei r2 = 0 nicht anwendbar, weil die relative Phase
# dann bedeutungslos wird; geprueft wird der direkte Quotient.
Sprime_eigen = sp.simplify((eps1 * A1) / A1)
pr.check("C8.1", "Eigenzustand (r2 = 0): d_u S = eps1 konstant",
         is_zero(sp.simplify(Sprime_eigen - eps1)), str(Sprime_eigen))
# Echte Superposition: ueber eine Periode nimmt sin(Delta) beide Vorzeichen an
T = 2 * sp.pi * hbar / sp.Abs(eps1 - eps2)
# Konkret mit den Werten: Delta(u) = -u, also sin(Delta) bei u=pi/2 gleich -1
# und bei u=-pi/2 gleich +1.
Delta_werte = Delta.subs(werte)
sin_plus = sp.sin(Delta_werte.subs(u, sp.pi / 2))
sin_minus = sp.sin(Delta_werte.subs(u, -sp.pi / 2))
pr.check("C8.2", "Echte Superposition: sin(Delta) nimmt beide Vorzeichen an",
         sp.simplify(sin_plus - 1) == 0 and sp.simplify(sin_minus + 1) == 0,
         str(sp.simplify(sin_plus)) + " ; " + str(sp.simplify(sin_minus)))
# Konkret: u = pi/2 und u = -pi/2 liegen in einer Periode 2*pi
pr.check("C8.3", "Periode 2 pi enthaelt beide Vorzeichenstellen",
         is_zero(T.subs(werte) - 2 * sp.pi), str(T.subs(werte)))

# ------------------------------------------- C9 Numerische Bahnen
def bahn(u0, tau_max, schritte=200, kappa_wert=1):
    """R(tau) = R0 - kappa S'(u0) tau; u bleibt konstant."""
    s0 = Sprime_mp(u0)
    v = -kappa_wert * s0
    rs = [mp.mpf(1) + v * mp.mpf(tau_max) * i / schritte for i in range(schritte + 1)]
    return v, rs


v_plus, rs_plus = bahn(mp.pi / 2, 1)
v_minus, rs_minus = bahn(-mp.pi / 2, 1)
pr.check("C9.1", "Bahn bei u=pi/2 laeuft rueckwaerts (R faellt)",
         v_plus < 0 and rs_plus[-1] < rs_plus[0],
         mp.nstr(v_plus, 12) + " ; " + mp.nstr(rs_plus[-1], 12))
pr.check("C9.2", "Bahn bei u=-pi/2 laeuft vorwaerts (R waechst)",
         v_minus > 0 and rs_minus[-1] > rs_minus[0],
         mp.nstr(v_minus, 12) + " ; " + mp.nstr(rs_minus[-1], 12))
pr.check("C9.3", "Entlang der Bahn gilt dnu/dR = -1/(4R), also u = const",
         is_zero(sp.simplify(nudot_sup / Rdot_sup + 1 / (4 * R))),
         str(sp.simplify(nudot_sup / Rdot_sup)))

# ------------------------------------------- Gegenproben
# Mutation 1: u-Erhaltung mit falschem Faktor 1/2 statt 1/4
udot_falsch = sp.simplify(nudot_sup + Rdot_sup / (2 * R))
pr.mutation("C5m", "Gegenprobe: Faktor 1/2 statt 1/4 in u verletzt die Erhaltung",
            is_zero(udot_falsch))
# Mutation 2: Phasenformel ohne (eps1-eps2)
formel_falsch = r1 * r2 * sp.sin(Delta) / (
    r1**2 + r2**2 + 2 * r1 * r2 * sp.cos(Delta))
pr.mutation("C4m", "Gegenprobe: Phasenformel ohne (eps1-eps2) scheitert",
            is_zero(sp.simplify(sp.expand_complex(Sprime - formel_falsch))))
# Mutation 3: Rdot = +kappa S' statt -kappa S'
Rdot_falsch_plus = 1 * s_plus
Rdot_falsch_minus = 1 * s_minus
pr.mutation("C6m", "Gegenprobe: Rdot = +kappa S' dreht das Vorzeichen",
            not (Rdot_falsch_plus > 0 > Rdot_falsch_minus))
# Mutation 4: Dichte im Knoten positiv behauptet
pr.mutation("C7m", "Gegenprobe: Dichte im Knoten positiv behauptet scheitert",
            is_zero(d_knoten - 1))

pr.finish()
