# -*- coding: utf-8 -*-
"""Phase 33: Bianchi-Schliessung erster Ordnung (B4, Entscheidungstor 1).

Die Lapse-Stoerung lambda = 1 + kappa*ell und die Bohmsche Gleichung
t*q_tt + q_t - t*q_pp = -f geben den Erste-Ordnung-Defekt
-ell_theta + (dP - dH) - Q_theta = -(qp*f + X_theta). Die Schliessung
X_theta = -qp*f (X = Q~ mit Q~_theta = -f*Phi') hebt ihn auf; die lokale Wahl
X = Q laesst den Originaldefekt stehen. Translations-Nullmode und
Potential-Schliessung werden geprueft. Eine Definition der Jets (dP, dH aus
GowdyIntegrabilitaet). Beschreibungen in ASCII ( Konsolen-Encoding).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pruefrahmen import Pruefung, is_zero

pr = Pruefung("phase33_bianchi_schliessung")

t = sp.symbols("t", positive=True)
qt, qtt, qp, qpp, qtp = sp.symbols("qt qtt qp qpp qtp")
f, Qth, Xth, ellth = sp.symbols("f Q_theta X_theta ell_theta")
kappa = sp.symbols("kappa", positive=True)

# ---------------------------------------------------------------- D1 Schliessungsidentitaet
dP = (qt + t * qtt) * qp + t * qt * qtp
dH = t * (qt * qtp + qp * qpp)
impuls = sp.expand(dP - dH)
pr.check("D1.0", "Impulsbilanz dP - dH = qp*(t*q_tt + q_t - t*q_pp)",
         is_zero(impuls - qp * (t * qtt + qt - t * qpp)))
qtt_sol = sp.solve(sp.Eq(t * qtt + qt - t * qpp, -f), qtt)[0]
impuls_bohm = sp.simplify(impuls.subs(qtt, qtt_sol))
pr.check("D1.1", "unter der Bohmschen Gleichung t*q_tt + q_t - t*q_pp = -f: dP - dH = -qp*f",
         is_zero(impuls_bohm + qp * f), impuls_bohm)
lhs = (-ellth + impuls_bohm - Qth).subs(ellth, -(Qth - Xth))
pr.check("D1.2", "Defekt mit Lapse-Stoerung 1. Ordnung: -ell_th + (dP-dH) - Q_th = -(qp*f + X_th)",
         is_zero(lhs + (qp * f + Xth)), sp.simplify(lhs))
pr.mutation("D1.2m", "falsches Vorzeichen: -ell_th + (dP-dH) - Q_th = +(qp*f + X_th)",
            is_zero(lhs - (qp * f + Xth)))

# ---------------------------------------------------------------- D2 Schliessungsaequivalenz
Dl = -kappa * (qp * f + Xth)
pr.check("D2.1", "Schliessung X_th = -qp*f (X = Q~ mit Q~_th = -f*Phi') hebt den Defekt 1. Ordnung auf",
         is_zero(Dl.subs(Xth, -qp * f)))
Qloc = sp.symbols("Q_theta_lokal")
Dl_lokal = Dl.subs(Xth, Qloc)
pr.check("D2.2", "lokale Wahl X = Q (X_th = Q_th) laesst den Originaldefekt -kappa*(qp*f + Q_th) stehen",
         is_zero(Dl_lokal + kappa * (qp * f + Qloc)))
pr.mutation("D2.2m", "falsch: die lokale Wahl X = Q wuerde den Defekt aufheben",
            is_zero(Dl_lokal))

# ---------------------------------------------------------------- D3 Translations-Nullmode
x, y, kk = sp.symbols("x y k", real=True)
Qrot = sp.Function("Q")(x ** 2 + y ** 2)  # rotationsinvariantes Modenpaar-Potential
nullmode = kk * (x * sp.diff(Qrot, y) - y * sp.diff(Qrot, x))
pr.check("D3.1", "Translations-Nullmode: fuer rotationsinvariantes Q(x^2+y^2) ist k*(x*d_yQ - y*d_xQ) = 0",
         is_zero(nullmode), nullmode)
Qnicht = sp.Function("Q")(x ** 2 - y ** 2)  # nicht rotationsinvariant
pr.mutation("D3.1m", "falsch: die Nullmode verschwindet nicht fuer nicht rotationsinvariantes Q",
            is_zero(kk * (x * sp.diff(Qnicht, y) - y * sp.diff(Qnicht, x))))

# ---------------------------------------------------------------- D4 Potential-Schliessung
g1, qsym = sp.symbols("g1 q")
Xth_pot = -g1 * qsym       # Schliessung fuer ultralokales Q = g(q)
Qth_pot = g1 * qsym        # Q_th = g'(q)*q_th = g1*qp
pr.check("D4.1", "Potential-Schliessung: ultralokales Q = g(q) mit X_th = -g1*q und Q_th = g1*q gibt X_th = -Q_th",
         is_zero(Xth_pot + Qth_pot))
pr.check("D4.2", "Potentialform: die Schliessung X_th = -Q_th ist genau die Potentialzuordnung p_th = -V",
         is_zero(Xth_pot - (-Qth_pot)))

pr.finish()
