# -*- coding: utf-8 -*-
"""
Symbolische Gegenpruefung zu Manuskript 9.10 (Gamma-Koeffizient des
Laplace-Beltrami-Operators im endlichen homogenen Geometrie-Feld-Modell).

Behauptungen des Manuskripts, die hier nachgerechnet werden:
  mu_n = (beta^{-1} e^{3 alpha})^{(n+1)/2},
  M^{AB}_{(n)} = beta e^{-3 alpha} diag(-1, 1, ..., 1)  (n Skalarfelder),
  mu_n M^{aa}_{(n)} = -beta^{-(n-1)/2} e^{3(n-1)alpha/2},
  gamma_n = 3/2 (n-1),  gamma_1 = 0, gamma_2 = 3/2, gamma_3 = 3,
  Negativtest gamma_n = n liefert Restquotient n/2 - 3/2 (bei n = 2: -1/2),
  Operator-Normalform
    Delta_{M^{(n)}} = beta e^{-3 alpha}[-d_alpha^2 - gamma_n d_alpha + sum_I d_phiI^2].

Ausschliesslich exakte symbolische Identitaeten (Rest 0), kein Zahlenfit.
Ergebnispapier: work/gamma_n_check.json
"""
import datetime
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "gamma_n_check.json")
CHECKS = {}


def rec(name, ok, detail=""):
    CHECKS[name] = {"pass": bool(ok), "detail": str(detail)}
    print(("PASS " if ok else "FAIL "), "|", name, "|", detail)


alpha = sp.Symbol("alpha", real=True)
beta = sp.Symbol("beta", positive=True)
n = sp.Symbol("n", positive=True)

mu = (beta ** -1 * sp.exp(3 * alpha)) ** ((n + 1) / sp.Integer(2))
Maa = -beta * sp.exp(-3 * alpha)
muM = sp.powsimp(sp.expand_power_base(mu * Maa, force=True), force=True)
target = -beta ** (-(n - 1) / 2) * sp.exp(3 * (n - 1) * alpha / 2)

rec("geschlossene Form mu_n M^{aa}_{(n)} = -beta^{-(n-1)/2} e^{3(n-1)a/2} (allgemeines n)",
    sp.simplify(sp.log(muM / target).rewrite(sp.exp)) == 0 or sp.simplify(muM - target) == 0,
    "muM = %s ; Ziel = %s ; Differenz = %s" % (muM, target, sp.simplify(muM - target)))

gam = sp.Rational(3, 2) * (n - 1)
d_muM = sp.diff(muM, alpha)
rec("Koeffizientengleichung d_alpha(mu_n M^{aa}) = gamma_n mu_n M^{aa} mit gamma_n = 3(n-1)/2",
    sp.simplify(d_muM - gam * muM) == 0,
    "d_alpha(muM)/muM = %s" % sp.simplify(d_muM / muM))
rec("logarithmische Ableitung = 3n/2 - 3/2", sp.simplify(d_muM / muM - (sp.Rational(3, 2) * n - sp.Rational(3, 2))) == 0,
    "d ln(muM)/d alpha = %s" % sp.simplify(d_muM / muM))

vals = []
for nn in (1, 2, 3):
    mmu = mu.subs(n, nn)
    mval = sp.simplify(mmu * Maa)
    vals.append((nn, mval, sp.simplify(sp.diff(mmu * Maa, alpha) / (mmu * Maa))))
rec("Sonderwerte n = 1, 2, 3: mu M^{aa} = -1, -beta^{-1/2}e^{3a/2}, -beta^{-1}e^{3a}",
    vals[0][1] == -1
    and sp.simplify(vals[1][1] + beta ** sp.Rational(-1, 2) * sp.exp(3 * alpha / 2)) == 0
    and sp.simplify(vals[2][1] + beta ** -1 * sp.exp(3 * alpha)) == 0,
    "; ".join("n=%d: %s" % (k, v) for k, v, _ in vals))
rec("gamma-Werte 0, 3/2, 3 (insbesondere gamma_2 = 3/2, nicht 1)",
    [c for _, _, c in vals] == [0, sp.Rational(3, 2), 3],
    "gamma_1,2,3 = %s" % [c for _, _, c in vals])

rest_n = sp.simplify((d_muM - n * muM) / muM)
rec("Negativtest gamma_n = n: Restquotient = n/2 - 3/2 (nicht identisch null)",
    sp.simplify(rest_n - (n / 2 - sp.Rational(3, 2))) == 0, "Restquotient = %s" % rest_n)
rec("Negativtest bei n = 2: Quotient exakt -1/2; bei n = 3 exakt 0 (n = 3 trennt nicht)",
    sp.simplify(rest_n.subs(n, 2) + sp.Rational(1, 2)) == 0
    and sp.simplify(rest_n.subs(n, 3)) == 0,
    "n=2: %s ; n=3: %s" % (sp.simplify(rest_n.subs(n, 2)), sp.simplify(rest_n.subs(n, 3))))

# Aufspaltung des Exponenten: Beitrage von Massdichte und Metrik getrennt
lg_mu = sp.simplify(sp.diff(sp.log(mu), alpha))
lg_M = sp.simplify(sp.diff(sp.log(-Maa), alpha))
rec("Exponentenbilanz: d ln mu = 3(n+1)/2 und d ln(-M^{aa}) = -3, Differenz 3(n-1)/2",
    sp.simplify(lg_mu - 3 * (n + 1) / 2) == 0 and sp.simplify(lg_M + 3) == 0
    and sp.simplify(lg_mu + lg_M - gam) == 0,
    "d ln mu = %s ; d ln(-M^{aa}) = %s" % (lg_mu, lg_M))

# Operatoridentitaet: alpha-Anteil und voller Laplace-Beltrami-Ausdruck
psi = sp.Function("psi")(alpha) + sp.sin(alpha) * sp.cos(sp.Symbol("phi", real=True))
for nn in (1, 2, 3, 5):
    mmu = (beta ** -1 * sp.exp(3 * alpha)) ** sp.Rational(nn + 1, 2)
    lhs = sp.simplify(sp.diff(mmu * (-beta * sp.exp(-3 * alpha)) * sp.diff(psi, alpha), alpha) / mmu)
    maa = -beta * sp.exp(-3 * alpha)
    drift = sp.simplify(lhs - maa * sp.diff(psi, alpha, 2))
    want = sp.simplify(beta * sp.exp(-3 * alpha) * (-sp.Rational(3, 2) * (nn - 1)) * sp.diff(psi, alpha))
    rec("alpha-Anteil n=%d: (1/mu) d_a(mu M^{aa} d_a psi) - M^{aa} d_a^2 psi = "
        "-beta e^{-3a} gamma_n d_a psi" % nn,
        sp.simplify(drift - want) == 0,
        "gemessener Driftkoeff = %s ; erwartet -gamma_n = %s"
        % (sp.simplify(drift / (beta * sp.exp(-3 * alpha) * sp.diff(psi, alpha))),
           -sp.Rational(3, 2) * (nn - 1)))

for nn in (1, 2, 3):
    coords = [alpha] + [sp.Symbol("phi%d" % i, real=True) for i in range(1, nn + 1)]
    testf = sp.exp(sp.sin(alpha)) * sp.cos(alpha)
    for c in coords[1:]:
        testf = testf * (1 + sp.sin(c) + c ** 2 / 2)
    mmu = (beta ** -1 * sp.exp(3 * alpha)) ** sp.Rational(nn + 1, 2)
    Minv = beta * sp.exp(-3 * alpha)
    tot = sp.Integer(0)
    for idx, c in enumerate(coords):
        Mab = Minv * (-1 if idx == 0 else 1)
        tot += sp.diff(mmu * Mab * sp.diff(testf, c), c) / mmu
    closed_form = Minv * (-sp.diff(testf, alpha, 2) - sp.Rational(3, 2) * (nn - 1) * sp.diff(testf, alpha))
    for idx, c in enumerate(coords[1:], start=1):
        closed_form = closed_form + Minv * sp.diff(testf, c, 2)
    rec("Operatorbox n=%d: Delta_{M^{(n)}} psi = beta e^{-3a}[-d_a^2 - 3(n-1)/2 d_a + sum_I d_I^2] psi "
        "an einer Testfunktion" % nn,
        sp.simplify(sp.expand(tot) - sp.expand(closed_form)) == 0,
        "Rest = %s" % str(sp.simplify(sp.expand(tot - closed_form)))[:180])

out = {"generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
       "sympy_version": sp.__version__,
       "scope": "Manuskript 9.10: Gamma-Koeffizient gamma_n = 3(n-1)/2 und "
                "Laplace-Beltrami-Operator im endlichen Modell",
       "checks": CHECKS,
       "all_pass": all(c["pass"] for c in CHECKS.values()),
       "n_checks": len(CHECKS)}
with open(OUT, "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=2, ensure_ascii=False, sort_keys=True)
print("\nALLE CHECKS BESTANDEN" if out["all_pass"] else "\nFEHLER VORHANDEN")
print("checks:", out["n_checks"], "all_pass:", out["all_pass"])
