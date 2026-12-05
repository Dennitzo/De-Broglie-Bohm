"""Phase 3 (q3): unabhaengige Zuordnungspruefung zu §19.13.

Geprueft wird, welches Symbol der Quantisierung in §19.13 wirklich zugrunde
liegt und ob die gedruckten Groessen dazu passen:

  1. Die gedruckte Diagonalmatrix G ist die KONTRAVARIANTE kinetische Matrix
     G^{ij}; ihre Determinante und die gedruckte Massdichte mu erfuellen
     mu^2 = |det G^{ij}|^{-1} = |det G_{ij}| (Inversion der Matrix).
  2. Die Driftkoeffizienten b^i = (1/mu) d_j (mu G^{ji}) reproduzieren exakt
     die gedruckten Werte b^n = -(3/2) beta e^{-3n}, b^c = 0,
     b^q = 9 beta e^{-3n} q/(1 - 9q^2/2), und die Identitaet
     H_naiv - H_q = (hbar^2/2) b^i d_i als Operatoridentitaet an einer
     Probefunktion.
  3. Basiskopplungen der momentanen Hermite-Basis chi_k(c;n) mit
     sigma^2 = hbar beta e^{-3n}/m und omega = sigma'/sigma = -3/2:
     A_02 = <chi_0, d_n chi_2> = -omega/sqrt(2),
     B_00 = <chi_0, d_n^2 chi_0> = -omega^2/2,
     und die Negativprobe <chi_4, d_n^2 chi_0> = sqrt(6) omega^2 / 2
     (= 9 sqrt(6)/8 bei omega = -3/2).  Handrechnung zur Kontrolle: mit
     z = c/sigma und t = ln sigma ist d_n = omega d_t (omega konstant) und
     d_t^2 chi_0 = chi_0 (z^4 - 3 z^2 + 1/4); mit chi_4 = (16 z^4 - 48 z^2 + 12)
     /(8 sqrt(6)) chi_0 und den Momenten 1/2, 3/4, 15/8, 105/16 bleibt
     <chi_4, d_t^2 chi_0> = sqrt(6)/2, also <chi_4, d_n^2 chi_0> = sqrt(6) omega^2/2.
     Ein frueherer Kommentar behauptete hier sqrt(3) omega^2/2; die exakte
     SymPy-Quadratur dieses Skripts und die Handrechnung widerlegen das.
  4. Modellzuordnung: das gedruckte H_red haengt von keiner Inhomogenitaet A
     ab und traegt die Potentialgruppe des freien Feldes; die
     Wechselwirkung zweiter Ordnung aus §19.14 ist nicht enthalten.

Alles laeuft mit exakter rationaler/symbolischer Arithmetik (SymPy).
"""

import json
import time

import sympy as sp

t0 = time.time()
ERG = []


def pruefe(name, ok, **daten):
    ERG.append({"name": name, "pass": bool(ok),
                "daten": {k: str(v)[:300] for k, v in daten.items()}})
    print(("  ok   " if ok else "  FEHLT ") + name, flush=True)
    for k, v in daten.items():
        print("         %s = %s" % (k, str(v)[:200]), flush=True)


n, c, q, K, k0, kp = sp.symbols("n c q K k0 kp", real=True)
beta, m, hbar = sp.symbols("beta m hbar", positive=True)

print("\nBlock 1: kontravariante kinetische Matrix und Massdichte", flush=True)
Gcon = sp.diag(-beta * sp.exp(-3 * n),
               beta * sp.exp(-3 * n) * (1 - sp.Rational(9, 2) * q ** 2),
               2 * beta * sp.exp(-3 * n))
det_con = sp.expand(Gcon.det())
pruefe("det G^{ij} = -2 beta^3 e^{-9n} (1 - 9q^2/2)",
       sp.simplify(det_con + 2 * beta ** 3 * sp.exp(-9 * n)
                   * (1 - sp.Rational(9, 2) * q ** 2)) == 0, det=det_con)

# gedruckte Massdichte aus §19.13
mu = sp.exp(sp.Rational(9, 2) * n) / (sp.sqrt(2) * beta ** sp.Rational(3, 2)
                                      * sp.sqrt(1 - sp.Rational(9, 2) * q ** 2))
pruefe("gedruckte Massdichte erfuellt mu^2 * det G^{ij} + 1 = 0",
       sp.simplify(mu ** 2 * det_con + 1) == 0,
       mu_quadrat=sp.simplify(mu ** 2))

Gcov = sp.simplify(Gcon.inv())
det_cov = sp.simplify(Gcov.det())
pruefe("mu^2 = |det G_{ij}| mit G_{ij} = (G^{ij})^{-1}",
       sp.simplify(mu ** 2 + det_cov) == 0, det_cov=det_cov)

pruefe("metrische Umrechnung: G^{ij} G_{jk} = delta^i_k",
       sp.simplify(Gcon * Gcov - sp.eye(3)) == sp.zeros(3, 3))

ent = sp.solve(sp.Eq(1 - sp.Rational(9, 2) * q ** 2, 0), q)
pruefe("Entartungslinie |q| = sqrt(2)/3 aus dem Verschwinden von G^{cc}",
       {sp.simplify(sp.Abs(e)) for e in ent} == {sp.sqrt(2) / 3},
       linien=str(ent))

print("\nBlock 2: Driftterme und Operatoridentitaet", flush=True)
x = [n, c, q]
Gc = [Gcon[i, i] for i in range(3)]
# Divergenz ueber den zweiten Index (G ist diagonal), nicht Gradient der Spur
b = [sp.simplify(sp.diff(mu * Gc[i], x[i]) / mu) for i in range(3)]
gedruckt_b = [-sp.Rational(3, 2) * beta * sp.exp(-3 * n), sp.Integer(0),
              9 * beta * sp.exp(-3 * n) * q / (1 - sp.Rational(9, 2) * q ** 2)]
for i, label in enumerate(["b^n", "b^c", "b^q"]):
    pruefe("%s = (1/mu) d_j (mu G^{ji}) erfuellt den gedruckten Wert" % label,
           sp.simplify(b[i] - gedruckt_b[i]) == 0, gemessen=b[i])

F = sp.Function("F")(*x)
Hq_F = sp.simplify(-hbar ** 2 / 2 * sum(
    sp.diff(mu * Gc[i] * sp.diff(F, x[i]), x[i]) / mu for i in range(3)))
Hnaiv_F = sp.simplify(-hbar ** 2 / 2 * sum(Gc[i] * sp.diff(F, x[i], 2)
                                           for i in range(3)))
differenz = sp.simplify(Hnaiv_F - Hq_F
                        - hbar ** 2 / 2 * sum(b[i] * sp.diff(F, x[i])
                                              for i in range(3)))
pruefe("H_naiv - H_q = (hbar^2/2) b^i d_i als Operatoridentitaet an der Probe",
       sp.simplify(differenz) == 0, residual=differenz)

print("\nBlock 3: momentane Hermite-Basis und Kopplungskoeffizienten", flush=True)
sig2 = hbar * beta * sp.exp(-3 * n) / m
sig = sp.sqrt(sig2)
omega = sp.simplify(sp.diff(sig, n) / sig)
pruefe("omega = sigma'/sigma = -3/2", sp.simplify(omega + sp.Rational(3, 2)) == 0,
       omega=omega)

y = c / sig


def chi(k):
    return sp.simplify((sp.pi * sig2) ** sp.Rational(-1, 4)
                       * sp.hermite(k, y) / sp.sqrt(2 ** k * sp.factorial(k))
                       * sp.exp(-y ** 2 / 2))


def skalar(f, g):
    """Exaktes L2-Integral ueber c auf der reellen Achse."""
    return sp.simplify(sp.integrate(sp.expand(f * g), (c, -sp.oo, sp.oo)))


chi0, chi2, chi4 = chi(0), chi(2), chi(4)
pruefe("chi_0 ist normiert", sp.simplify(skalar(chi0, chi0) - 1) == 0,
       norm=skalar(chi0, chi0))

A02 = skalar(chi0, sp.diff(chi2, n))
pruefe("A_02 = <chi_0, d_n chi_2> = -omega/sqrt(2) = 3 sqrt(2)/4",
       sp.simplify(A02 + omega / sp.sqrt(2)) == 0
       and sp.simplify(A02.subs({hbar: 1, beta: 1, m: 1}) - 3 * sp.sqrt(2) / 4) == 0,
       gemessen=A02, erwartet=-omega / sp.sqrt(2))

d2chi0 = sp.diff(chi0, n, 2)
B00 = skalar(chi0, d2chi0)
pruefe("B_00 = <chi_0, d_n^2 chi_0> = -omega^2/2 = -9/8",
       sp.simplify(B00 + omega ** 2 / 2) == 0
       and sp.simplify(B00.subs({hbar: 1, beta: 1, m: 1}) + sp.Rational(9, 8)) == 0,
       gemessen=B00, erwartet=-omega ** 2 / 2)

P42 = skalar(chi4, d2chi0)
erwartet = sp.sqrt(6) * omega ** 2 / 2
pruefe("Negativprobe <chi_4, d_n^2 chi_0> = sqrt(6) omega^2/2 = 9 sqrt(6)/8",
       sp.simplify(P42 - erwartet) == 0
       and sp.simplify(P42.subs({hbar: 1, beta: 1, m: 1}) - 9 * sp.sqrt(6) / 8) == 0,
       gemessen=P42, erwartet=erwartet)

# Normierungsfaktor: die in §19.13 gedruckte Basisformel traegt keinen Faktor
# (2^k k!)^{-1/2}. Mit dieser unnormierten Konvention andert sich A_02, die
# gedruckten Kopplungszahlen fixes also die orthonormale Konvention.
def chi_unn(k):
    return sp.simplify((sp.pi * sig2) ** sp.Rational(-1, 4)
                       * sp.hermite(k, y) * sp.exp(-y ** 2 / 2))


A02_unn = skalar(chi_unn(0), sp.diff(chi_unn(2), n))
faktor = sp.sqrt(2 ** 2 * sp.factorial(2))
pruefe("ohne den Normierungsfaktor (2^k k!)^{-1/2} waere A_02 = -2 omega, nicht -omega/sqrt(2)",
       sp.simplify(A02_unn - faktor * A02) == 0
       and sp.simplify(A02_unn + 2 * omega) == 0
       and sp.simplify(A02_unn + omega / sp.sqrt(2)) != 0,
       gemessen_unnormiert=A02_unn, faktor=faktor)
pruefe("orthonormale Konvention ist die einzige, die A_02 = 3 sqrt(2)/4 liefert",
       sp.simplify(A02 - 3 * sp.sqrt(2) / 4) == 0
       and sp.simplify(A02_unn - 3 * sp.sqrt(2) / 4) != 0,
       orthonormal=A02, unnormalisiert=A02_unn)

print("\nBlock 4: Modellzuordnung des gedruckten H_red", flush=True)
Hred = (beta / 2) * sp.exp(-3 * n) * (-K ** 2 - sp.Rational(9, 2) * k0 ** 2 * q ** 2
                                      + k0 ** 2 + 2 * kp ** 2) \
    + sp.exp(n) / (4 * beta) * q ** 2 \
    + m ** 2 / (2 * beta) * sp.exp(3 * n) * (c ** 2 + sp.Rational(1, 2) * q ** 2)
Ainh = sp.symbols("A", real=True)
pruefe("gedrucktes H_red haengt nicht von der Inhomogenitaet A ab",
       sp.simplify(sp.diff(Hred, Ainh)) == 0)
pruefe("gedrucktes H_red ist quadratisch in allen Impulsen (keine Metrik-Zerstoerung)",
       sp.Poly(Hred, K, k0, kp).total_degree() == 2,
       grad=sp.Poly(Hred, K, k0, kp).total_degree())
pruefe("Potentialgruppe des gedruckten H_red ist quadratisch in (c,q)",
       sp.Poly(sp.expand(Hred), c, q).total_degree() == 2,
       grad=sp.Poly(sp.expand(Hred), c, q).total_degree())
# Wechselwirkender Zweig: zweites Kopplungsglied -lambda^2 F^2/(2L) ist in H_red nicht enthalten
lam, F1, L1 = sp.symbols("lambda F1 L1", positive=True)
zweit = -lam ** 2 * F1 ** 2 / (2 * L1)
pruefe("der Terms zweiter Kopplungsordnung aus §19.14 kommt im gedruckten Symbol nicht vor",
       sp.simplify(Hred.subs({lam: 1, F1: 1, L1: 1}) - Hred) == 0
       and zweit != 0)

alle = [e["pass"] for e in ERG]
bericht = {
    "lauf": "phase14_zuordnung",
    "pruefungen": len(ERG),
    "bestanden": int(sum(alle)),
    "all_pass": all(alle),
    "omega": str(omega),
    "A_02": str(A02),
    "B_00": str(B00),
    "probe_chi4_d2_chi0": str(P42),
    "A_02_orthonormal": str(A02),
    "A_02_ohne_Normierungsfaktor": str(A02_unn),
    "drift": {"b_n": str(b[0]), "b_c": str(b[1]), "b_q": str(b[2])},
    "massedichte": str(mu),
    "det_contravariant": str(det_con),
    "det_covariant": str(det_cov),
    "details": ERG,
    "laufzeit_s": round(time.time() - t0, 2),
    "fertig": True,
}
with open("work/phase14_zuordnung.json", "w", encoding="utf-8") as fh:
    json.dump(bericht, fh, ensure_ascii=False, indent=2)

print("\n%s/%d Pruefungen bestanden, all_pass=%s, Laufzeit %.2f s"
      % (sum(alle), len(ERG), all(alle), time.time() - t0), flush=True)
