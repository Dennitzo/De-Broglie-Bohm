"""Diagnose: warum liefert Hbar nach Elimination von P1 ueber die Primaerflaeche Cc=0
am Kontrollpunkt den Wert nan? Zwei Ersetzungsreihenfolgen, einmal mit und ohne
sympy.simplify vor dem Einsetzen der Kontrollpunktdaten."""
import sympy as sp

a0, A, B, c, q = sp.symbols("a0 A B c q", real=True)
P0, P1, Pc, p0, pq = sp.symbols("P0 P1 Pc p0 pq", real=True)
beta, m = sp.symbols("beta m", positive=True)


def I(n, z):
    return sp.besseli(n, z)


def Hbar_closed(bnorm=True):
    z = 3 * A
    kin_geo = (P0 ** 2 * I(0, z) - 4 * P0 * P1 * I(1, z) + 4 * P1 ** 2 * (I(0, z) + I(2, z)) / 2
               + 4 * Pc ** 2 * (I(0, z) - I(2, z)) / 2)
    kin_mat = p0 ** 2 * I(0, z) - 4 * p0 * pq * I(1, z) + 4 * pq ** 2 * (I(0, z) + I(2, z)) / 2
    grad = (I(0, A) - I(2, A)) / 2
    pot = c ** 2 * I(0, z) + 2 * c * q * I(1, z) + q ** 2 * (I(0, z) + I(2, z)) / 2
    den = 2 * beta if bnorm else 2
    return (beta / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat)
            - sp.exp(a0) / (6 * beta) * A ** 2 * grad
            + sp.exp(a0) / den * q ** 2 * grad
            + m ** 2 / den * sp.exp(3 * a0) * pot)


cp = {beta: 1, a0: 0, A: 0, B: 0, c: 0, Pc: 0, pq: 0, m: 0,
      p0: 1, q: sp.Rational(1, 3), P1: sp.Rational(1, 2), P0: sp.sqrt(5) / 3}
Hb = Hbar_closed(True)
surf = 3 * (P0 * A + p0 * q) / 2

print("Cc am Kontrollpunkt           :", sp.simplify((P1 / 3 - (P0 * A + p0 * q) / 2).subs(cp)))
print("Hbar am Kontrollpunkt (direkt):", sp.simplify(Hb.subs(cp)))
print("Flaeche->Zahlen->simplify     :", sp.simplify(Hb.subs(P1, surf).subs(cp)))
print("simplify->Zahlen              :", sp.simplify(Hb.subs(P1, surf)).subs(cp))
print("Flaeche->simplify->Zahlen     :", sp.simplify(Hb.subs(P1, surf)).subs(cp)
      if sp.simplify(Hb.subs(P1, surf)).has(sp.nan) else "keine nan")
expr = sp.simplify(Hb.subs(P1, surf))
print("hat simplify nan?", expr.has(sp.nan), "| hat Division durch A?",
      any(sp.fraction(sp.together(t))[1].has(A) for t in sp.Add.make_args(sp.together(expr))))
v = Hb.subs(P1, surf).subs(cp)
print("Flaeche->Zahlen ohne simplify :", v, "=", sp.N(v, 30))
print("beide Pfade numerisch gleich  :", abs(sp.N(v, 40) - sp.N(Hb.subs(cp), 40)) < sp.Integer(10) ** -30)
