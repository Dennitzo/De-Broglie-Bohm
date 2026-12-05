#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Diagnose zu Block 6: welche symbolischen Schritte sind tragbar?

Der Kontrollpunkt-Block des Hauptskripts liefert die Projektionen

    C1 = -A P0 - A PB + 2 B P1 + (2/3) P1 + 2 k pq - p0 q - pk q
    C2 = -A P1 + 2 B P0 - (4/3) PB + 2 k p0 - pq q

und die bestaetigte Klammer {C1,C2} = 3 A P0 + A PB + 2 B P1 - 2 P1 + 2 k pq
+ 3 p0 q + pk q.  Diese Ausdruecke werden hier unabhaengig neu angeschrieben;
die Gegenprobe gegen die Klammer ist zugleich eine Kontrolle, dass die hier
verwendeten Projektionen mit denen des Hauptskripts uebereinstimmen.

Gemessen wird:
  * von welchen Variablen die Koeffizienten der rueckgezogenen Zwei-Form
    abhaengen (bestimmt die Kosten von Rang/Determinante),
  * Determinante und Inverse mit verschiedenen Methoden, je mit Zeitmessung,
  * die Identitaet omega * Pi_D = E mit der Vektorformel der Dirac-Klammer
    (ohne 100 einzelne simplify-Aufrufe) und mit cancel statt simplify.
"""
from __future__ import annotations

import time

import sympy as sp

T0 = time.time()


def zeit(markierung):
    print(f"   [{time.time() - T0:7.2f} s] {markierung}", flush=True)


a0, A, B, c, q, k = sp.symbols("a0 A B c q k", real=True)
P0, P1, PB, p0, pq, pk = sp.symbols("P0 P1 PB p0 pq pk", real=True)
Qs = [a0, A, B, c, q, k]
Ps = [P0, P1, PB, p0, pq, pk]
Paare = [(a0, P0), (A, P1), (B, PB), (c, p0), (q, pq), (k, pk)]


def poisson(f, g):
    s = 0
    for i in range(6):
        s += sp.diff(f, Qs[i]) * sp.diff(g, Ps[i]) - sp.diff(f, Ps[i]) * sp.diff(g, Qs[i])
    return sp.expand(s)


C1 = -A * P0 - A * PB + 2 * B * P1 + sp.Rational(2, 3) * P1 + 2 * k * pq - p0 * q - pk * q
C2 = -A * P1 + 2 * B * P0 - sp.Rational(4, 3) * PB + 2 * k * p0 - pq * q
K12_erwartet = (3 * A * P0 + A * PB + 2 * B * P1 - 2 * P1 + 2 * k * pq + 3 * p0 * q + pk * q)
print("Gegenprobe {C1,C2} gegen den Wert des Hauptskripts:",
      sp.expand(poisson(C1, C2) - K12_erwartet) == 0, flush=True)

S = sp.solve([C1, C2], [P0, PB], dict=True)[0]
f0 = sp.cancel(S[P0])
fB = sp.cancel(S[PB])
zeit("Aufloesung P0, PB fertig")
print("   P0 =", f0, flush=True)
print("   PB =", fB, flush=True)

Z = [a0, A, B, c, q, k, P1, p0, pq, pk]
Psub = {P0: f0, PB: fB}
theta = [sp.cancel(sum(Psub.get(pp, pp) * sp.diff(qq, zi) for qq, pp in Paare)) for zi in Z]
omega = sp.Matrix(len(Z), len(Z),
                  lambda i, j: sp.cancel(sp.diff(theta[j], Z[i]) - sp.diff(theta[i], Z[j])))
zeit("Zwei-Form aufgebaut")
freie = sorted({str(s) for e in omega for s in e.free_symbols})
print("   freie Variablen der Zwei-Form:", freie, flush=True)
print("   schiefsymmetrisch:", sp.simplify(omega + omega.T) == sp.zeros(len(Z), len(Z)), flush=True)

# --- Vektorform der Dirac-Klammer: {f,g}_D = {f,g} + (V2[f] V1[g] - V1[f] V2[g])/K12
# mit V1[f] = {f,C1}, V2[f] = {f,C2} und K12 = {C1,C2} auf der Loesungsflaeche.
K12s = sp.cancel(K12_erwartet.subs(S))
V1 = [sp.cancel(poisson(zi, C1).subs(S)) for zi in Z]
V2 = [sp.cancel(poisson(zi, C2).subs(S)) for zi in Z]
canon = sp.Matrix(len(Z), len(Z), lambda i, j: poisson(Z[i], Z[j]))
PiD = sp.Matrix(len(Z), len(Z),
                lambda i, j: sp.cancel(canon[i, j] + (V2[i] * V1[j] - V1[i] * V2[j]) / K12s))
zeit("PiD (Dirac-Matrix der Koordinaten) fertig")

t = time.time()
prod = sp.Matrix(len(Z), len(Z),
                 lambda i, j: sp.cancel(sp.together((omega * PiD)[i, j]) - (1 if i == j else 0)))
zeit(f"omega*PiD - E mit cancel: {time.time() - t:.2f} s")
print("   Identitaet omega*PiD = E exakt:", all(prod[i, j] == 0 for i in range(len(Z))
                                               for j in range(len(Z))), flush=True)

for methode in ("berkowitz", "bareis", "lu", "gd"):
    t = time.time()
    try:
        d = sp.factor(sp.together(omega.det(method=methode)))
        print(f"   det ({methode:>9}) in {time.time() - t:6.2f} s:", str(d)[:160], flush=True)
    except Exception as exc:                                    # noqa: BLE001
        print(f"   det ({methode:>9}) fehlgeschlagen nach {time.time() - t:6.2f} s: "
              f"{type(exc).__name__}: {exc}", flush=True)

t = time.time()
pi_inv = sp.simplify(omega.inv() - PiD)
print(f"   omega^(-1) - PiD in {time.time() - t:.2f} s, null:",
      all(pi_inv[i, j] == 0 for i in range(len(Z)) for j in range(len(Z))), flush=True)

# --- numerisch-exakte Gegenprobe an festen rationalen Punkten
PUNKTE = [
    {A: sp.Rational(1, 3), B: sp.Integer(0), q: sp.Rational(1, 3), k: sp.Rational(1, 3)},
    {A: sp.Rational(2, 3), B: sp.Integer(0), q: sp.Rational(1, 5), k: sp.Rational(2, 7)},
    {A: sp.Rational(3, 4), B: sp.Rational(1, 12), q: sp.Rational(1, 3), k: sp.Rational(1, 3)},
    {A: sp.Rational(-2, 5), B: sp.Rational(3, 8), q: sp.Rational(1, 2), k: sp.Rational(-1, 4)},
    {A: sp.Rational(5, 7), B: sp.Rational(-1, 6), q: sp.Rational(-2, 3), k: sp.Rational(3, 5)},
]
for nr, punkt in enumerate(PUNKTE, start=1):
    t = time.time()
    oz = omega.subs(punkt)
    pz = PiD.subs(punkt)
    rz = oz.rank()
    dz = sp.cancel(oz.det())
    ident = all(x == 0 for x in (oz * pz - sp.eye(len(Z))).applyfunc(sp.cancel))
    print(f"   Punkt {nr}: rang={rz}, det={str(dz)[:60]}, omega*PiD=E {ident}, "
          f"{time.time() - t:.2f} s", flush=True)

print(f"\nGesamtlaufzeit {time.time() - T0:.2f} s", flush=True)
