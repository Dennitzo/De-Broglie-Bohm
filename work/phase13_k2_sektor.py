#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Phase 13 (q2): erweiterter Modenansatz {1, sin theta, cos 2 theta} mit
dynamischem Geometriemodus unter der korrigierten Impulsconstraint von §19.6.

Anlass.  §19.14 nennt als naechsten Schritt, A als echte Dynamikvariable zu
behandeln und den Modenansatz ueber {1, sin theta} zu erweitern.  Hier wird
beides an einem konkreten Sektor durchgerechnet:

    alpha = a0 + A sin(theta) + B cos(2 theta),      P = P0 + 2 P1 sin(theta) + 2 PB cos(2 theta),
    phi   = c  + q sin(theta) + k cos(2 theta),      p = p0 + 2 pq sin(theta) + 2 pk cos(2 theta),

kanonische Paare (a0,P0), (A,P1), (B,PB), (c,p0), (q,pq), (k,pk).  Residual der
starken Impulsconstraint nach §19.11: r = -H_theta = (1/3)P' - P alpha' - p phi'.

Rechenmethode.  Alle Fourier-Aussagen laufen ueber die exakte Tschebyscheff-
Zerlegung: mit u = sin theta, v = cos theta wird der Ausdruck ein Polynom in
(u, v), die Reduktion u^2 = 1 - v^2 bringt es in die Form A(v) + u B(v), und A
(Tschebyscheff T_n) sowie B (Tschebyscheff zweiter Art U_n) werden eindeutig
nach dem Grad zerlegt.  Damit laeuft alles in rationaler Polynomarithmetik; ein
Weg ueber symbolische Integrale auf dem expandierten Residual fuehrt in die
Explosion und ist verworfen.

Geprueft:
  1  kanonische Struktur (Klammermatrix, Inverse, Jacobi, Paritaet des Sektors)
  2  vollstaendige Laurent-/Fourier-Zerlegung von r: welche Moden auftreten
  3  Projektionen C1 = [cos theta], C2 = [sin 2theta] und der Rest auf C1=C2=0
  4  Klammer {C1,C2}, Determinante, Dirac-Klammmer der Geometriemoden
  5  Aufloesen von C1=C2=0 nach (P0,PB), Jacobi-Probe, Kondition
  6  Rueckzug der kanonischen Zwei-Form auf die Loesungsflaeche: Geschlossenheit,
     Rang, nichtausartender Kern

Ausgabe: work/phase13_k2_sektor.json
Aufruf:  python work/phase13_k2_sektor.py
"""
from __future__ import annotations

import json
import os
import sys
import time

import sympy as sp

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
BERICHT = os.path.join(HERE, "phase13_k2_sektor.json")
CHECKS = []


def check(name, ok, **data):
    ok = bool(ok)
    CHECKS.append({"name": name, "ok": ok, **{k: str(v) for k, v in data.items()}})
    print(("  ok   " if ok else "  FAIL ") + name, flush=True)
    for kk, vv in data.items():
        print(f"         {kk} = {vv}", flush=True)
    return ok


def null(expr):
    for f in (sp.expand, lambda e: sp.cancel(sp.together(sp.expand(e))), sp.simplify):
        try:
            if f(expr) == 0:
                return True
        except Exception:
            continue
    return False


# ---------------------------------------------------------------------------
# Variablen (einmal erzeugt, danach nur diese verwenden)
# ---------------------------------------------------------------------------
a0, A, B, c, q, k = sp.symbols("a0 A B c q k", real=True)
P0, P1, PB, p0, pq, pk = sp.symbols("P0 P1 PB p0 pq pk", real=True)
Qs = [a0, A, B, c, q, k]
Ps = [P0, P1, PB, p0, pq, pk]
th = sp.Symbol("theta", real=True)
z = sp.Symbol("z", complex=True)

alpha = a0 + A * sp.sin(th) + B * sp.cos(2 * th)
Pfun = P0 + 2 * P1 * sp.sin(th) + 2 * PB * sp.cos(2 * th)
phifun = c + q * sp.sin(th) + k * sp.cos(2 * th)
pfun = p0 + 2 * pq * sp.sin(th) + 2 * pk * sp.cos(2 * th)


def poisson(f, g):
    s = 0
    for i in range(6):
        s += sp.diff(f, Qs[i]) * sp.diff(g, Ps[i]) - sp.diff(f, Ps[i]) * sp.diff(g, Qs[i])
    return sp.expand(s)


u, vv = sp.symbols("u v", real=True)      # u = sin theta, v = cos theta


def harmonics(expr, nmax=6):
    """Exakte Fourier-Zerlegung eines trigonometrischen Polynoms in theta.

    Methode.  Mit u = sin theta, v = cos theta wird der Ausdruck ein Polynom in
    (u, v); Reduktion von u^2 auf 1 - v^2 bringt es in die Form A(v) + u B(v).
    A zerlegt man in der Tschebyscheff-Basis T_n(v) (= cos n theta), B in der
    Chebyscheff-Basis zweiter Art u U_{n-1}(v) (= sin n theta).  Beides sind
    Basen des Polynomraums, die Zerlegung ist eindeutig und laeuft vollstaendig
    in rationaler Polynomarithmetik - ohne Integrale, ohne komplexe Zahlen.
    Rueckgabe: dict mit 0 -> Mittelwert, +n -> Koeffizient von cos n theta,
    -n -> Koeffizient von sin n theta.
    """
    # Kein rewrite(sp.sin): das wrade cos(x) nach sin(x+pi/2) und machte die
    # Ersetzung unbrauchbar.  Der Ausdruck enthaellt nur ganze Vielfache von
    # theta in sin und cos, diese werden direkt getroffen.
    e = sp.expand(expr.subs({
        sp.sin(th): u, sp.cos(th): vv,
        sp.sin(2 * th): 2 * u * vv, sp.cos(2 * th): 2 * vv ** 2 - 1,
        sp.sin(3 * th): 3 * u - 4 * u ** 3, sp.cos(3 * th): 4 * vv ** 3 - 3 * vv,
        sp.sin(4 * th): 4 * u * vv * (2 * vv ** 2 - 1),
        sp.cos(4 * th): 8 * vv ** 4 - 8 * vv ** 2 + 1}))
    # Nach der Substitution darf kein u^2 mehr stehen (alle Vielfachen sind
    # ersetzt); zur Sicherheit reduziert:
    e = sp.Poly(sp.expand(e), u, vv)
    redu = sp.Integer(0)
    for mon, cf in zip(e.monoms(), e.coeffs()):
        pu, pv = mon
        if pu == 0:
            redu += cf * vv ** pv
        elif pu == 1:
            redu += cf * u * vv ** pv
        else:                              # u^pu = (1-v^2)^(pu//2) * u^(pu mod 2)
            # Wichtig: pu//2 (nicht (pu-1)//2) und immer der Faktor v^pv.  Ein
            # Term u^2 v steht fuer sin^2 t cos t = (1-v^2) v und tragt damit zu
            # cos t und cos 3t bei; fiel v^pv weg, landete sein Koeffizient
            # falsehlich als Mittelwert (Modus 0) - das war der gemessene
            # Scheinwert 8*B*P1 + 8*k*pq.
            base = (1 - vv ** 2) ** (pu // 2)
            redu += cf * sp.expand(base) * (vv ** pv) * (u if pu % 2 else 1)
    poly = sp.Poly(sp.expand(redu), u, vv)
    Akoeff = {}
    Bkoeff = {}
    for mon, cf in zip(poly.monoms(), poly.coeffs()):
        pu, pv = mon
        if pu == 0:
            Akoeff[pv] = Akoeff.get(pv, 0) + cf
        elif pu == 1:
            Bkoeff[pv] = Bkoeff.get(pv, 0) + cf
        else:
            raise AssertionError("u-Grad nach Reduktion ungleich 0/1")
    # A(v) = sum_{n} c_n T_n(v), B(v) = sum_{n} s_{n+1} U_n(v): beide Basen sind
    # dreieckig nach dem Grad, also von oben nach unten auszuspleissen.
    Ts = [_poly_koeff(sp.chebyshevt(n, vv)) for n in range(nmax + 1)]
    Us = [_poly_koeff(sp.chebyshevu(n, vv)) for n in range(nmax + 1)]
    ckoeff = _dreieck_zerlegen(Akoeff, Ts)
    skoeff = _dreieck_zerlegen(Bkoeff, Us)
    out = {}
    for n, cn in enumerate(ckoeff):
        if cn != 0:
            out[n] = sp.simplify(cn)
    for n, sn in enumerate(skoeff):
        if sn != 0:
            out[-(n + 1)] = sp.simplify(sn)
    return {k: v for k, v in out.items() if v != 0}


def _poly_koeff(p):
    """Polynom -> dict {grad: koeffizient}; Grad als ganze Zahl, nicht als Monom-Tupel."""
    p = sp.Poly(sp.expand(p), vv)
    return {int(m[0]): c for m, c in zip(p.monoms(), p.coeffs())}


def _dreieck_zerlegen(koeff, basis):
    """Zerlege ein Polynom in eine dreieckige Basis (i-tes Element vom Grad i).

    Rueckgabe: Liste der Koeffizienten, aufsteigend nach Grad.  Exakte
    rationale Rechnung; keine numerische Anpassung.
    """
    P = {int(d): sp.sympify(c) for d, c in koeff.items()}
    out = [sp.Integer(0)] * len(basis)
    for i in range(len(basis) - 1, -1, -1):
        fuehrender = basis[i].get(i)
        if fuehrender in (None, 0):
            continue
        ci = sp.simplify(P.get(i, sp.Integer(0)) / fuehrender)
        out[i] = ci
        if ci != 0:
            for d, c in basis[i].items():
                P[d] = sp.simplify(P.get(d, sp.Integer(0)) - ci * c)
    rest = {d: c for d, c in P.items() if sp.simplify(c) != 0}
    if rest:
        raise AssertionError(f"Rest nach Basiszerlegung: {rest}")
    return out


def rekonstruiere(h):
    """Fourier-Koeffizienten (dict) -> trigonometrischer Ausdruck."""
    s = 0
    for n, c in h.items():
        s += c * (sp.cos(n * th) if n > 0 else sp.sin(-n * th))
    return sp.expand(s)


# ---------------------------------------------------------------------------
# Block 1: kanonische Struktur
# ---------------------------------------------------------------------------
print("\nBlock 1: kanonische Struktur des Sektors", flush=True)
Paare12 = [(a0, P0), (A, P1), (B, PB), (c, p0), (q, pq), (k, pk)]
vars12 = [v for pr in Paare12 for v in pr]      # (a0,P0, A,P1, B,PB, c,p0, q,pq, k,pk)
check("Zwoelf verschiedene Variablen", len(set(vars12)) == 12 and all(isinstance(v, sp.Symbol)
                                                     for v in vars12),
      variabeln=", ".join(str(v) for v in vars12))
M = sp.Matrix(12, 12, lambda i, j: poisson(vars12[i], vars12[j]))
sym = sp.Matrix(12, 12, lambda i, j: 1 if j == i + 1 and i % 2 == 0
                else (-1 if i == j + 1 and j % 2 == 0 else 0))
check("Klammermatrix ist die kanonische Normalform", M == sym,
      rang=str(M.rank()), det=str(M.det()), dim="12x12")
check("Inverse ist wieder die Normalform (antisymmetrisch)",
      sp.simplify(M.inv() + M) == sp.zeros(12, 12),
      probe="M^{-1} = -M")
check("Jacobi-Identitaet an drei Tripeln des Sektors",
      all(null(poisson(f, poisson(g, h)) + poisson(g, poisson(h, f))
               + poisson(h, poisson(f, g)))
          for f, g, h in ((A, P1, q), (B, PB, k), (alpha, Pfun, phifun))),
      testen="(A,P1,q), (B,PB,k), (alpha,P,phi)")
check("Sektor ist nicht spiegelungsinvariant: A ungerade, B gerade",
      sp.simplify(alpha.subs(th, -th) - alpha) == -2 * A * sp.sin(th)
      and sp.simplify(B * sp.cos(2 * th) - B * sp.cos(-2 * th)) == 0,
      alpha_theta_minus_alpha=str(sp.simplify(alpha.subs(th, -th) - alpha)))

# ---------------------------------------------------------------------------
# Block 2: Laurent-/Fourier-Zerlegung des Residuals
# ---------------------------------------------------------------------------
print("\nBlock 2: Residual r = (1/3)P' - P alpha' - p phi'", flush=True)
r = sp.expand(sp.Rational(1, 3) * sp.diff(Pfun, th)
              - Pfun * sp.diff(alpha, th) - pfun * sp.diff(phifun, th))
rl = harmonics(r)
moden = sorted(rl)
print("   Moden von r:", moden, flush=True)
check("Residual lebt genau in cos theta, sin 2theta, cos 3theta, sin 4theta",
      moden == [-4, -2, 1, 3],
      moden=str(moden), mittelwert=str(rl.get(0, 0)))
c1 = rl.get(1, 0)          # Koeffizient von cos theta
s2 = rl.get(-2, 0)         # Koeffizient von sin 2theta
c3 = rl.get(3, 0)          # Koeffizient von cos 3theta
s4 = rl.get(-4, 0)         # Koeffizient von sin 4theta
rekon = sp.expand(rekonstruiere(rl))
check("r ist exakt c1 cos t + s2 sin 2t + c3 cos 3t + s4 sin 4t", null(r - rekon),
      koeffizienten="4")
check("Mittelwert und alle uebrigen Moden von r sind exakt null",
      null(rl.get(0, 0)) and null(rl.get(-1, 0)) and null(rl.get(2, 0))
      and null(rl.get(-3, 0)) and null(rl.get(4, 0)),
      mittelwert=str(rl.get(0, 0)), sin_theta=str(rl.get(-1, 0)),
      cos_2theta=str(rl.get(2, 0)), sin_3theta=str(rl.get(-3, 0)),
      cos_4theta=str(rl.get(4, 0)))
print("   c1 (cos theta)  =", sp.expand(c1), flush=True)
print("   s2 (sin 2theta) =", sp.expand(s2), flush=True)
print("   c3 (cos 3theta) =", sp.expand(c3), flush=True)
print("   s4 (sin 4theta) =", sp.expand(s4), flush=True)

# ---------------------------------------------------------------------------
# Block 3: Projektionen und Rest auf ihrer Loesungsflaeche
# ---------------------------------------------------------------------------
print("\nBlock 3: Projektionen C1, C2", flush=True)
C1, C2 = c1, s2
auf_loesung = sp.expand(r - (C1 * sp.cos(th) + C2 * sp.sin(2 * th)))
check("Rest nach Abzug der beiden Projektionen traegt nur die Moden cos 3theta, sin 4theta",
      sorted(harmonics(auf_loesung)) == [-4, 3],
      ruhemoden=str(sorted(harmonics(auf_loesung))))
# Waehlt man (P0,PB) so, dass C1=C2=0, bleibt das Leck c3 cos3t + s4 sin4t.
sol = sp.solve([C1, C2], [P0, PB], dict=True)
check("C1=C2=0 ist nach (P0,PB) aufloesbar", bool(sol),
      anzahl=str(len(sol)))
S = sol[0]
J = sp.Matrix([[sp.diff(f, v) for v in (P0, PB)] for f in (C1, C2)])
Jd = sp.simplify(J.det())
check("Jacobi-Matrix (C1,C2) nach (P0,PB) ist umkehrbar", sp.simplify(Jd) != 0,
      det=str(sp.factor(Jd)),
      bedingung="nicht gleichzeitig A^2+4B^2=0")
probe1 = sp.simplify(C1.subs(S))
probe2 = sp.simplify(C2.subs(S))
check("Losung eingesetzt: beide Projektionen exakt null", null(probe1) and null(probe2),
      C1=str(probe1)[:60], C2=str(probe2)[:60])
leck = harmonics(auf_loesung.subs(S))
c3_s = sp.simplify(sp.factor(leck.get(3, 0)))
s4_s = sp.simplify(sp.factor(leck.get(-4, 0)))
print("   Leck auf der Loesungsflaeche: c3 =", sp.factor(c3_s),
      ", s4 =", sp.factor(s4_s), flush=True)
check("Leck ist auf der Loesungsflaeche nicht generisch null",
      sp.simplify(c3_s) != 0 or sp.simplify(s4_s) != 0,
      c3=str(sp.factor(c3_s))[:120], s4=str(sp.factor(s4_s))[:120])

# ---------------------------------------------------------------------------
# Block 4: Klammermatrix, Determinante, Dirac-Klammer
# ---------------------------------------------------------------------------
print("\nBlock 4: Klammer {C1,C2} und Dirac-Klammer", flush=True)
K12 = sp.simplify(poisson(C1, C2))
print("   {C1,C2} =", sp.expand(K12), flush=True)
KM = sp.Matrix([[0, K12], [-K12, 0]])
check("Determinante der 2x2-Klammermatrix ist K12^2 und nicht null",
      sp.simplify(KM.det() - K12 ** 2) == 0 and sp.simplify(K12) != 0,
      det=str(sp.expand(KM.det()))[:120])


def dirac(f, g):
    """Dirac-Klammer auf dem Paar (C1,C2): {f,g}_D = {f,g} - {f,C_i}(K^{-1})^{ij}{C_j,g}.

    Mit K_{ij} = {C_i,C_j} = [[0,K12],[-K12,0]] ist K^{-1} = [[0,-1/K12],[1/K12,0]],
    also {f,C_i}(K^{-1})^{ij}{C_j,g} = (-{f,C1}{C2,g} + {f,C2}{C1,g})/K12.  Das
    Vorzeichen der Korrektur ist damit fest: sie tritt mit +{f,C1}{C2,g}/K12 und
    -{f,C2}{C1,g}/K12 auf.  Nur dann ist {C_i,g}_D = 0, was unten geprueft wird.
    """
    return sp.simplify(poisson(f, g)
                       + (poisson(f, C1) * (1 / K12) * poisson(C2, g)
                          - poisson(f, C2) * (1 / K12) * poisson(C1, g)))


D_AB = dirac(A, B)
D_AP1 = dirac(A, P1)
D_BPB = dirac(B, PB)
print("   {A,B}_D   =", D_AB, flush=True)
print("   {A,P1}_D  =", sp.simplify(D_AP1), flush=True)
print("   {B,PB}_D  =", sp.simplify(D_BPB), flush=True)
check("Dirac-Klammer mit einer der beiden Projektionen verschwindet",
      null(dirac(A, C1)) and null(dirac(A, C2)) and null(dirac(B, C1)) and null(dirac(B, C2)),
      testen="{A,C_i}_D, {B,C_i}_D")
check("Dirac-Klammer der beiden Geometriemoden ist nicht die kanonische Null",
      sp.simplify(D_AB) != 0,
      wert=str(D_AB)[:160])

# Multiplikatorenvergleich.  Erhaelt man die beiden Projektionen unter einem
# beliebigen Hamiltonian H, so folgen die Multiplikatoren u^j aus
#   0 = {C_i, H} + {C_i, C_j} u^j   =>   u^j = -(K^{-1})^{ji} {C_i, H}.
# Die Bewegung irgendeiner Observablen f ist dann {f,H} + u^j {f,C_j}; diese
# Summe muss exakt die Dirac-Klammer {f,H}_D sein.  Das ist die unabhaengige
# Herleitung der obigen Dirac-Klammer aus der Zeiterhaltung (kein Nachbeten).
H_test = P0 + A * B + p0 * q + A ** 2 * P1 + k * pk
f_test = A * P1 + B * p0 + A ** 3 - q * pq
rhs = sp.Matrix([sp.simplify(poisson(Ci, H_test)) for Ci in (C1, C2)])
# Name uvek (nicht u!): u ist oben das Symbol sin theta der Tschebyscheff-
# Zerlegung und darf hier nicht ueberschrieben werden.
uvek = sp.simplify(-KM.inv() * rhs)
fortp = sp.simplify(poisson(f_test, H_test)
                    + uvek[0] * poisson(f_test, C1) + uvek[1] * poisson(f_test, C2))
check("Multiplikatoren aus der Zeiterhaltung ergeben exakt die Dirac-Klammer",
      null(sp.simplify(fortp - dirac(f_test, H_test))),
      hamiltonian=str(H_test), observable=str(f_test),
      u1=str(sp.simplify(uvek[0]))[:120], u2=str(sp.simplify(uvek[1]))[:120])
check("Zeiterhaltung der Projektionen ist mit diesen Multiplikatoren erfuellt",
      all(null(sp.simplify(poisson(Ci, H_test)
                           + uvek[0] * poisson(Ci, C1) + uvek[1] * poisson(Ci, C2)))
          for Ci in (C1, C2)),
      testen="{C_i,H} + u^j{C_i,C_j} = 0")

# ---------------------------------------------------------------------------
# Block 5: Kontrollpunkt
# ---------------------------------------------------------------------------
print("\nBlock 5: Kontrollpunkt q=k=1/3, p0=1, P1=2/3, pq=pk=0", flush=True)
DATEN = {q: sp.Rational(1, 3), k: sp.Rational(1, 3), p0: sp.Rational(1),
         P1: sp.Rational(2, 3), pq: sp.Rational(0), pk: sp.Rational(0)}
k12_d = sp.simplify(K12.subs(DATEN))
print("   {C1,C2} am Kontrollpunkt =", k12_d, flush=True)
c3_d = sp.simplify(c3_s.subs(DATEN))
s4_d = sp.simplify(s4_s.subs(DATEN))
print("   Leckkoeffizienten am Kontrollpunkt: c3 =", c3_d, ", s4 =", s4_d, flush=True)
# Gesucht sind Punkte der Zwangsflaeche, an denen das verbleibende Leck exakt
# das starke Impulsresiduum r = -cos(3 theta)/9 aus §19.12 ist, also
#   C1 = 0, C2 = 0, c3 = -1/9, s4 = 0
# - vier Gleichungen fuer die vier Unbekannten (P0, PB, A, B).  Die Gleichung
# s4 = 2 B PB + 2 k pk zerfaellt bei pk = 0 in die Aeste B = 0 und PB = 0; beide
# werden zuzulassen und getrennt berichtet (zweimodig heisst B ungleich null).
EQS = [sp.together(C1.subs(DATEN)), sp.together(C2.subs(DATEN)),
       sp.together(c3_s.subs(DATEN) + sp.Rational(1, 9)), sp.together(s4_s.subs(DATEN))]
LOESUNGEN = [L for L in sp.solve(EQS, [P0, PB, A, B], dict=True)
             if all(v in L for v in (P0, PB, A, B))]
if not LOESUNGEN:            # Fallback: die beiden Aeste von s4 = 0 getrennt loesen
    for zweig, freie in (({B: sp.Integer(0)}, [P0, PB, A]),
                         ({PB: sp.Integer(0)}, [P0, A, B])):
        for L2 in sp.solve([g.subs(zweig) for g in EQS], freie, dict=True):
            LL = {**zweig, **L2}
            if all(v in LL for v in (P0, PB, A, B)):
                LOESUNGEN.append(LL)
print("   Loesungen des Systems (C1, C2, c3+1/9, s4) = 0:", len(LOESUNGEN), flush=True)
punkte = []
for L in LOESUNGEN:
    if any((v not in L) or (not sp.simplify(L[v]).is_real) for v in (P0, PB, A, B)):
        continue
    Ld = {**DATEN, **L}
    if not all(sp.simplify(g.subs(Ld)) == 0
               for g in (C1, C2, c3_s + sp.Rational(1, 9), s4_s)):
        continue
    leck_p = harmonics(sp.expand(r.subs(Ld)))
    eintrag = {"A": sp.nsimplify(L[A]), "B": sp.nsimplify(L[B]),
               "P0": sp.nsimplify(L[P0]), "PB": sp.nsimplify(L[PB]),
               "zweimodig": bool(sp.simplify(L[B]) != 0),
               "jacobi_det": sp.simplify(Jd.subs(Ld)),
               "klammer_C1C2": sp.simplify(K12.subs(Ld)),
               "dirac_AB": sp.simplify(dirac(A, B).subs(Ld)),
               "leck_moden": {str(nn): sp.nsimplify(cc)
                              for nn, cc in sorted(leck_p.items())}}
    punkte.append(eintrag)
    print(f"   A={L[A]}, B={L[B]}: P0={L[P0]}, PB={L[PB]}, detJ={eintrag['jacobi_det']}, "
          f"{{C1,C2}}={eintrag['klammer_C1C2']}, {{A,B}}_D={eintrag['dirac_AB']}, "
          f"Leck={eintrag['leck_moden']}", flush=True)

check("es gibt reelle Kontrollpunkte mit exakt dem starken Impulsresiduum -cos(3 theta)/9",
      len(punkte) >= 1, punkte=str(len(punkte)),
      zweimodig=str(any(p["zweimodig"] for p in punkte)))
check("an diesen Punkten traegt das volle Residual exakt die Mode cos 3theta mit -1/9",
      len(punkte) >= 1
      and all(p["leck_moden"] == {"3": sp.Rational(-1, 9)} for p in punkte),
      moder=str([p["leck_moden"] for p in punkte]))
check("an jedem Kontrollpunkt ist das Paar (C1,C2) regulaer zweiten Grades",
      len(punkte) >= 1 and all(sp.simplify(p["jacobi_det"]) != 0
                               and sp.simplify(p["klammer_C1C2"]) != 0 for p in punkte),
      detJ=str([str(p["jacobi_det"]) for p in punkte]),
      klammer=str([str(p["klammer_C1C2"]) for p in punkte]))
check("die Dirac-Klammer {A,B}_D ist an den Kontrollpunkten ein endlicher Wert",
      len(punkte) >= 1 and all(sp.simplify(p["dirac_AB"]).is_finite for p in punkte),
      werte=str([str(p["dirac_AB"]) for p in punkte]))

# ---------------------------------------------------------------------------
# Block 6: Rueckzug der kanonischen Zwei-Form
# ---------------------------------------------------------------------------
print("\nBlock 6: Rueckzug der kanonischen Zwei-Form auf C1=C2=0", flush=True)
# Auf der Loesungsflaeche C1=C2=0 sind P0 und PB Funktionen der uebrigen ZEHN
# Koordinaten (a0, A, B, c, q, k, P1, p0, pq, pk).  Ein Schnitt mit festge-
# haltenem P1 (neun Koordinaten) waere keine zulaessige Reduktion: eine Zwei-
# Form auf ungerader Dimension ist notwendig ausgeartet.
# Konvention: omega = sum dP ^ dQ (dann ist Pi^{QP} = +1, passend zu poisson).
# Mit der Einsform theta = sum P dQ ist omega = d theta, also in Koordinaten
# omega_ij = d theta_j / d z_i - d theta_i / d z_j.
Z = [a0, A, B, c, q, k, P1, p0, pq, pk]
Paare = [(a0, P0), (A, P1), (B, PB), (c, p0), (q, pq), (k, pk)]
Psub = {P0: sp.simplify(S[P0]), PB: sp.simplify(S[PB])}
theta = [sp.cancel(sum(Psub.get(pp, pp) * sp.diff(qq, zi) for qq, pp in Paare))
         for zi in Z]
omega = sp.Matrix(len(Z), len(Z),
                  lambda i, j: sp.cancel(sp.diff(theta[j], Z[i]) - sp.diff(theta[i], Z[j])))
check("Zwei-Form auf der Loesungsflaeche ist schiefsymmetrisch",
      (omega + omega.T).applyfunc(sp.cancel) == sp.zeros(len(Z), len(Z)),
      groesse=f"{len(Z)}x{len(Z)}", einsform=str([str(t) for t in theta])[:200])
# Geschlossenheit: Koeffizienten sind Funktionen von (A,B,P...); d omega = 0 ist
# hier die Bedingung d_{[i} omega_{jk]} = 0.  Da omega ein Pullback der konstanten
# kanonischen Form ist, muss sie exakt geschlossen sein.
domega_ok = True
for i in range(len(Z)):
    for j in range(i + 1, len(Z)):
        for m in range(j + 1, len(Z)):
            e = (sp.diff(omega[j, m], Z[i]) - sp.diff(omega[i, m], Z[j])
                 + sp.diff(omega[i, j], Z[m]))
            if not null(e):
                domega_ok = False
check("Zwei-Form ist geschlossen (d omega = 0)", domega_ok,
      testen="alle 3-Indizes-Kombinationen")
# Rang und Nichtausartung werden NICHT ueber det/inv der 10x10-Matrix mit
# Funktionskoeffizienten bestimmt (das brauchte in Vorversuchen ueber 200 s ohne
# Abschluss).  Stattdessen wird die Inverse direkt als Dirac-Matrix hingestellt
# und ihre Eigenschaft als Rechtsinverse exakt nachgerechnet.  Existiert eine
# Matrix Pi_D mit omega * Pi_D = E, so ist omega invertierbar (Rang 10) und
# Pi_D ist ihre Inverse - genau die Aussage, dass der Rueckzug der kanonischen
# Zwei-Form die Dirac-Klammer als Poisson-Struktur traegt.
# Die Dirac-Matrix steht in Vektorform: mit V1[f] = {f,C1}, V2[f] = {f,C2} und
# K12 = {C1,C2} auf der Loesungsflaeche ist
#   {f,g}_D = {f,g} + (V2[f] V1[g] - V1[f] V2[g]) / K12.
K12s = sp.cancel(K12.subs(S))
V1 = [sp.cancel(poisson(zi, C1).subs(S)) for zi in Z]
V2 = [sp.cancel(poisson(zi, C2).subs(S)) for zi in Z]
canon = sp.Matrix(len(Z), len(Z), lambda i, j: poisson(Z[i], Z[j]))
PiD = sp.Matrix(len(Z), len(Z),
                lambda i, j: sp.cancel(canon[i, j] + (V2[i] * V1[j] - V1[i] * V2[j]) / K12s))
# Vergleichspaare sind Koordinaten der Loesungsflaeche (P0 und PB gehoeren per
# Konstruktion nicht dazu, sie sind abhaengig).
PAARE_Z = ((Z.index(A), Z.index(B)), (Z.index(A), Z.index(P1)),
           (Z.index(a0), Z.index(B)), (Z.index(c), Z.index(p0)),
           (Z.index(q), Z.index(pq)), (Z.index(k), Z.index(pk)))
# Die einzeln berechnete Dirac-Klammer steht noch in den Umgebungsvariablen;
# PiD ist auf die Loesungsflaeche beschraenkt.  Der Vergleich verlangt daher
# dieselbe Elimination von (P0, PB) auf beiden Seiten.
vergleich = [sp.simplify(PiD[i, j] - sp.cancel(dirac(Z[i], Z[j]).subs(S)))
             for i, j in PAARE_Z]
check("Vektorform der Dirac-Matrix stimmt mit der einzeln berechneten Dirac-Klammer ueberein",
      all(v == 0 for v in vergleich),
      paare="{A,B}, {A,P1}, {a0,B}, {c,p0}, {q,pq}, {k,pk}",
      abweichungen=str([str(v) for v in vergleich])[:200])
t_inverse = time.time()
prod_diff = sp.Matrix(len(Z), len(Z),
                      lambda i, j: sp.cancel(sp.together((omega * PiD)[i, j]))
                      - (sp.Integer(1) if i == j else sp.Integer(0)))
invers_ist_dirac = all(prod_diff[i, j] == 0
                       for i in range(len(Z)) for j in range(len(Z)))
print(f"   omega * Pi_D - E in {time.time() - t_inverse:.2f} s geprueft,"
      f" verschwindend: {invers_ist_dirac}", flush=True)
check("Inverse der rueckgezogenen Zwei-Form ist exakt die Dirac-Klammer der Koordinaten",
      invers_ist_dirac,
      testen="omega_ij * {z_j,z_k}_D = delta_ik (exakte rationale Identitaet)",
      probe_AB=f"{{A,B}}_D = {sp.simplify(dirac(A, B))}",
      laufzeit_s=round(time.time() - t_inverse, 2))
check("die rueckgezogene Zwei-Form ist nicht ausgeartet (existierende Rechtsinverse)",
      invers_ist_dirac,
      begruendung="omega * Pi_D = E fuer eine quadratische Matrix Pi_D zieht"
                  " Rang(omega) = 10 nach sich",
      definitionsmenge="A ungleich 0, 3B + 2 ungleich 0, {C1,C2} ungleich 0")
# Zusaetzlich numerisch-exakte Kontrolle an festen rationalen Punkten (rationale
# Arithmetik, keine Rundung): Rang und Determinante der eingesetzten Zwei-Form.
PROBEN = [
    {A: sp.Rational(1, 3), B: sp.Integer(0), q: sp.Rational(1, 3), k: sp.Rational(1, 3),
     P1: sp.Rational(2, 3), p0: sp.Integer(1), pq: sp.Integer(0), pk: sp.Integer(0)},
    {A: sp.Rational(2, 3), B: sp.Integer(0), q: sp.Rational(1, 5), k: sp.Rational(2, 7),
     P1: sp.Rational(3, 4), p0: sp.Rational(5, 6), pq: sp.Rational(-1, 3), pk: sp.Integer(2)},
    {A: sp.Rational(3, 4), B: sp.Rational(1, 12), q: sp.Rational(1, 3), k: sp.Rational(1, 3),
     P1: sp.Rational(1, 2), p0: sp.Integer(3), pq: sp.Integer(1), pk: sp.Rational(-2, 5)},
    {A: sp.Rational(-2, 5), B: sp.Rational(3, 8), q: sp.Rational(1, 2), k: sp.Rational(-1, 4),
     P1: sp.Integer(4), p0: sp.Rational(-3, 7), pq: sp.Integer(2), pk: sp.Integer(1)},
]
probe_zeilen = []
probe_ok = True
for nr, punkt in enumerate(PROBEN, start=1):
    oz = omega.subs(punkt)
    rang_p = oz.rank()
    det_p = sp.cancel(oz.det())
    ident_p = all(x == 0 for x in
                  (oz * PiD.subs(punkt) - sp.eye(len(Z))).applyfunc(sp.cancel))
    probe_ok = probe_ok and rang_p == len(Z) and det_p != 0 and ident_p
    probe_zeilen.append(f"Punkt {nr}: rang={rang_p}, det={det_p}, omega*Pi_D=E {ident_p}")
    print("   " + probe_zeilen[-1], flush=True)
check("numerisch-exakte Proben: Rang 10, det ungleich null und omega*Pi_D = E",
      probe_ok, proben=" | ".join(probe_zeilen)[:400])

REPORT = {
    "lauf": "phase13_k2_sektor",
    "sektor": {"alpha": str(alpha), "P": str(Pfun), "phi": str(phifun), "p": str(pfun)},
    "kanonische_paare": [[str(x), str(y)] for x, y in Paare],
    "residual_moden": [str(n) for n in moden],
    "residual_mittelwert": str(rl.get(0, 0)),
    "residual_koeffizienten": {"c1_cos_theta": str(sp.expand(c1)),
                               "s2_sin_2theta": str(sp.expand(s2)),
                               "c3_cos_3theta": str(sp.expand(c3)),
                               "s4_sin_4theta": str(sp.expand(s4))},
    "projektionen": {"C1": str(sp.expand(C1)), "C2": str(sp.expand(C2))},
    "aufloesung_P0": str(Psub[P0]), "aufloesung_PB": str(Psub[PB]),
    "jacobi_det": str(sp.factor(Jd)),
    "leck_auf_loesungsflaeche": {"c3": str(sp.factor(c3_s)), "s4": str(sp.factor(s4_s))},
    "klammer_C1C2": str(sp.expand(K12)),
    "dirac_AB": str(sp.simplify(D_AB)), "dirac_A_P1": str(sp.simplify(D_AP1)),
    "dirac_B_PB": str(sp.simplify(D_BPB)),
    "multiplikatoren": {"hamiltonian": str(H_test), "observable": str(f_test),
                        "u1": str(sp.simplify(uvek[0])),
                        "u2": str(sp.simplify(uvek[1])),
                        "fortpflanzung_ist_dirac":
                            bool(null(sp.simplify(fortp - dirac(f_test, H_test))))},
    "kontrollpunkt": {"daten": {str(kk): str(vv) for kk, vv in DATEN.items()},
                      "klammer": str(k12_d), "c3": str(c3_d), "s4": str(s4_d),
                      "punkte": [{kk: str(vv) for kk, vv in p.items()} for p in punkte]},
    "reduzierte_zwei_form": {"groesse": f"{len(Z)}x{len(Z)}",
                             "geschloessen": bool(domega_ok),
                             "invers_gleich_dirac": bool(invers_ist_dirac),
                             "rang": "10 (aus der exakten Rechtsinversen omega*Pi_D=E)",
                             "dirac_vektorform": {"K12_auf_Loesung": str(K12s),
                                                  "V1": [str(v) for v in V1],
                                                  "V2": [str(v) for v in V2]},
                             "proben_rational": probe_zeilen},
    "pruefungen": len(CHECKS),
    "bestanden": sum(1 for x in CHECKS if x["ok"]),
    "all_pass": all(x["ok"] for x in CHECKS),
    "laufzeit_s": round(time.time() - T0, 2),
    "fertig": True,
}
with open(BERICHT, "w", encoding="utf-8") as fh:
    json.dump(REPORT, fh, indent=2, ensure_ascii=False)
n_ok = sum(1 for x in CHECKS if x["ok"])
print(f"\n{n_ok}/{len(CHECKS)} Pruefungen bestanden, all_pass={REPORT['all_pass']}, "
      f"Laufzeit {REPORT['laufzeit_s']} s", flush=True)
sys.exit(0 if n_ok == len(CHECKS) else 1)
