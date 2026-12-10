"""Phase 5, unabhaengige Gegenpruefung der Kettenstruktur.

Die Stufe F in work/phase5_modfamilie.py misst fuer jede Modalfamilie den Rang der
Ketten-Klammermatrix omega^{AB} = {C_A, C_B} mit C_A = <r w_A> und
r = P'/3 - p phi'. Gemessen wird durchweg Rang 2K bei nW = 1 + 2K Ketten-Elementen
(Rangdefizit 1) und im getrimmten Fall Rang 0. Hier wird diese Struktur erklaert und
unabhaengig nachgerechnet:

Die erste Vermutung ("C_0 = <r> verschwindet fuer jedes K identisch") ist FALSE und wird
hier widerlegt; die korrekte, paritaetsabhaengige Aussage ist:

  (1) <P'> = 0 identisch, weil P' keine Nullmode traegt. Am <p phi'> haengen die
      Paritaeten: phi' kehrt die Paritaet jeder Mode, also mittelt <p phi'> genau dann
      nicht auf 0, wenn im Materieimpuls zu einer Sin-Mode derselben Wellenzahl eine
      Cos-Mode vorhanden ist (matter_cos=1). Geschlossen gilt
          <r> = sum_k k ( p_{k,s} u_{k,c} - p_{k,c} u_{k,s} ),
      fuer matter_cos=0 (nur Sin-Moden in p und phi) ist <r> daher identisch 0.
  (2) Im paritaetssektor des getrimmten Modells (matter_cos=0) ist C_0 damit eine
      identische Nullzeile und Nullspalte von omega^{AB}; zusammen mit der Antisymmetrie
      einer (1+2K)x(1+2K)-Matrix (ungerade Dimension => Rang gerade) folgt Rang <= 2K.
      Das ist das gemessene Rangdefizit 1.
  (3) Im getrimmten Fall (K=1, matter_cos=0) ist omega^{AB} sogar die Nullmatrix.
      Formalisiert in work/phase5_kettenklammer_lean.lean; hier zusaendlich numerisch aus
      den Gradienten der Kette gerechnet.
  (4) Symbolische Kontrolle von (1) mit sympy fuer K=2, generische Koeffizienten, beide
      Paritaetssektoren: exaktes Mittel von r gegen die geschlossene Summenform.

Zusatzbefund: dieselbe Rechnung fuer die volle Constraintmenge (Hbar, C_A) zeigt, dass
deren Klammermatrix durch Hbar gefuellt wird (Rang 2 bzw. 2K+2) - das erklaert, warum
die Rangangabe von 19.8 (Rang 2 der Menge (Hbar, C_s, C_c, D)) und der Rang 0 der Kette
hier kein Widerspruch sind.
"""

from __future__ import annotations

import sys
import time

import numpy as np

sys.path.insert(0, "work")
import phase5_modfamilie as P5  # noqa: E402

T0 = time.time()


def log(msg: str) -> None:
    print(f"[{time.time() - T0:7.2f}s] {msg}", flush=True)


def main() -> None:
    log("Kettengegenpruefung: Modalfamilien der Stufe F")
    rng = np.random.default_rng(4242)
    for K, gcos, mcos in P5.VARIANTS:
        fam = P5.Family(K, geom_cos=gcos, matter_cos=mcos)
        Y = P5.sample(fam, 12, rng)           # beliebige Punkte, keine Flaeche noetig
        gC = [P5.jets(fam, Y, "C", A)[1] for A in range(fam.nW)]
        # C_0 identisch? Wert und Gradient an freien Punkten
        v0, g0, _ = P5.jets(fam, Y, "C", 0)
        # Klammermatrix omega^{AB} = {C_A, C_B} pro Punkt, aus den Kettengradienten
        nW = fam.nW
        npts = Y.shape[0]
        om = np.zeros((npts, nW, nW))
        for A in range(nW):
            for B in range(nW):
                om[:, A, B] = (np.einsum("nu,nu->n", gC[A][..., :fam.nq], gC[B][..., fam.nq:])
                               - np.einsum("nu,nu->n", gC[A][..., fam.nq:],
                                           gC[B][..., :fam.nq]))
        row0 = np.abs(om[:, 0, :]).max()
        col0 = np.abs(om[:, :, 0]).max()
        ranks = []
        for n in range(npts):
            sv = np.linalg.svd(om[n], compute_uv=False)
            keep = sv > 1e-9 * max(1.0, sv[0])
            ranks.append(int(keep.sum()))
        # volle Menge (Hbar, C_A): Rang zur Einordnung der 19.8-Angabe
        chi, Jac = P5.chi_all(fam, Y)
        omf = (np.einsum("nAu,nBu->nAB", Jac[..., :fam.nq], Jac[..., fam.nq:])
               - np.einsum("nAu,nBu->nAB", Jac[..., fam.nq:], Jac[..., :fam.nq]))
        rankf = []
        for n in range(omf.shape[0]):
            sv = np.linalg.svd(omf[n], compute_uv=False)
            rankf.append(int((sv > 1e-9 * max(1.0, sv[0])).sum()))
        log(f"   {fam.label}: max|C_0| = {np.abs(v0).max():.3e}, "
            f"max|dC_0| = {np.abs(g0).max():.3e}, "
            f"max|omega^(0B)| = {row0:.3e}, max|omega^(A0)| = {col0:.3e}, "
            f"Rang Kette {sorted(set(ranks))} (nW={nW}, 2K={2 * K}), "
            f"max|omega| = {np.abs(om).max():.3e}, Rang (Hbar,C_A) {sorted(set(rankf))}")

    # (4) symbolisch: exaktes Mittel von r fuer K=2 mit beiden Sektoren
    import sympy as sp

    th = sp.symbols("theta", real=True)
    a0 = sp.symbols("a0", real=True)
    zc = sp.symbols("c", real=True)
    Pa0, Pf0 = sp.symbols("P0 p0", real=True)
    ag = {(k, s): sp.symbols(f"a{k}_{s}", real=True) for k in (1, 2) for s in "sc"}
    af = {(k, s): sp.symbols(f"u{k}_{s}", real=True) for k in (1, 2) for s in "sc"}
    Pag = {(k, s): sp.symbols(f"P{k}_{s}", real=True) for k in (1, 2) for s in "sc"}
    Paf = {(k, s): sp.symbols(f"p{k}_{s}", real=True) for k in (1, 2) for s in "sc"}

    def expand(z0, coef):
        expr = z0
        for k in (1, 2):
            expr += coef[(k, "s")] * sp.sin(k * th) + coef[(k, "c")] * sp.cos(k * th)
        return expr

    alpha = expand(a0, ag)
    phi = expand(zc, af)
    # Doppelnormierung der Impulse wie in 19.7/19.8
    P = expand(Pa0, Pag) * 2
    p = expand(Pf0, Paf) * 2
    # Modenableitungen: d sin(k th) = k cos, d cos(k th) = -k sin
    def dseries(coef):
        expr = 0
        for k in (1, 2):
            expr += coef[(k, "s")] * k * sp.cos(k * th) - coef[(k, "c")] * k * sp.sin(k * th)
        return expr

    def dseries_materie(coef, cos_moden: bool):
        """phi' = sum_k k (u_{k,s} cos k th - u_{k,c} sin k th); ohne cos-Moden nur der erste Teil."""
        expr = 0
        for k in (1, 2):
            expr += coef[(k, "s")] * k * sp.cos(k * th)
            if cos_moden:
                expr -= coef[(k, "c")] * k * sp.sin(k * th)
        return expr

    def mittel(expr):
        return sp.simplify(sp.integrate(sp.expand_trig(expr), (th, 0, 2 * sp.pi)) / (2 * sp.pi))

    Pd = dseries(Pag) * 2
    # (a) beide Materiesektoren: geschlossene Summenform fuer <r>
    r_full = Pd / 3 - p * dseries_materie(af, cos_moden=True)
    mean_full = mittel(r_full)
    formel = sum(k * (Paf[(k, "s")] * af[(k, "c")] - Paf[(k, "c")] * af[(k, "s")])
                 for k in (1, 2))
    log(f"   symbolisch K=2 (beide Materiesektoren): <r> = {mean_full}")
    log(f"      Differenz gegen sum_k k(p_{{k,s}}u_{{k,c}} - p_{{k,c}}u_{{k,s}}): "
        f"{sp.simplify(mean_full - formel)}")
    # (b) Materie ohne cos-Moden (matter_cos=0): identisches Verschwinden
    p_sin = 2 * (Pf0 + sum(Paf[(k, "s")] * sp.sin(k * th) for k in (1, 2)))
    r_par = Pd / 3 - p_sin * dseries_materie(af, cos_moden=False)
    log(f"   symbolisch K=2 (matter_cos=0): <r> = {mittel(r_par)}")

    # numerische Trapetzregel gegen dieselben Koeffizienten: Aliasingsgrenze M/2-1 = 255 >> 2K
    for mcos in (True, False):
        fam = P5.Family(2, geom_cos=True, matter_cos=mcos)
        Yv = P5.sample(fam, 1, np.random.default_rng(7))
        v0, _, _ = P5.jets(fam, Yv, "C", 0)
        log(f"   numerisch K=2, matter_cos={int(mcos)}: Trapetzmittel <r> = {float(v0[0]):.3e} "
            f"(Maximalgrad des Integranden {2 * fam.K}, exakt integriert bis Grad {fam.M // 2 - 1})")
    log("fertig")


if __name__ == "__main__":
    main()
