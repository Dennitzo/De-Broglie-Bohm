#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Phase 11 (Ergaenzung): Nachrechnung der in §19.14 gedruckten Zahlenwerte.

Anlass.  Der Text zu §19.14 nennt drei Zahlen, die unabhaengig vom Hauptskript
`work/phase11_zweig.py` bestaetigt oder berichtigt werden sollen:

  (1) die zweite Ableitung von L(k_p) = H_{0,AA}(0, k_p), im Text mit
      (135/4) e^{-3/2} beziffert;
  (2) die vierte Ableitung des *unreduzierten* Symbols nach k_p bei festgehal-
      tenem Loesungspaar (A*, K_0*) - sie muss wegen der Quadratik in k_p bis
      auf Rundung null sein;
  (3) die vierte Ableitung des *reduzierten* Symbols (A stationaer eliminiiert)
      bei lambda = 1/5 und lambda = 1/50 gegen den Formelwert
      d^4/dk_p^4 (-lambda^2 F^2 / (2L)).

Das Skript importiert dazu die Funktionen des Hauptskripts, laesst dessen
eigene Pruefungen laufen und rechnet die drei Groessen mit eigenen
Fuenf-Punkt-Schemata und Richardson-Extrapolation nach.  Das Hauptskript endet
mit sys.exit; der Exit wird beim Import abgefangen.

Ausgabe: work/phase11_zweig_tabelle.json
Aufruf:  python work/phase11_zweig_tabelle.py
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import sys
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
T0 = time.time()

import mpmath as mp  # noqa: E402
import sympy as sp  # noqa: E402


def _lade_hauptskript():
    """Fuehrt work/phase11_zweig.py als Quelltext aus und gibt seinen Namenraum zurueck.

    Ein normaler Import ist hier nicht brauchbar: das Hauptskript endet mit
    sys.exit, und ein waehrend des Imports ausgeloesstes SystemExit fuehrt dazu,
    dass Python das halb fertige Modul aus sys.modules entfernt und der Name
    beim Aufrufer gar nicht erst gebunden wird.  Die Ausfuehrung per exec in
    einem eigenen Namensraum haelt alle Groessen fest.
    """
    pfad = os.path.join(HERE, "phase11_zweig.py")
    quelltext = open(pfad, encoding="utf-8").read()
    ns = {"__name__": "phase11_zweig_ausgefuehrt", "__file__": pfad,
          "__builtins__": __builtins__}
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(quelltext, pfad, "exec"), ns)  # noqa: S102
    except SystemExit:
        pass  # das Hauptskript beendet sich selbst mit dem Pruefstatus
    return ns


_ns = _lade_hauptskript()


class _Modul:
    """Liest die Groessen des ausgefuehrten Hauptskripts als Attribute."""

    def __getattr__(self, name):
        return _ns[name]


Z = _Modul()

mp.mp.dps = 60
BERICHT = os.path.join(HERE, "phase11_zweig_tabelle.json")
KF = Z.K0FREI
KPD = Z.KPD
H = mp.mpf


def d4(f, x, h):
    """Fuenf-Punkt-Formel fuer die vierte Ableitung, Fehlerterm O(h^2)."""
    return (f(x - 2 * h) - 4 * f(x - h) + 6 * f(x) - 4 * f(x + h) + f(x + 2 * h)) / h ** 4


def richardson(f, x, hs):
    """Richardson-Extrapolation ueber zwei Schrittweiten (Fehler O(h^2))."""
    a, b = d4(f, x, H(hs[0])), d4(f, x, H(hs[1]))
    return (16 * b - a) / 15, a, b


REPORT = {
    "lauf": "phase11_zweig_tabelle",
    "zweck": ("Nachrechnung der in 19.14 gedruckten Zahlen: zweite Ableitung von L, "
              "vierte Ableitung des unreduzierten und des reduzierten Symbols nach k_p"),
    "daten": {"beta": str(Z.BETA), "m": str(Z.MASS), "n_a0": str(Z.NA), "n_c": str(Z.NC),
              "n_q": str(Z.NQ), "k0": str(Z.K0D), "k_p": str(Z.KPD),
              "K0_frei": str(mp.nstr(KF, 20))},
    "hauptskript_pruefungen": len(Z.CHECKS),
    "hauptskript_all_pass": all(c["ok"] for c in Z.CHECKS),
    "loesungen_hauptskript": Z.loesungen,
}

# ---------------------------------------------------------------- (1) L(k_p)
print("Block A: zweite und vierte Ableitung von L(k_p) = H_{0,AA}(0, k_p)", flush=True)
Lfun = lambda kap: Z.ev(H("0"), KF, H("0"), kap)["HAA"]  # noqa: E731
lstich = []
for s in ("-0.1", "-0.05", "0", "0.05", "0.1"):
    lstich.append({"k_p": mp.nstr(KPD + H(s), 12), "L": mp.nstr(Lfun(KPD + H(s)), 14)})
d2_analytisch = mp.mpf(sp.N(sp.Rational(135, 4) * sp.exp(-sp.Rational(3, 2)), 30))
d2_num = (Lfun(KPD + H("0.01")) - 2 * Lfun(KPD) + Lfun(KPD - H("0.01"))) / H("0.0001")
d4_L = richardson(Lfun, KPD, ("0.02", "0.01"))
REPORT["L_kp"] = {
    "stichproben": lstich,
    "zweite_ableitung_analytisch_135_4_e_minus_3_2": mp.nstr(d2_analytisch, 16),
    "zweite_ableitung_numerisch": mp.nstr(d2_num, 16),
    "differenz": mp.nstr(abs(d2_num - d2_analytisch), 6),
    "vierte_ableitung_richardson": mp.nstr(d4_L[0], 8),
    "ok_zweite_ableitung": bool(abs(d2_num - d2_analytisch) < H("1e-12")),
    "ok_vierte_ableitung_null": bool(abs(d4_L[0]) < H("1e-12")),
}
for k in ("zweite_ableitung_analytisch_135_4_e_minus_3_2", "zweite_ableitung_numerisch", "differenz"):
    print(f"   {k} = {REPORT['L_kp'][k]}", flush=True)

# ------------------------------------------------- (2) unreduziertes Symbol
print("Block B: vierte Ableitung des unreduzierten Symbols nach k_p", flush=True)
unred = {}
for lamr, name in ((mp.mpf("0.2"), "1/5"), (mp.mpf("0.02"), "1/50"), (mp.mpf("0.002"), "1/500")):
    Av, Kv, _ = Z.newton_pair(lamr, KF)
    f_unred = lambda kap: Z.ev(Av, Kv, lamr, kap)["H"]  # noqa: E731
    r1 = richardson(f_unred, KPD, ("0.05", "0.025"))
    r2 = richardson(f_unred, KPD, ("0.025", "0.0125"))
    unred[name] = {"A_stern": mp.nstr(Av, 16), "K0_stern": mp.nstr(Kv, 16),
                   "richardson_h0p05_h0p025": mp.nstr(r1[0], 8),
                   "richardson_h0p025_h0p0125": mp.nstr(r2[0], 8)}
    print(f"   lam={name:>5}: 4. Ableitung = {unred[name]['richardson_h0p05_h0p025']} "
          f"(zweite Extrapolation {unred[name]['richardson_h0p025_h0p0125']})", flush=True)
REPORT["unreduziertes_symbol"] = unred
REPORT["unreduziertes_symbol_ok"] = bool(
    all(abs(H(v["richardson_h0p05_h0p025"])) < H("1e-20") for v in unred.values()))

# --------------------------------------------------- (3) reduziertes Symbol
print("Block C: vierte Ableitung des reduzierten Symbols gegen die Formel", flush=True)
kp = Z.kp
na, nc, nq, k0, bb, mm = Z.na, Z.nc, Z.nq, Z.k0, Z.bb, Z.mm
F_SYM = -3 * nc * nq ** 3 * sp.exp(3 * na) / (16 * bb)
L_SYM = Z.LPOLY
red = {}
for lamr, name in ((mp.mpf("0.2"), "1/5"), (mp.mpf("0.02"), "1/50")):
    # Das reduzierte Symbol ist C(z) = H(A(z), z; lambda) mit stationaerem A.
    # Fuer jede Probenahme von k_p muss A daher neu geloest werden; wird A fest-
    # gehalten, misst man wieder das unreduzierte Symbol (vierte Ableitung null).
    def f_red(kap):
        a_st = Z.newton_A(lamr, kpv=kap)
        return Z.ev(a_st, KF, lamr, kap)["H"]
    r1 = richardson(f_red, KPD, ("0.05", "0.025"))
    r2 = richardson(f_red, KPD, ("0.025", "0.0125"))
    formel = -sp.Symbol("lam") ** 2 * sp.diff(F_SYM ** 2 / (2 * L_SYM), kp, 4)
    einsetzung = {Z.lam: sp.Rational(name), na: sp.Rational(1, 2),
                  nc: sp.Rational(3, 4), nq: sp.Rational(2, 5),
                  bb: sp.Rational(3, 2), mm: sp.Rational(7, 10),
                  kp: sp.Rational(-1, 3), sp.Symbol("lam"): sp.Rational(name)}
    fval = mp.mpf(sp.N(sp.simplify(formel.subs(einsetzung)), 25))
    red[name] = {"messung_richardson_h0p05": mp.nstr(r1[0], 12),
                 "messung_richardson_h0p025": mp.nstr(r2[0], 12),
                 "formel_minus_lam2_F2_2L": mp.nstr(fval, 12),
                 "absolute_differenz": mp.nstr(r1[0] - fval, 6),
                 "relative_abweichung_prozent": mp.nstr(abs((r1[0] - fval) / fval) * 100, 6)}
    print(f"   lam={name:>5}: Messung {red[name]['messung_richardson_h0p05']}, "
          f"Formel {red[name]['formel_minus_lam2_F2_2L']}, "
          f"rel. Abweichung {red[name]['relative_abweichung_prozent']} %", flush=True)
REPORT["reduziertes_symbol"] = red
REPORT["relative_abweichungen_prozent"] = [red[n]["relative_abweichung_prozent"] for n in ("1/5", "1/50")]
REPORT["verhaeltnis_rel_abweichung"] = mp.nstr(
    H(red["1/5"]["relative_abweichung_prozent"]) / H(red["1/50"]["relative_abweichung_prozent"]), 6)
REPORT["absolute_differenzen"] = [red[n]["absolute_differenz"] for n in ("1/5", "1/50")]
REPORT["verhaeltnis_abs_differenz"] = mp.nstr(
    abs(H(red["1/5"]["absolute_differenz"]) / H(red["1/50"]["absolute_differenz"])), 6)

# Residuen der gemeinsamen Loesung (Text nennt 2,0e-51 und 4,6e-55 bei lambda=1/5)
REPORT["residuen_textvergleich"] = {
    x["lambda"]: {"betrag_H": x["residual_H"], "betrag_H_A": x["residual_H_A"],
                  "det_jacobi": x["det_Jacobi"]} for x in Z.loesungen}

REPORT["ok_red_skalierung"] = bool(
    H(REPORT["verhaeltnis_abs_differenz"]) > H("300")
    and abs(H(REPORT["relative_abweichungen_prozent"][0])) < H("8"))
REPORT["crc32"] = format(zlib.crc32(json.dumps(
    {"L": REPORT["L_kp"], "u": unred, "r": red}, sort_keys=True).encode("utf-8"))
    & 0xFFFFFFFF, "08x")
REPORT["pruefungen"] = {
    "L_zweite_ableitung": REPORT["L_kp"]["ok_zweite_ableitung"],
    "L_vierte_ableitung_null": REPORT["L_kp"]["ok_vierte_ableitung_null"],
    "unreduziertes_symbol_vierte_ableitung_null": REPORT["unreduziertes_symbol_ok"],
    "reduziertes_symbol_bei_formel": REPORT["ok_red_skalierung"],
    "hauptskript": REPORT["hauptskript_all_pass"],
}
REPORT["all_pass"] = all(REPORT["pruefungen"].values())
REPORT["laufzeit_s"] = round(time.time() - T0, 1)
REPORT["fertig"] = True
with open(BERICHT, "w", encoding="utf-8") as fh:
    json.dump(REPORT, fh, indent=2, ensure_ascii=False)
print(f"\nPruefungen: {REPORT['pruefungen']}  all_pass={REPORT['all_pass']}  "
      f"Laufzeit {REPORT['laufzeit_s']} s", flush=True)
