"""q4 (final_block, changes_log): Querverweis-, Beleg- und Zahlenabgleich der Publikation.

Geprueft wird in vier Gruppen, ausschliesslich lesend:

  1  Abschnittsverweise: Jedes im Text vorkommende §N.M zeigt auf eine ueberschrift
     mit genau dieser Nummer (Kapitel und Unterabschnitte werden manuell nummeriert
     und von Missum ins Inhaltsverzeichnis uebernommen).
  2  Belegdateien: Jeder in Backticks genannte Dateipfad mit Dateiendung sowie jedes
     eingebettete Bild existiert im Projektordner.
  3  Zahlenabgleich: Die in §19.13 (und den Dateneintraegen) gedruckten Zahlen werden
     aus den Ergebnispapieren NEU formatiert und gegen den Wortlaut des Manuskripts
     gesucht. Ein Tippfehler oder ein veraelter Wert schlaegt fehl, weil die Zeichen-
     kette aus der Datei erzeugt wird, nicht aus dem Text.
  4  Zaehlungen: Pruefungs- und Bestandszahlen der Ergebnispapiere gegen den Text.

Damit ist der Abgleich zweirichtig: Datei -> Text und Text -> Datei.
"""

import ast
import io
import json
import os
import re
import time

t0 = time.time()
ERG = []
PUB = "Publikation.md"
TEXT = io.open(PUB, encoding="utf-8").read()


def pruefe(name, ok, **daten):
    ERG.append({"name": name, "pass": bool(ok),
                "daten": {k: str(v)[:400] for k, v in daten.items()}})
    print(("  ok   " if ok else "  FEHLT ") + name, flush=True)
    for k, v in daten.items():
        print("         %s = %s" % (k, str(v)[:220]), flush=True)


# ------------------------------------------------------------------ 1: Abschnittsverweise
NUM = re.compile(r"^#{2,4}\s+(\d+(?:\.\d+)*)[.\s]")
kapitel = []
for zeile in TEXT.split("\n"):
    m = NUM.match(zeile)
    if m:
        kapitel.append(m.group(1))
kapset = set(kapitel)
refs = sorted(set(re.findall(r"§\s*(\d+(?:\.\d+)*)", TEXT)))
fehlend = [r for r in refs if r not in kapset]
pruefe("Abschnittsverweise: jedes zitierte §N.M existiert als Ueberschrift",
       not fehlend,Referenzen=len(refs), Ueberschriften=len(kapitel),
       fehlend=str(fehlend)[:300])

doppelt = [k for k in kapset if kapitel.count(k) > 1]
pruefe("Abschnittsnummern sind eindeutig vergeben", not doppelt, doppelt=str(doppelt)[:200])

# Kapitel 19 in aufsteigender Reihenfolge
k19 = [k for k in kapitel if k.startswith("19.")]
k19_sortiert = sorted(k19, key=lambda s: [int(x) for x in s.split(".")])
pruefe("Kapitel 19 steht in aufsteigender Abschnittsfolge", k19 == k19_sortiert,
       Reihenfolge=str(k19)[:300])

# ------------------------------------------------------------------ 2: Belegdateien
DATEI = re.compile(r"^[A-Za-z0-9_.\-/\\]+\.(?:py|json|lean|png|csv|md|txt|ps1|pdf)$")
pfade = set()
for m in re.findall(r"`([^`\n]{3,140})`", TEXT):
    m = m.strip().replace("\\", "/")
    if DATEI.match(m) and not m.startswith("http"):
        pfade.add(m)
for m in re.findall(r"!\[[^\]]*\]\(([^)\s]+)\)", TEXT):
    pfade.add(m.strip())
# Aufloesung: manche Stellen des Manuskripts nennen nur den nackten Dateinamen statt des
# Pfades. Erreichbar ist ein Beleg, wenn er entweder am genannten Pfad liegt oder im
# Projekt eindeutig unter genau diesem Namen auffindbar ist. Mehrdeutig oder gar nicht
# vorhanden ist ein Haengefehler.
INDEX = {}
for w, unter, dateien in os.walk("."):
    unter[:] = [d for d in unter
                if d not in (".git", ".venv", "node_modules", "__pycache__",
                             ".publication-renderer")]
    for fn in dateien:
        rel = os.path.join(w, fn)[2:].replace("\\", "/")
        INDEX.setdefault(fn.lower(), []).append(rel)
nicht_da, nackig, mehrdeutig = [], [], []
for p in sorted(pfade):
    if os.path.exists(p):
        continue
    treffer = INDEX.get(p.split("/")[-1].lower(), [])
    if len(treffer) == 1:
        nackig.append("%s -> %s" % (p, treffer[0]))
    elif len(treffer) > 1:
        mehrdeutig.append("%s: %s" % (p, treffer))
    else:
        nicht_da.append(p)
pruefe("Alle zitierten Belegdateien und eingebetteten Bilder sind im Projekt erreichbar "
       "(am genannten Pfad oder eindeutig unter diesem Namen)",
       not nicht_da and nicht_da == [] and not mehrdeutig,
       Dateien=len(pfade), nicht_vorhanden=str(nicht_da)[:300],
       mehrdeutig=str(mehrdeutig)[:200],
       nur_nackter_name="%d von %d" % (len(nackig), len(pfade)))

anhaeng = TEXT.split("### Forschungsdaten", 1)[-1]
eingebettet = sorted(set(re.findall(r"!\[[^\]]*\]\(([^)\s]+)\)", TEXT)))
nicht_gelistet = [p for p in eingebettet if p not in anhaeng]
pruefe("Jede eingebettete Abbildung ist zusaetzlich bei den Forschungsdaten aufgefuehrt",
       not nicht_gelistet, eingebettet=str(eingebettet)[:300],
       ohne_dateneintrag=str(nicht_gelistet)[:300])

# ------------------------------------------------------------------ 3: Zahlenabgleich
CACHE = {}


def lade(name):
    if name not in CACHE:
        pfad = name if os.path.exists(name) else os.path.join("work", name)
        with io.open(pfad, encoding="utf-8") as fh:
            CACHE[name] = json.load(fh)
    return CACHE[name]


def jget(obj, pfad):
    cur = obj
    for p in pfad:
        if isinstance(p, int):
            cur = cur[p]
        elif p in cur:
            cur = cur[p]
        else:
            raise KeyError(str(p))
    return cur


def detail(name, teil):
    for e in lade(name)["details"]:
        if teil in e["name"]:
            return e["daten"]
    raise KeyError(teil)


def fmt(w, spec):
    if spec == "sci":
        s = "%.2e" % w
    elif spec == "sci3":
        # vier gueltige Stellen, wie sie im Manuskript fuer die Stromproben gedruckt sind
        s = "%.3e" % w
    elif spec == "sci4":
        s = "%.4e" % w
    elif spec.startswith("f"):
        s = ("%." + spec[1:] + "f") % w
    else:
        raise ValueError(spec)
    if "e" in s:
        man, ex = s.split("e")
        vorz = "-" if man.startswith("-") else ""
        z = man.lstrip("-")
        return "%s%s{,}%s\\cdot10^{%d}" % (vorz, z[0], z[2:], int(ex))
    i, f = s.split(".")
    return "%s{,}%s" % (i, f)


def zahle(name, pfad, spec, quelle="json"):
    """Liefert die aus der Datei neu formatierte Zahl; wirft bei fehlendem Pfad."""
    if quelle == "json":
        w = jget(lade(name), pfad)
    else:
        w = jget(detail(name, pfad[0]), pfad[1])
    if isinstance(w, str):
        w = float(re.sub(r"[^0-9eE+\-. ]", "", w).split()[0])
    return fmt(float(w), spec)


VERGLEICHE = [
    # phase15_zustandsloesung: Zaehlungen und Laufzeit
    ("phase15_zustandsloesung.json", ["laufzeit_s"], "f2", "Laufzeit der symbolischen Rechnung"),
    # phase15_konvergenz: Differentzordnung und Handwert
    ("phase15_konvergenz.json", ["handwert_psi2", "fehler", 3], "sci", "FD-Fehler n=84 gegen Handwert"),
    ("phase15_konvergenz.json", ["handwert_psi2", "ordnung", 0], "f3", "FD-Ordnung 1"),
    ("phase15_konvergenz.json", ["handwert_psi2", "ordnung", 1], "f3", "FD-Ordnung 2"),
    ("phase15_konvergenz.json", ["handwert_psi2", "ordnung", 2], "f3", "FD-Ordnung 3"),
    ("phase15_konvergenz.json", ["fd_ordnung", "ordnung"], "f4", "Differentzordnung aus Psi_3"),
    # Tschebyscheff-Seite
    ("phase15_konvergenz.json", (u"Selbstkonvergenz der Chebyshev-Rekursion", "rel_psi2_psi3_psi4"), "sci",
     "Chebyshev-Selbstkonvergenz Psi_2", 0),
    ("phase15_konvergenz.json", (u"Selbstkonvergenz der Chebyshev-Rekursion", "rel_psi2_psi3_psi4"), "sci",
     "Chebyshev-Selbstkonvergenz Psi_3", 1),
    ("phase15_konvergenz.json", (u"Selbstkonvergenz der Chebyshev-Rekursion", "rel_psi2_psi3_psi4"), "sci",
     "Chebyshev-Selbstkonvergenz Psi_4", 2),
    ("phase15_konvergenz.json", (u"Chebyshev-Diskretisierung erfuellt", "fehler"), "sci", "Chebyshev-Handwertfehler"),
    # Querpruefung FD gegen Tschebyscheff, verschachtelte Gebiete
    ("phase15_konvergenz.json", ["fd_gegen_chebyshev", 0, 1, 1, 1], "sci", "FD/Cheb Psi_2 Innenbereich"),
    ("phase15_konvergenz.json", ["fd_gegen_chebyshev", 1, 1, 1, 1], "sci", "FD/Cheb Psi_3 Innenbereich"),
    ("phase15_konvergenz.json", ["fd_gegen_chebyshev", 2, 1, 1, 1], "sci", "FD/Cheb Psi_4 Innenbereich"),
    ("phase15_konvergenz.json", ["fd_gegen_chebyshev", 2, 1, 2, 1], "sci", "FD/Cheb Psi_4 randnah"),
    # Runge-Kutta und Taylor
    ("phase15_konvergenz.json", ["rk4_selbstkonvergenz", "ordnung", 0], "f3", "RK4-Ordnung 1"),
    ("phase15_konvergenz.json", ["rk4_selbstkonvergenz", "ordnung", 1], "f3", "RK4-Ordnung 2"),
    ("phase15_konvergenz.json", ["rk4_selbstkonvergenz", "norm"], "f4", "Loesungsnorm im Innenbereich"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "2", 0], "f4", "Steigung Psi_3 Punkt 1"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "2", 1], "f4", "Steigung Psi_3 Punkt 2"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "2", 2], "f4", "Steigung Psi_3 Punkt 3"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "3", 0], "f4", "Steigung Psi_4 Punkt 1"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "3", 1], "f4", "Steigung Psi_4 Punkt 2"),
    ("phase15_konvergenz.json", ["taylorenten_steigungen", "3", 2], "f4", "Steigung Psi_4 Punkt 3"),
    ("phase15_konvergenz.json", ["gitter_loesung_rel"], "sci", "Gitterabhaengigkeit n=21 gegen 42"),
    ("phase15_konvergenz.json", ["gitter_loesung_rel_11"], "sci", "Gitterabhaengigkeit n=11"),
    ("phase15_konvergenz.json", ["reichweite_x", 3, 1], "sci", "Schrittweitenvergleich bei x=0,20"),
    ("phase15_konvergenz.json", ["knotenfreiheit", 4, 1], "f4", "Knotenfreies Minimum"),
    ("phase15_konvergenz.json", ["handwert_psi2", "fehler", 0], "sci", "FD-Fehler n=11"),
    ("phase15_konvergenz.json", ["handwert_psi2", "fehler", 1], "sci", "FD-Fehler n=21"),
    ("phase15_konvergenz.json", ["handwert_psi2", "fehler", 2], "sci", "FD-Fehler n=42"),
    ("phase15_konvergenz.json", ["negativtest_ohne_rand"], "sci", "Negativtest ohne Randbedingung"),
    ("phase15_konvergenz.json", (u"Negativtest", "wert_n25"), "sci", "Negativtest Wert N=25"),
    ("phase15_konvergenz.json", (u"Negativtest", "wert_n41"), "sci", "Negativtest Wert N=41"),
    ("phase15_konvergenz.json", (u"Beschraenktheit", "qrand"), "f3", "q-Rand des berandeten Gebiets"),
    ("phase15_konvergenz.json", (u"Beschraenktheit", "max_ganzer_bereich"), "f4", "Schranke bei x=0", 0, 1),
    ("phase15_konvergenz.json", (u"Beschraenktheit", "max_ganzer_bereich"), "f4", "Schranke bei x=0,10", 1, 1),
    ("phase15_konvergenz.json", (u"Beschraenktheit", "max_ganzer_bereich"), "f4", "Schranke bei x=0,18", 2, 1),
    ("phase15_konvergenz.json", ["parameter", "q_entartung"], "f4", "Entartungslinie"),
    # phase15_zustandsloesung: Madelung, Strom, Residual
    ("phase15_zustandsloesung.json", (u"Madelung: Re", "abweichung"), "sci", "Madelung-Abweichung Realteil"),
    ("phase15_zustandsloesung.json", (u"Madelung: Re", "zwangsfunktion_C"), "f10", "Zwangsfunktion C"),
    ("phase15_zustandsloesung.json", (u"Madelung: Re", "eikonalterm_half"), "f10", "Eikonalterm"),
    ("phase15_zustandsloesung.json", (u"Madelung: Re", "potentialterm"), "f10", "Potentialterm"),
    ("phase15_zustandsloesung.json", (u"Madelung: Re", "quantenpotential"), "f10", "Quantenpotential"),
    ("phase15_zustandsloesung.json", (u"|H_q Psi| der lokalen", "gemessene_ordnung"), "f3", "Residualordnung 1", 0),
    ("phase15_zustandsloesung.json", (u"|H_q Psi| der lokalen", "gemessene_ordnung"), "f3", "Residualordnung 2", 1),
    ("phase15_zustandsloesung.json", (u"|H_q Psi| der lokalen", "residualwerte"), "sci4", "Residualwert 1", 0),
    ("phase15_zustandsloesung.json", (u"|H_q Psi| der lokalen", "residualwerte"), "sci4", "Residualwert 2", 1),
    ("phase15_zustandsloesung.json", (u"|H_q Psi| der lokalen", "residualwerte"), "sci4", "Residualwert 3", 2),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci3", "Stromprobe 1", 0, 0),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci3", "Stromprobe 2", 1, 0),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci3", "Stromprobe 3", 2, 0),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci", "Stromdifferenz 1", 0, 2),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci", "Stromdifferenz 2", 1, 2),
    ("phase15_zustandsloesung.json", (u"Stromidentitaet auch an der lokalen", "werte"), "sci", "Stromdifferenz 3", 2, 2),
    ("phase15_zustandsloesung.json", (u"Nichttrivialitaet", "abweichung"), "sci", "Negativprobe Kontinuitaet"),
]

fehler = []
gefunden = 0
for eintrag in VERGLEICHE:
    datei, pfad, spec, beschr = eintrag[:4]
    idx = eintrag[4:] if len(eintrag) > 4 else ()
    quelle = "detail" if isinstance(pfad, tuple) else "json"
    try:
        if quelle == "detail":
            w = jget(detail(datei, pfad[0]), [pfad[1]])
            if isinstance(w, str):
                w = ast.literal_eval(w)
            for i in idx:
                w = w[i]
            if isinstance(w, str):
                w = float(w)
            s = fmt(float(w), spec)
        else:
            s = fmt(float(jget(lade(datei), list(pfad))), spec)
    except Exception as e:                                    # noqa: BLE001
        fehler.append("%s: Pfad %s nicht lesbar (%s)" % (beschr, pfad, e))
        continue
    if s in TEXT:
        gefunden += 1
    else:
        fehler.append("%s: aus %s erzeugt %s, im Manuskript nicht gefunden"
                      % (beschr, datei, s))
pruefe("Gedruckte Zahlen stimmen zeichenweise mit den aus den Ergebnispapieren neu "
       "formatierten Werten ueberein (zweirichtiger Abgleich)",
       not fehler, verglichen=len(VERGLEICHE), bestanden=gefunden,
       abweichungen=str(fehler)[:400])

# ------------------------------------------------------------------ 4: Zaehlungen
ZAHLUNG = [("work/phase15_zustandsloesung.json", "$30$ von $30$"),
           ("work/phase15_konvergenz.json", "$16$ von $16$"),
           ("work/phase14_zuordnung.json", "$20$ von $20$"),
           ("work/phase13_k2_sektor.json", "$28$ von $28$"),
           ("work/phase10_quantisierung.json", "$71$ von $71$")]
zfehl = []
for datei, marker in ZAHLUNG:
    try:
        d = lade(datei)
    except Exception as e:                                    # noqa: BLE001
        zfehl.append("%s nicht lesbar (%s)" % (datei, e))
        continue
    if "pruefungen" in d:
        ges, bes = int(d["pruefungen"]), int(d["bestanden"])
    else:                                                     # aelteres Schema
        ges = len(d["checks"])
        bes = sum(1 for c in d["checks"] if c.get("pass"))
    sol = "$%d$ von $%d$" % (bes, ges)
    if not (d["all_pass"] and bes == ges):
        zfehl.append("%s: all_pass oder Zaehlung nicht vollstaendig" % datei)
    if sol != marker:
        zfehl.append("%s: Papier sagt %s, Text nennt %s" % (datei, sol, marker))
    elif marker not in TEXT:
        zfehl.append("%s: Text enth%C3%A4lt nicht %s" % (datei, marker))
pruefe("Pruefungszaehlungen der Ergebnispapiere stimmen mit dem Manuskript ueberein "
       "und alle Papiere melden all_pass",
       not zfehl, papiere=len(ZAHLUNG), abweichungen=str(zfehl)[:400])

# ------------------------------------------------------------------ Bericht
alle = [e["pass"] for e in ERG]
bericht = {"lauf": "phase16_belege",
           "pruefungen": len(ERG), "bestanden": int(sum(alle)), "all_pass": all(alle),
           "abschnitte": len(kapitel), "referenzen": len(refs), "belegdateien": len(pfade),
           "zahlen_verglichen": len(VERGLEICHE), "zahlen_wiedergefunden": gefunden,
           "details": ERG, "laufzeit_s": round(time.time() - t0, 2), "fertig": True}
with open("work/phase16_belege.json", "w", encoding="utf-8") as fh:
    json.dump(bericht, fh, ensure_ascii=False, indent=2)
print("\n%d/%d Pruefungen bestanden, all_pass=%s, %d Zahlen geprueft, %.2f s"
      % (sum(alle), len(ERG), all(alle), len(VERGLEICHE), time.time() - t0), flush=True)
raise SystemExit(0 if all(alle) else 1)
