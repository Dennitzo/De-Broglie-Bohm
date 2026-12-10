"""Abbildung zum Zweig D(A)=0 des korrigierten K=1-Modells (Phase 3).

Liest ausschliesslich work/phase9_zweig_daten.csv, also die Gitterwerte
derselben Rechnung, die auch die Pruefungen getragen hat. Keine erneute
Modellrechnung - damit kann die Abbildung nicht vom geprueften Ausdruck
abweichen.

Ergebnis: work/phase9_zweig.png
"""

import csv
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
CSV = os.path.join(HERE, "phase9_zweig_daten.csv")
OUT = os.path.join(HERE, "phase9_zweig.png")

# Gemessene Regularitaetsradien aus work/phase9_reduktion.json
RADII = [0.02, 0.05, 0.10]
FARBEN = ["#1f3b8c", "#b54708", "#1a7f4b"]
NAMEN = [u"Punkt 1, $\\rho=0{,}02$", u"Punkt 2, $\\rho=0{,}05$",
         u"Punkt 3, $\\rho=0{,}10$"]

A, D = [], [[], [], []]
with open(CSV, encoding="utf-8") as fh:
    reader = csv.reader(fh)
    next(reader)
    for row in reader:
        A.append(float(row[0]))
        for j in range(3):
            D[j].append(float(row[j + 1]))

fig, achsen = plt.subplots(1, 2, figsize=(12.6, 4.9))

# Linke Tafel: voller Bereich, lineare Achse
ax = achsen[0]
for j in range(3):
    ax.plot(A, D[j], color=FARBEN[j], lw=1.5, label=NAMEN[j])
ax.axhline(0.0, color="black", lw=0.8)
ax.axvline(0.0, color="grey", lw=0.8, ls=":")
ax.set_xlabel(u"Inhomogenitätsmodus $A$")
ax.set_ylabel(u"$D(A)=\\{C_c,\\bar H\\}$")
ax.set_title(u"(a) $D(A)$ im Intervall $|A|\\leq 0{,}35$")
ax.legend(fontsize=9)
ax.grid(alpha=0.3)

# Rechte Tafel: Zoom auf das Regularitaetsgebiet
ax = achsen[1]
maske = [i for i, a in enumerate(A) if abs(a) <= 0.12]
As = [A[i] for i in maske]
for j in range(3):
    ax.plot(As, [D[j][i] for i in maske], color=FARBEN[j], lw=1.6, label=NAMEN[j])
    ax.plot(0.0, D[j][maske[len(maske) // 2]], "o", color=FARBEN[j], ms=6)
    ax.axvspan(-RADII[j], RADII[j], color=FARBEN[j], alpha=0.08)
ax.axhline(0.0, color="black", lw=0.8)
ax.axvline(0.0, color="grey", lw=0.8, ls=":")
ax.set_xlabel(u"Inhomogenitätsmodus $A$")
ax.set_ylabel(u"$D(A)$")
ax.set_title(u"(b) Zoom auf das Regularitaetsgebiet")
ax.legend(fontsize=9)
ax.grid(alpha=0.3)

fig.suptitle(u"Zweig $D(A)=0$: einfache Nullstelle bei $A=0$; "
             u"Schraffen in (b) sind die gemessenen Radien", fontsize=11)
fig.tight_layout(rect=(0, 0, 1, 0.94))
fig.savefig(OUT, dpi=150)
print("geschrieben:", OUT)

# Achsenbereiche und Vorzeichenwechsel ausdrucken (Datenaufschluss)
for j in range(3):
    ys = D[j]
    nz = [y for y in ys if y != 0.0]
    wechsel = sum(1 for y1, y2 in zip(nz, nz[1:]) if (y1 < 0) != (y2 < 0))
    print("Punkt %d: Wertebereich [%.4g, %.4g], Vorzeichenwechsel im Gitter: %d"
          % (j + 1, min(ys), max(ys), wechsel))
