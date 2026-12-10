"""Plot zur Phase 5: Struktur- und Konditionssprung der Constraintreduktion.

Liest work/phase5_modfamilie.json (Stufen V/V2/V3/F) und schreibt
work/phase5_kondition.png. Alle Wertepaare stammen unveraendert aus dem JSON.

Wichtig fuer die Ehrlichkeit der Abbildung: der getrimmte Fall (K=1, matter_cos=0) hat
eine identisch verschwindende Ketten-Klammermatrix. Seine Kondition ist damit nicht
definiert (im JSON: unendlich) und seine relative Feldkorrektur ist exakt 0, was auf einer
logarithmischen Achse nicht gezeichnet werden kann. Beide Grossen werden dort deshalb
NICHT als Punkt dargestellt, sondern als Textanmerkung ausgewiesen; ein künstlich
gesetzter Ersatzwert waere eine Erfindung.
"""

from __future__ import annotations

import json
import math

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

SRC = "work/phase5_modfamilie.json"
OUT = "work/phase5_kondition.png"
TRIM = dict(K=1, geom_cos=1, matter_cos=0)

rows = json.load(open(SRC, encoding="utf-8"))["F"]


def is_trim(row) -> bool:
    return all(row[k] == v for k, v in TRIM.items())


def finite_positive(rows_, key):
    out = []
    for r in rows_:
        v = r[key]
        if isinstance(v, float) and (math.isfinite(v) or v == float("inf")):
            if math.isfinite(v) and v > 0.0:
                out.append((r["K"], v))
    return out


both = [r for r in rows if r["matter_cos"] == 1]
sin = [r for r in rows if r["matter_cos"] == 0]

fig, axes = plt.subplots(1, 3, figsize=(13.5, 4.4))

# ---------------------------------------------------------------- Panel (a)
ax = axes[0]
labels = [f"K={r['K']},\nmc={r['matter_cos']}" for r in rows]
ranks = [r["rang"] for r in rows]
chain = [r["rang_gesetztheit"] for r in rows]
colors = ["#c43e2f" if r["rang"] == 0 else "#2f5fc4" for r in rows]
ax.bar(range(len(rows)), ranks, color=colors, width=0.62)
ax.plot(range(len(rows)), chain, "k--", lw=1.0, marker="o", ms=3.5,
        label="Anzahl $C_A$ der Kette")
ax.scatter([0], [0], marker="x", s=90, color="#c43e2f", zorder=5,
           label="getrimmt: Rang $0$")
ax.annotate("Rang $0$: Kette\nidentisch entartet", xy=(0, 0), xytext=(0.55, 2.1),
            fontsize=7.5, color="#c43e2f",
            arrowprops=dict(arrowstyle="->", lw=0.9, color="#c43e2f"))
ax.set_xticks(range(len(rows)))
ax.set_xticklabels(labels, fontsize=7)
ax.set_ylabel("Rang von $\\omega^{AB}=\\{C_A,C_B\\}$")
ax.set_title("(a) Rang der Ketten-Klammermatrix", fontsize=9)
ax.legend(fontsize=7, loc="upper left")
ax.set_ylim(0, max(chain) + 1.6)

# ---------------------------------------------------------------- Panel (b)
ax = axes[1]
for data, name, col, mk in ((both, "beide Sektoren (mc=1)", "#2f5fc4", "o"),
                            (sin, "ohne Materie-cos (mc=0)", "#c47f2f", "s")):
    pts = finite_positive(data, "kondition_med")
    ax.plot([p[0] for p in pts], [p[1] for p in pts], color=col, marker=mk, lw=1.6,
            ms=5, label=f"{name}, {len(pts)} Punkte")
ax.annotate("getrimmt ($K=1$, mc=0): $\\omega\\equiv0$,\nKondition nicht definiert",
            xy=(1.0, 1.0), xytext=(1.15, 4.5), fontsize=7.5,
            arrowprops=dict(arrowstyle="->", lw=0.9))
ax.set_yscale("log")
ax.set_xlabel("Modenzahl $K$")
ax.set_ylabel("Kondition $\\sigma_{\\max}/\\sigma_{\\min}$ (Median)")
ax.set_title("(b) Kondition der Klammermatrix", fontsize=9)
ax.legend(fontsize=7, loc="lower right")

# ---------------------------------------------------------------- Panel (c)
ax = axes[2]
for data, name, col, mk in ((both, "beide Sektoren (mc=1)", "#2f5fc4", "o"),
                            (sin, "ohne Materie-cos (mc=0)", "#c47f2f", "s")):
    pts = finite_positive(data, "feld_korrektur_rel_med")
    ax.plot([p[0] for p in pts], [p[1] for p in pts], color=col, marker=mk, lw=1.6,
            ms=5, label=f"{name}, {len(pts)} Punkte")
ax.axhline(1.0, color="grey", lw=0.8, ls=":")
ax.annotate("getrimmt: Korrektur exakt $0$,\nnicht darstellbar auf log-Skala",
            xy=(1.0, 3.0e-3), xytext=(1.1, 2.0e-3), fontsize=7.5,
            arrowprops=dict(arrowstyle="->", lw=0.9))
ax.set_yscale("log")
ax.set_xlabel("Modenzahl $K$")
ax.set_ylabel("$\\|\\delta v\\|/\\|v\\|$ (Median)")
ax.set_title("(c) Dirac-Korrektur der Führung", fontsize=9)
ax.legend(fontsize=7, loc="lower right")

fig.tight_layout()
fig.savefig(OUT, dpi=150)
print("geschrieben:", OUT)
for r in rows:
    print(f"{r['variante']}: Rang {r['rang']:.0f}/{r['rang_gesetztheit']}, "
          f"Kondition {r['kondition_med']:.3f}, Feldkorrektur "
          f"{r['feld_korrektur_rel_med']:.3e}, trim={is_trim(r)}")
