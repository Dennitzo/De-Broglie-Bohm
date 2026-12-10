"""Abbildung der gefuehrten Dynamik aus work/phase10_gefuehrt_daten.csv.

Erzeugt work/phase10_gefuehrt.png mit vier Feldern:

A  Dichte rho(n) = e^{3n}|psi|^2/beta zu den vier Schnappschuessen der Evolution,
   dazu das effektive Potential V_eff(n) (gestrichelt, eigene Skala).
B  Gefuehrte Bahn n(t) gegen die klassische Bahn auf derselben Hamilton-Funktion,
   darunter der Betrag ihrer Differenz.
C  Quantenpotential Q(n) und effektives Potential V_eff(n) im Endzustand.
D  Fuehrungsgeschwindigkeitsfeld v(n) im Endzustand mit der Dichte als Zweitskala.

Die Daten stammen ausschliesslich aus work/phase10_quantisierung.py; das Skript
rechnet nichts Neues, es stellt nur die dort geprueften Groessen dar.
"""

import csv
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
DATEN = os.path.join(HERE, "phase10_gefuehrt_daten.csv")
ZIEL = os.path.join(HERE, "phase10_gefuehrt.png")

feld_n, rho_end, v_end, q_end, veff_end, zeit_feld = [], [], [], [], [], None
gef_t, gef_n = [], []
kla_t, kla_n = [], []
schnapp = {}

with open(DATEN, encoding="utf-8") as fh:
    for zeile in csv.DictReader(fh):
        typ = zeile["typ"]
        if typ == "FELD":
            zeit_feld = float(zeile["zeit"])
            feld_n.append(float(zeile["n"]))
            rho_end.append(float(zeile["dichte"]))
            v_end.append(float(zeile["fuehrungsgeschwindigkeit"]))
            q_end.append(float(zeile["quantenpotential"]))
            veff_end.append(float(zeile["effektives_potential"]))
        elif typ == "GEF":
            gef_t.append(float(zeile["zeit"]))
            gef_n.append(float(zeile["n"]))
        elif typ == "KLA":
            kla_t.append(float(zeile["zeit"]))
            kla_n.append(float(zeile["n"]))
        elif typ == "SCHN":
            z = float(zeile["zeit"])
            schnapp.setdefault(z, []).append((float(zeile["n"]), float(zeile["dichte"])))

print("gelesene Daten: %d Gitterpunkte im Endzustand (t = %.3f), %d gefuehrte und %d "
      "klassische Bahnpunkte, %d Schnappschuesse"
      % (len(feld_n), zeit_feld, len(gef_t), len(kla_t), len(schnapp)))

fig, achsen = plt.subplots(2, 2, figsize=(11.5, 8.2))

# ---------------------------------------------------------------- A: Dichte
ax = achsen[0, 0]
farben = plt.cm.viridis([0.05, 0.35, 0.65, 0.95])
for (zeit, kurve), farbe in zip(sorted(schnapp.items()), farben):
    xs = [p[0] for p in kurve]
    ys = [p[1] for p in kurve]
    ax.plot(xs, ys, color=farbe, lw=1.3, label="t = %.2f" % zeit)
spitze = max(rho_end)
ax.plot(feld_n, [v * 0.02 * spitze for v in veff_end], "k--", lw=1.0,
        label=r"$V_{\mathrm{eff}}(n)$, auf $\rho$ skaliert")
ax.set_xlabel(r"$n$")
ax.set_ylabel(r"$\rho(n)=e^{3n}|\psi|^2/\beta$")
ax.set_title("A  Ausbreitung der gefuehrten Dichte")
ax.legend(fontsize=8)
ax.grid(alpha=0.3)

# ---------------------------------------------------------------- B: Bahnen
ax = achsen[0, 1]
ax.plot(gef_t, gef_n, "-", lw=1.8, color="tab:blue", label="gefuehrte Bahn")
ax.plot(kla_t, kla_n, "--", lw=1.5, color="tab:red", label="klassische Bahn")
ax.set_xlabel(r"Zeit $t$")
ax.set_ylabel(r"Konfiguration $n(t)$")
ax.set_title("B  Gefuehrte und klassische Bahn")
ax.legend(fontsize=9)
ax.grid(alpha=0.3)
ax2 = ax.twinx()
def klassischer_an(t):
    """Klassischer Wert zu Zeit t, lineare interpoliert, feste an der Grenznahen."""
    if t <= kla_t[0]:
        return kla_n[0]
    if t >= kla_t[-1]:
        return kla_n[-1]
    for j in range(len(kla_t) - 1):
        if kla_t[j] <= t <= kla_t[j + 1]:
            frac = (t - kla_t[j]) / (kla_t[j + 1] - kla_t[j])
            return kla_n[j] + frac * (kla_n[j + 1] - kla_n[j])
    return kla_n[-1]


d = [abs(ng - klassischer_an(t)) for t, ng in zip(gef_t, gef_n)]
ax2.plot(gef_t, d, ":", lw=1.4, color="tab:gray", label=r"$|n_{\rm gef} - n_{\rm klass}|$")
ax2.set_ylabel("Abweichung", color="tab:gray")
ax2.tick_params(axis="y", colors="tab:gray")
ax2.legend(fontsize=8, loc="lower right")
print("Bahn: gefuehrt endet bei n = %.6f, klassisch bei n = %.6f, maximale "
      "Abweichung = %.6f" % (gef_n[-1], kla_n[-1], max(d)))

# ---------------------------------------------------------------- C: Potentiale
ax = achsen[1, 0]
ax.plot(feld_n, veff_end, "-", lw=1.6, color="tab:red",
        label=r"$V_{\mathrm{eff}}(n)=A(n)B_{00}+\hbar m/2$")
ax.plot(feld_n, q_end, "-", lw=1.6, color="tab:purple",
        label=r"Quantenpotential $Q(n)$")
ax.axhline(0.0, color="k", lw=0.6)
ax.set_xlabel(r"$n$")
ax.set_ylabel("Energie")
ax.set_title("C  Effektives Potential und Quantenpotential, t = %.2f" % zeit_feld)
ax.legend(fontsize=9)
ax.grid(alpha=0.3)
bereich = [i for i, x in enumerate(feld_n) if -0.9 < x < 0.9]
ve = [veff_end[i] for i in bereich]
qq = [q_end[i] for i in bereich]
print("Im Bereich -0.9 < n < 0.9: |Q| bis %.4f gegen |V_eff| bis %.4f"
      % (max(abs(v) for v in qq), max(abs(v) for v in ve)))

# ---------------------------------------------------------------- D: Geschwindigkeitsfeld
ax = achsen[1, 1]
ax.plot(feld_n, v_end, "-", lw=1.6, color="tab:blue", label=r"$v(n)=G^{nn}\hbar\,\partial_n S$")
ax.set_xlabel(r"$n$")
ax.set_ylabel(r"Fuehrungsgeschwindigkeit $v$", color="tab:blue")
ax.tick_params(axis="y", colors="tab:blue")
ax.grid(alpha=0.3)
ax3 = ax.twinx()
ax3.plot(feld_n, rho_end, "-", lw=1.2, color="tab:green",
         label=r"Dichte $\rho(n)$ im Endzustand")
ax3.set_ylabel(r"$\rho$", color="tab:green")
ax3.tick_params(axis="y", colors="tab:green")
linien1, etiketten1 = ax.get_legend_handles_labels()
linien2, etiketten2 = ax3.get_legend_handles_labels()
ax.legend(linien1 + linien2, etiketten1 + etiketten2, fontsize=9, loc="upper left")
ax.set_title("D  Fuehrungsfeld und Dichte im Endzustand")

fig.suptitle("Bohmsche Fuehrung auf dem reduzierten K=1-Modell: "
             "Crank-Nicolson, $\\hbar=1$, $\\beta=1$, $m=0{,}8$, $G$itter 400 Punkte",
             fontsize=11)
fig.tight_layout(rect=(0, 0, 1, 0.96))
fig.savefig(ZIEL, dpi=150)
print("geschrieben:", ZIEL)
