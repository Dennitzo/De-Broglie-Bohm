# De-Broglie-Bohm-Theorie und ihre Feld- und Geometrieerweiterung

Dieses Repository enthält die deutschsprachige Fachpublikation zur De-Broglie-Bohm-Theorie sowie ausgewählte Python-Modelle, Lean-Beweise und Abbildungen.

## Publikation

- [Publikation als Markdown](Publikation.md)
- [Publikation als PDF](Publikation.pdf)

Die Arbeit behandelt Bohmsche Teilchen- und Felddynamik, relativistische Modelle sowie ausgewählte Anwendungen in Quantenfeldtheorie, Gravitation und Kosmologie. Die Aussagen gelten jeweils innerhalb der in der Publikation beschriebenen Modelle und Voraussetzungen. Numerische Simulationen und formale Beweise ersetzen keinen allgemeinen physikalischen oder empirischen Nachweis.

## Begleitmaterial

- `work/`:
  - Python-Modelle und Prüfskripte; die Prüfskripte der späteren Kapitel heißen `phaseNN_<thema>.py` und nutzen das gemeinsame Hilfsmodul `work/pruefrahmen.py`;
  - die in der Publikation eingebundenen Abbildungen (`work/phase*.png`);
  - die Lean-Beweismodule unter `work/lean/`.
- `figures/`: Abbildungen und Plots früherer Modellrechnungen als PNG- und SVG-Dateien.

Die freigegebene Dateiauswahl enthält keine lokalen Quellenkopien, Rohdaten, Forschungsnotizen, Prüfberichte oder Build-Artefakte. Literaturangaben und fachliche Einordnung stehen in der Publikation.

**Was versioniert ist und was nicht.** Versioniert sind die Publikation, der Code, der ihre Ergebnisse erzeugt oder prüft, und die Lean-Module. Ergebnisdateien, die die Skripte beim Ausführen erzeugen, sind reproduzierbar und werden nicht mitgeführt: `.json`, `.npz`, `.txt` und Plots in `work/` sowie die `phase*.json` im Hauptordner. Ebenfalls nicht mitgeführt werden die Prüfquittungen, Axiomenaudits und Entwürfe der Lean-Prüfung (`work/lean/.missum/`) und kurzlebige Sonden (`work/**/_*.py`). Hilfsskripte, deren Name auf Prüfung, Analyse oder Plot hinweist (etwa `*_check.py`, `*plot*.py`, `*validat*.py`), sind standardmäßig ausgeschlossen. Ausgenommen sind die Skripte, die die Publikation als Beleg nennt; sie sind in `.gitignore` einzeln freigegeben. Nennt die Publikation ein neues Skript dieser Art oder bindet sie eine neue Abbildung aus `work/` ein, muss es dort ergänzt werden.

## Python-Skripte

Die Python-Dateien sind eigenständige Modelle und Berechnungen; ein gemeinsamer Projekt-Runner ist nicht enthalten. Für das Feldmodell installiere Python und NumPy, SciPy sowie SymPy in einer lokalen Umgebung und starte es vom Repository-Hauptverzeichnis:

```powershell
python -m pip install numpy==2.5.2 scipy==1.17.1 sympy==1.14.0
python Bohmian_Field_Model.py
```

Die symbolischen Prüfungen des verallgemeinerten Gleichungssystems (Kapitel 22) laufen ohne Eingabedaten:

```powershell
python work/phase12_verallgemeinertes_system.py
```

Die Prüfskripte ab `work/phase21_gowdy_reduktion.py` rechnen ohne Eingabedaten. Sie schreiben ihr Ergebnis (Prüfzahl, Gegenproben, `all_pass`, Laufzeit) als `<name>.json` in den aktuellen Arbeitsordner. Eine Ausnahme ist `phase23_kapitel22_erweiterung.py`: Es schreibt nach `work/` und muss vom Hauptverzeichnis aus gestartet werden. Die übrigen startet man am besten aus einem eigenen Ausgabeordner, zum Beispiel:

```powershell
New-Item -ItemType Directory -Force ergebnisse | Out-Null; Set-Location ergebnisse; python ..\work\phase41_einzeit_gowdy.py
```

Andere Skripte können zusätzliche lokale Eingabedaten voraussetzen. Solche Daten sind nicht Bestandteil dieses Repositories.

## Lean-Beweise

Die Lean-Module bilden ein Beweisnetz in Ast-Ordnern unter `work/lean/`: `Basis/` (Kapitel 2, Zentrum), `Relativistisch/`, `Quantenfeld/`, `GeometrieFeld/`, `NFelder/`, `Bounce/`, `Konsistenz/` und `Funktional/`, jeweils mit Zweigen für Teilthemen. Jede Datei beginnt mit einem Kopfblock aus Beweis, Kapitel, Baut auf und Aussage. Frühere Prüfskripte liegen in `work/lean/_archiv/`. Die Prüfbelege der Lean-Prüfung (`work/lean/.missum/`) werden bei jeder Prüfung lokal neu erzeugt und sind nicht Teil des Repositories. Die Module verwenden Mathlib. Die lokale Lake-Konfiguration und Build-Artefakte werden nicht mitveröffentlicht; zum erneuten Kompilieren ist eine passende Lean-/Mathlib-Umgebung erforderlich.

Stand: alle 226 Module am 8. Dezember 2026 geprüft (Lean 4.30.0, Mathlib `c5ea0035`), in einem gemeinsamen Durchlauf und danach die berichtigten Module `GowdyBianchiBilanz`, `GowdyBianchiSchliessung`, `GowdyGlaettung` und `GowdyGlobaleImpulsbedingung` einzeln erneut; alle `KernelAccepted` mit bestandenem Axiomenaudit (`propext`, `Classical.choice`, `Quot.sound`). Ein Verzeichnis aller Module nach Kapitel steht im Anhang der Publikation unter „Belegverzeichnis nach Kapiteln“.

| Ast | Module | Beweise |
|---|---|---|
| `Basis/` | 18 | 208 |
| `Relativistisch/` | 22 | 281 |
| `Quantenfeld/` | 13 | 342 |
| `GeometrieFeld/` | 32 | 743 |
| `NFelder/` | 18 | 281 |
| `Bounce/` | 24 | 697 |
| `Konsistenz/` | 36 | 710 |
| `Funktional/` | 63 | 1826 |
| **Summe** | **226** | **5088** |
