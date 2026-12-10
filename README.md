# De-Broglie-Bohm-Theorie und ihre Feld- und Geometrieerweiterung

Dieses Repository enthält die deutschsprachige Fachpublikation zur De-Broglie-Bohm-Theorie sowie ausgewählte Python-Modelle, Lean-Beweise und Abbildungen.

## Publikation

- [Publikation als Markdown](Publikation.md)
- [Publikation als PDF](Publikation.pdf)

Die Arbeit behandelt Bohmsche Teilchen- und Felddynamik, relativistische Modelle sowie ausgewählte Anwendungen in Quantenfeldtheorie, Gravitation und Kosmologie. Die Aussagen gelten jeweils innerhalb der in der Publikation beschriebenen Modelle und Voraussetzungen. Numerische Simulationen und formale Beweise ersetzen keinen allgemeinen physikalischen oder empirischen Nachweis.

## Begleitmaterial

- `work/`: freigegebene Python-Modelle und Lean-Beweismodule unter `work/lean/`.
- `figures/`: Abbildungen und Plots als PNG- und SVG-Dateien.

Die freigegebene Dateiauswahl enthält keine lokalen Quellenkopien, Rohdaten, Forschungsnotizen, Prüfberichte oder Build-Artefakte. Literaturangaben und fachliche Einordnung stehen in der Publikation.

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

Andere Skripte können zusätzliche lokale Eingabedaten voraussetzen. Solche Daten sind nicht Bestandteil dieses Repositories.

## Lean-Beweise

Die Lean-Module bilden ein Beweisnetz in Ast-Ordnern unter `work/lean/`: `Basis/` (Kapitel 2, Zentrum), `Relativistisch/`, `Quantenfeld/`, `GeometrieFeld/`, `NFelder/`, `Bounce/`, `Konsistenz/` und `Funktional/`, jeweils mit Zweigen für Teilthemen. Jede Datei beginnt mit einem Kopfblock aus Beweis, Kapitel, Baut auf und Aussage. Prüfbelege liegen in `work/lean/.missum/receipts/`, frühere Prüfskripte in `work/lean/_archiv/`. Die Module verwenden Mathlib. Die lokale Lake-Konfiguration und Build-Artefakte werden nicht mitveröffentlicht; zum erneuten Kompilieren ist eine passende Lean-/Mathlib-Umgebung erforderlich.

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
