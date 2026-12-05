"""Verfeinerungsreihe fuer den Balance-Test: welche Ordnung gilt ab welchem h?

Fortsetzung von work/phase10_probe_balance.py. Gesucht ist die lokale Ordnung
p = log2( d(h) / d(h/2) ), die mit Driftterm gegen +1 und ohne Driftterm gegen -1
gehen muss. Fuer die q-Richtung liegt die Entartungslinie bei |nq| = sqrt(2)/3,
der Abstand des Ankers z = 0.2 betraegt also nur 0,271; dort konvergiert die
Taylor-Reihe langsam, und ein zu grosses h zeigt eine scheinbare Ordnung
ausserhalb der Erwartung. Diese Probe liefert die Reihe, damit die Toleranzen im
Hauptskript belegt und nicht geraten werden.
"""

import mpmath as mp

mp.mp.dps = 40

mu_f = lambda x, z: mp.e ** (4.5 * x) / (mp.sqrt(2) * mp.sqrt(1 - mp.mpf("4.5") * z * z))
G = {"n": lambda x, z: -mp.e ** (-3 * x),
     "c": lambda x, z: mp.e ** (-3 * x) * (1 - mp.mpf("4.5") * z * z),
     "q": lambda x, z: 2 * mp.e ** (-3 * x)}
B = {"n": lambda x, z: -1.5 * mp.e ** (-3 * x),
     "c": lambda x, z: mp.mpf(0),
     "q": lambda x, z: 9 * mp.e ** (-3 * x) * z / (1 - mp.mpf("4.5") * z * z)}

X_ANKER = mp.mpf("0.1")
Z_ANKER = mp.mpf("0.2")


def punkt(achse, t):
    if achse == "n":
        return t, Z_ANKER
    if achse == "c":
        return X_ANKER, mp.mpf("0.0")
    return X_ANKER, t


def defekt(achse, anker, h, mit_drift):
    x0, z0 = punkt(achse, anker)
    x1, z1 = punkt(achse, anker + h)
    li = mu_f(x0, z0) * G[achse](x0, z0) / h ** 2
    lj = mu_f(x1, z1) * G[achse](x1, z1) / h ** 2
    if mit_drift:
        li = li + mu_f(x0, z0) * B[achse](x0, z0) / (2 * h)
        lj = lj - mu_f(x1, z1) * B[achse](x1, z1) / (2 * h)
    return abs(li - lj)


def f_wert(achse, t):
    x, z = punkt(achse, t)
    return mu_f(x, z) * G[achse](x, z)


for achse, anker in (("n", X_ANKER), ("c", X_ANKER), ("q", Z_ANKER)):
    print("\nAchse %s, Anker %s" % (achse, anker), flush=True)
    hs = [mp.mpf("0.2") / 2 ** k for k in range(7)]
    for mit in (True, False):
        werte = [defekt(achse, anker, h, mit) for h in hs]
        zeile = ["%.5f" % w for w in werte]
        print("  %-5s Defekte: %s" % ("mit" if mit else "ohne", "  ".join(zeile)), flush=True)
        ps = []
        for k in range(len(werte) - 1):
            if werte[k] == 0 or werte[k + 1] == 0:
                ps.append("-")
            else:
                ps.append("%.4f" % mp.log(werte[k] / werte[k + 1], 2))
        print("  %-5s Ordnung p: %s" % ("mit" if mit else "ohne", "  ".join(ps)), flush=True)
    d3 = mp.diff(lambda t: f_wert(achse, t), anker, 3)
    for h in (mp.mpf("0.05"), mp.mpf("0.025"), mp.mpf("0.0125")):
        d = defekt(achse, anker, h, True)
        v = abs(d3) * h / 12
        if v == 0:
            continue
        print("  h=%.5f: Defekt mit Drift %s, f'''h/12 = %s, relativ %s"
              % (h, mp.nstr(d, 6), mp.nstr(v, 6), mp.nstr(abs(d - v) / v, 3)), flush=True)
