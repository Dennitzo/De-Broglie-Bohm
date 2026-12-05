"""Vorabprobe des festzumachenden Balance-Tests fuer die Selbstadjungiertheit.

Der bisherige Test in work/phase10_quantisierung.py bildet das Maximum des
Balance-Defekts ueber ein Gitter, das sich mit h aendert; das ist kein sauberer
Konvergenztest. Diese Probe rechnet an festen Ankerpunkten und vergleicht mit der
analytischen Vorhersage fuer f = mu * G^{ii}:

    mit Driftterm b = f'/mu:   Defekt = f''' h / 12 + O(h^2)     -> O(h)
    ohne Driftterm:            Defekt = f'/h + f''/2 + O(h)      -> O(1/h)

Die Ableitungen werden zweifach gewonnen: einmal mit mpmaths diff, einmal mit
per Hand hergeleiteten geschlossenen Formeln. Beide muessen uebereinstimmen.
"""

import mpmath as mp

mp.mp.dps = 30

mu_f = lambda x, z: mp.e ** (4.5 * x) / (mp.sqrt(2) * mp.sqrt(1 - mp.mpf("4.5") * z * z))
gnn_f = lambda x: -mp.e ** (-3 * x)
gcc_f = lambda x, z: mp.e ** (-3 * x) * (1 - mp.mpf("4.5") * z * z)
gqq_f = lambda x: 2 * mp.e ** (-3 * x)
b_n_f = lambda x, z: -1.5 * mp.e ** (-3 * x)
b_c_f = lambda x, z: mp.mpf(0)
b_q_f = lambda x, z: 9 * mp.e ** (-3 * x) * z / (1 - mp.mpf("4.5") * z * z)

A = mp.mpf("4.5")
X_ANKER = mp.mpf("0.1")
Z_ANKER = mp.mpf("0.2")


def G_achse(achse, x, z):
    return {"n": gnn_f(x), "c": gcc_f(x, z), "q": gqq_f(x)}[achse]


def b_achse(achse, x, z):
    return {"n": b_n_f(x, z), "c": b_c_f(x, z), "q": b_q_f(x, z)}[achse]


def anker_punkt(achse, t):
    if achse == "n":
        return t, Z_ANKER
    if achse == "c":
        return X_ANKER, mp.mpf("0.0")
    return X_ANKER, t


def f_achse(achse, t):
    x, z = anker_punkt(achse, t)
    return mu_f(x, z) * G_achse(achse, x, z)


def balancen(achse, anker, h, mit_drift):
    x0, z0 = anker_punkt(achse, anker)
    x1, z1 = anker_punkt(achse, anker + h)
    li = mu_f(x0, z0) * G_achse(achse, x0, z0) / h ** 2
    lj = mu_f(x1, z1) * G_achse(achse, x1, z1) / h ** 2
    if mit_drift:
        li = li + mu_f(x0, z0) * b_achse(achse, x0, z0) / (2 * h)
        lj = lj - mu_f(x1, z1) * b_achse(achse, x1, z1) / (2 * h)
    return li - lj


def händisch(achse, t, k):
    """Ableitungen von f entlang der Achse, per Hand hergeleitet."""
    if achse == "n":
        f = f_achse("n", t)
        return {1: 1.5 * f, 2: 2.25 * f, 3: mp.mpf("3.375") * f}[k]
    if achse == "c":
        return mp.mpf(0)
    # f = sqrt(2) e^{1.5 x0} g(z) mit g = (1-A z^2)^{-1/2}
    vor = mp.sqrt(2) * mp.e ** (1.5 * X_ANKER)
    u = 1 - A * t * t
    if k == 1:
        g = A * t * u ** mp.mpf("-1.5")
    elif k == 2:
        g = A * u ** mp.mpf("-1.5") + 3 * A * A * t * t * u ** mp.mpf("-2.5")
    else:
        g = (9 * A * A * t * u ** mp.mpf("-2.5")
             + 15 * A ** 3 * t ** 3 * u ** mp.mpf("-3.5"))
    return vor * g


print("Pruefung der Ableitungen (mpmath diff gegen Handformel):", flush=True)
for achse, anker in (("n", X_ANKER), ("c", X_ANKER), ("q", Z_ANKER)):
    for k in (1, 2, 3):
        try:
            d = mp.diff(lambda t: f_achse(achse, t), anker, k)
            art = "diff positional"
        except Exception as fehler:
            d = mp.diff(lambda t: f_achse(achse, t), anker, n=k)
            art = "diff n=Keyword"
        h = händisch(achse, anker, k)
        rel = mp.mpf(0) if h == 0 and d == 0 else abs(d - h) / max(abs(h), mp.mpf(1) / 10 ** 30)
        print("  %s Ordnung %d: %s = %s | Hand = %s | relativ = %s"
              % (achse, k, art, mp.nstr(d, 8), mp.nstr(h, 8), mp.nstr(rel, 3)), flush=True)

print("\nBalance-Defekt an festen Ankern:", flush=True)
for achse, anker in (("n", X_ANKER), ("c", X_ANKER), ("q", Z_ANKER)):
    h1, h2 = mp.mpf("0.08"), mp.mpf("0.04")
    d1, d2 = abs(balancen(achse, anker, h1, True)), abs(balancen(achse, anker, h2, True))
    o1, o2 = abs(balancen(achse, anker, h1, False)), abs(balancen(achse, anker, h2, False))
    if d1 == 0:
        print("  %s: Defekt exakt null (f konstant entlang der Achse)" % achse, flush=True)
        continue
    vm = abs(händisch(achse, anker, 3)) * h1 / 12
    vo = abs(händisch(achse, anker, 1) / h1 + händisch(achse, anker, 2) / 2)
    print("  %s: mit Drift %s -> %s (Verhaeltnis %s), Vorhersage %s, relativ %s"
          % (achse, mp.nstr(d1, 6), mp.nstr(d2, 6), mp.nstr(d2 / d1, 5), mp.nstr(vm, 6),
             mp.nstr(abs(d1 - vm) / vm, 3)), flush=True)
    print("       ohne Drift %s -> %s (Verhaeltnis %s), Vorhersage %s, relativ %s"
          % (mp.nstr(o1, 6), mp.nstr(o2, 6), mp.nstr(o2 / o1, 5), mp.nstr(vo, 6),
             mp.nstr(abs(o1 - vo) / vo, 3)), flush=True)
