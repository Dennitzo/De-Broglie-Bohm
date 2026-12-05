"""Gegenprobe zu Kontinuitaet und Zeitschritt-Konvergenz der gefuehrten Gleichung.

Zwei offene Fragen nach der Korrektur des Crank-Nicolson-Vorzeichens in
work/phase10_quantisierung.py:

1. Gilt die Kontinuitaet der gefuehrten Dichte rho = e^{3n}|psi|^2/beta mit dem
   Strom j = rho v, v = G^{nn} hbar d_n xi? Gemessen werden
     a) die EXAKTE diskrete Bindungsstrom-Identitaet des Schemas
        mu_i(|psi_i^+|^2 - |psi_i^-|^2) = -(P_{i,i+1} - P_{i-1,i}),
        P_{i,j} = (dt/2hbar) mu_i H_ij Im(u_j conj(u_i)),  u = psi^+ + psi^-,
        die ohne Phasenschaetzung an jedem Punkt gilt,
     b) der kastenfoermige (integrale) Vergleich d/dt der Masse = -[j],
     c) der Schwerpunktvergleich d<n>/dt = <v>_rho,
     d) das punktuelle Profil mit seiner Dichte, um Knotenstellen zu erkennen.

2. Warum faellt der Max-Abstand zwischen dt und dt/2 nur wie 1,95 statt wie 4?
   Der Operator hat wegen A(n) = hbar^2 beta e^{-3n}/2 ueber dem Gitter eine
   Streuung von fuenf Groessenordnungen; am linken Rand ist A/h^2 = 1,2e7 und
   damit lambda_max dt = 3e4 >> 1. Fuer solche Moden ist der Crank-Nicolson-Faktor
   zwar betragsmaessig 1 (A-Stabilitaet), aber nicht von zweiter Ordnung. Deshalb
   wird der Abstand zusaetzlich im mu-Gewicht und beschraenkt auf den Bereich
   wesentlicher Dichte gemessen.

Die Werte bestimmen die Schwellen der Hauptrechnung; sie sind nicht angepasst,
sondern nachgemessen.
"""

import time

import numpy as np

T0 = time.time()
E = np.exp
hbar_v, beta_n, m_n = 1.0, 1.0, 0.8
B00_v = -9.0 / 8.0
A_f = lambda x: hbar_v ** 2 * beta_n / 2 * E(-3 * x)
Veff_f = lambda x: A_f(x) * B00_v + hbar_v * m_n / 2
mu1_f = lambda x: E(3 * x) / beta_n

Nz = 400
nz_min, nz_max = -2.6, 1.4
hz = (nz_max - nz_min) / (Nz + 1)
grid = np.array([nz_min + hz * (i + 1) for i in range(Nz)])
gewicht, Ai, Vi = mu1_f(grid), A_f(grid), Veff_f(grid)
x_mitte, sig_start, trag_impuls = 0.0, 0.45, 1.5
psi_init = E(-((grid - x_mitte) ** 2) / (2 * sig_start ** 2)) * np.exp(1j * trag_impuls * (grid - x_mitte))

print("A/h^2: links %.3e, mitte %.3e, rechts %.3e" % (Ai[0] / hz ** 2, Ai[Nz // 2] / hz ** 2,
                                                      Ai[-1] / hz ** 2), flush=True)


def schritt(p, dt):
    """Crank-Nicolson zu i hbar psi_t = (A d^2 + V_eff) psi, Vorzeichen korrigiert."""
    lap = np.empty(Nz, dtype=complex)
    lap[1:-1] = (p[:-2] - 2 * p[1:-1] + p[2:]) / hz ** 2
    lap[0] = (-2 * p[0] + p[1]) / hz ** 2
    lap[-1] = (p[-2] - 2 * p[-1]) / hz ** 2
    k = 0.5j * dt / hbar_v
    re = p - k * (Ai * lap + Vi * p)
    diag = 1.0 + k * (-2 * Ai / hz ** 2 + Vi)
    oben = k * Ai[:-1] / hz ** 2
    unten = k * Ai[1:] / hz ** 2
    dd, bb = diag.copy(), re.copy()
    for i in range(1, Nz):
        mm = unten[i - 1] / dd[i - 1]
        dd[i] = dd[i] - mm * oben[i - 1]
        bb[i] = bb[i] - mm * bb[i - 1]
    x = np.empty(Nz, dtype=complex)
    x[-1] = bb[-1] / dd[-1]
    for i in range(Nz - 2, -1, -1):
        x[i] = (bb[i] - oben[i] * x[i + 1]) / dd[i]
    return x


def dichte(p):
    return gewicht * abs(p) ** 2


def geschwindigkeit(p):
    q = np.zeros(Nz, dtype=complex)
    maske = np.zeros(Nz, dtype=bool)
    maske[1:-1] = abs(p[1:-1]) > 1e-14
    q[1:-1] = ((p[2:] - p[:-2]) / (2 * hz)) / np.where(maske[1:-1], p[1:-1], 1.0)
    v = -beta_n * E(-3 * grid) * hbar_v * q.imag
    v[~maske] = 0.0
    return v


# ---------------------------------------------------------------- 1. Kontinuitaet
dt = 1.0e-3
psi = psi_init.copy()
for s in range(300):
    psi = schritt(psi, dt)
p_a, p_b = psi.copy(), schritt(psi, dt)
rho_a, rho_b = dichte(p_a), dichte(p_b)
v_a, v_b = geschwindigkeit(p_a), geschwindigkeit(p_b)
j_a, j_b = rho_a * v_a, rho_b * v_b
print("\n1. Zustand nach 300 Schritten (t = 0.300), Norm = %.10f" % (rho_b.sum() * hz), flush=True)

eps_c = dt / (2.0 * hbar_v)
u = p_b + p_a
P = eps_c * (gewicht[:-1] * Ai[:-1] / hz ** 2) * np.imag(u[1:] * np.conj(u[:-1]))
res = gewicht * (abs(p_b) ** 2 - abs(p_a) ** 2)
div_p = np.zeros(Nz)
div_p[:-1] += P
div_p[1:] -= P
skala_b = np.abs(gewicht * (abs(p_b) ** 2 - abs(p_a) ** 2)).max()
print("   a) Bindungsstrom-Identitaet: max |res - div P| = %.3e, Skala = %.3e, relativ = %.3e"
      % (np.abs(res - div_p).max(), skala_b, np.abs(res - div_p).max() / skala_b), flush=True)


def mittel(wert, rho):
    return float(np.trapezoid(wert * rho, dx=hz) / np.trapezoid(rho, dx=hz))


dn = (mittel(grid, rho_b) - mittel(grid, rho_a)) / dt
vmittel = 0.5 * (mittel(v_a, rho_a) + mittel(v_b, rho_b))
print("   c) Schwerpunkt: d<n>/dt = %+.8f, <v>_rho = %+.8f, relativ = %.3e"
      % (dn, vmittel, abs(dn - vmittel) / max(abs(vmittel), 1e-30)), flush=True)

mitte_rho = grid[int(np.argmax(rho_b))]
print("   Dichtemaximum bei n = %+.4f" % mitte_rho, flush=True)
for breite in (0.2, 0.4, 0.8, 1.2):
    ia = max(int((mitte_rho - breite / 2 - grid[0]) / hz), 1)
    ib = min(int((mitte_rho + breite / 2 - grid[0]) / hz), Nz - 2)
    mas_a = float(np.trapezoid(rho_a[ia:ib + 1], dx=hz))
    mas_b = float(np.trapezoid(rho_b[ia:ib + 1], dx=hz))
    fluss = 0.5 * ((j_b[ib] + j_a[ib]) - (j_b[ia] + j_a[ia]))
    dif = (mas_b - mas_a) / dt + fluss
    print("   b) Kasten Breite %.1f [%+.3f, %+.3f]: dM/dt = %+.6e, -[j] = %+.6e, "
          "Differenz = %+.3e, relativ = %.3e"
          % (breite, grid[ia], grid[ib], (mas_b - mas_a) / dt, -fluss, dif,
             abs(dif) / max(abs(fluss), 1e-30)), flush=True)

dtrho = (rho_b - rho_a) / dt
divj = np.zeros(Nz)
divj[1:-1] = ((j_b[2:] - j_b[:-2]) / (2 * hz) + (j_a[2:] - j_a[:-2]) / (2 * hz)) / 2
resk = dtrho + divj
innen = slice(6, Nz - 6)
skala_k = max(np.abs(dtrho[innen]).max(), np.abs(divj[innen]).max())
anteil = rho_b / rho_b.max()
print("   d) punktuell: relativ max = %.3e" % (np.abs(resk[innen]).max() / skala_k), flush=True)
for grenze in (1e-2, 1e-4, 1e-6):
    gebiet = innen.start + np.where(anteil[innen] > grenze)[0]
    if gebiet.size:
        print("      Dichte > %4.0e (%4d Punkte): max punktueller Rest relativ = %.3e"
              % (grenze, gebiet.size, np.abs(resk[gebiet]).max() / skala_k), flush=True)

# ------------------------------------------------- 2. Zeitschritt-Konvergenzordnung
print("\n2. Zeitschritt-Konvergenz bis T = 0.6", flush=True)
END = 600
loesungen = {}
for teiler in (1, 2, 4, 8, 16):
    dtt = dt / teiler
    q = psi_init.copy()
    for s in range(END * teiler):
        q = schritt(q, dtt)
    loesungen[teiler] = q
    print("   dt/%d = %.2e fertig (%.1f s)" % (teiler, dtt, time.time() - T0), flush=True)

rho_ref = dichte(loesungen[4])
hoch = rho_ref > 1e-6 * rho_ref.max()
hoch[:8] = False
hoch[-8:] = False


def vergleiche(a, b, name):
    dif = abs(a - b)
    gew = float(np.sqrt(np.sum(gewicht * dif ** 2) * hz))
    print("   %-10s max ueberall = %.4e | max im dichten Bereich = %.4e | "
          "mu-L2 = %.4e" % (name, dif.max(), dif[hoch].max(), gew), flush=True)
    return dif.max(), dif[hoch].max(), gew


werte = {}
for a, b in ((1, 2), (2, 4), (4, 8), (8, 16)):
    werte[(a, b)] = vergleiche(loesungen[a], loesungen[b], "dt/%d vs dt/%d" % (a, b))
    orte = np.argsort(-abs(loesungen[a] - loesungen[b]))[:6]
    print("      groesste Abweichung bei n = %s" % ", ".join("%+.3f" % grid[i] for i in orte),
          flush=True)
print("   Ordnungen aufeinanderfolgender Paare:", flush=True)
for k, label in enumerate(("max ueberall", "max dicht", "mu-L2")):
    folge = [np.log(werte[pair][k] / werte[qair][k]) / np.log(2)
             for pair, qair in (((1, 2), (2, 4)), ((2, 4), (4, 8)), ((4, 8), (8, 16)))]
    print("   %-12s %s" % (label, "  ->  ".join("%.3f" % o for o in folge)), flush=True)

print("\nLaufzeit %.1f s" % (time.time() - T0))
