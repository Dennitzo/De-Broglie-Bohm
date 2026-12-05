"""Numerische Gegenprobe zum nichtlokalen Strom sigma, zum Segmentstrom J und
zur Bohmschen Fuehrung des abgeschnittenen Operators aus 19.19.

Rolle: Pruefskript (Identitaetskontrolle, keine Simulation, kein Plot).

VERWORFEN (29.11.2026, zu 19.20). Zwei führende Fehler dieses Frühlaufs:
(1) Die Entwicklung hiess exp(-1j*tau*lam) statt exp(-1j*tau*lam/hbar); der
    Massenfluss wurde dadurch auf der falschen Uhr gebildet und erzeugte den
    Scheinwiderspruch zwischen Entwicklungsfluss und Schnittstrom.
(2) J wurde per Segmentdeposition auf Gitterpunkte verteilt; die punktweise
    Variante ist an der Gitterstelle schlecht konditioniert (siehe 19.20,
    Gueltigkeitsgrenzen). Massgeblich ist work/phase3_strom_segment.py mit
    Zellgrenzen-Schreibweise. Die Datei bleibt als Protokoll des Pruefwegs.

Objekte:
  sigma(x,y) = (2/hbar) Im[ K(x,y) conj(psi(x)) psi(y) ]      (paarweise Uebertragung)
  J(z)       = 1/2 Int Int sigma(x,y) (x-y) Int_0^1 delta(z-x-t(y-x)) dt dx dy
               (Segmentstrom entlang der Verbindungsstrecke von x nach y)
  v(x)       = J(x)/rho(x)                                    (Fuehrung)

Geprueft werden:
 (1) Antisymmetrie sigma(x,y) = -sigma(y,x),
 (2) Bilanzpunktidentitaet  Int sigma(x,y) dy = (2/hbar) Im(conj(psi) Hpsi)(x)
     und deren Uebereinstimmung mit der Zeitableitung der Dichte,
 (3) schwache Kontinuitaet in drei unabhaengigen Formen:
       (a) (Int phi rho_tau - Int phi rho_0)/tau,
       (b) 1/2 Int Int sigma (phi(y)-phi(x)) dx dy,
       (c) -Int J grad phi,
 (4) Vorzeichenorientierung: Fluss durch eine Schnittstelle,
 (5) Anfangstangente der Fuehrung und Aequivarianz (Quantentransport).
"""
import math
import numpy as np

NT = 2048
th = 2 * np.pi * np.arange(NT) / NT
w = 1 / NT
z2 = np.cos(2 * th)
s1 = np.sin(th)
S2 = np.sin(2 * th)
C1 = np.cos(th)
P0 = math.sqrt(7 / 18.)


def H(pt, b):
    al = b * z2 - 0.75 * b * b
    P = pt * (1 + 3 * b * z2) + (4 / 3) * np.exp(-0.75 * b) * s1
    p = 1 + 2 * (4 * (1 / 3 + b) * np.exp(-1.5 * b) - 1) * z2
    a = -2 * b * S2
    q = C1 * np.exp(0.75 * b) / 3
    return w * np.sum(0.5 * np.exp(-3 * al) * (-P * P + p * p)
                     + np.exp(al) * (-a * a / 6 + q * q / 2))


def E(b):
    return w * np.sum(np.exp(-3 * (b * z2 - 0.75 * b * b)) * (1 + 3 * b * z2) ** 2)


def d(b):
    return 4 * (1 / 3 + b) * math.exp(-1.5 * b) - 4 / 3 - 1.5 * b


def D(b):
    return math.exp(-1.5 * b) * (2 - 6 * b) - 1.5


lo, hi = 0.0, 0.12
for _ in range(200):
    m = (lo + hi) / 2
    lo, hi = (m, hi) if D(m) > 0 else (lo, m)
B = lo


def bs(vv):
    b = 2 * vv
    for _ in range(200):
        g = D(b)
        if abs(g) < 1e-13:
            break
        b = min(max(b - (d(b) - vv) / g, -0.9999 * B), 0.9999 * B)
    return b


def h(vv):
    b = bs(vv)
    return -math.sqrt(P0 * P0 + 2 * H(P0, b) / E(b))


def smp(t):
    t = np.asarray(t, float)
    o = np.zeros_like(t)
    m = (t > 0) & (t < 1)
    u = t[m]
    e = np.exp(-1 / u)
    f = np.exp(-1 / (1 - u))
    o[m] = e / (e + f)
    o[t >= 1] = 1
    return o


hb = 0.005
L = 9.0
PM = 0.016


def build(N, Np):
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    ch = smp((2.0 - np.abs(x)) / 0.4)
    pg = np.linspace(-PM, PM, Np)
    dp = pg[1] - pg[0]
    g = np.array([h(float(q)) for q in pg]) * smp((0.013 - np.abs(pg)) / 0.003)
    v = (np.arange(-(N - 1), N)) * dx
    G = np.empty(2 * N - 1, complex)
    for i in range(0, 2 * N - 1, 250):
        j = min(2 * N - 1, i + 250)
        G[i:j] = (np.exp(1j * np.outer(v[i:j], pg) / hb) @ g) * dp / (2 * math.pi * hb)
    kk = np.arange(N)
    U = 0.5 * (x[:, None] + x[None, :])
    K = smp((2.0 - np.abs(U)) / 0.4) * G[(kk[:, None] - kk[None, :]) + (N - 1)]
    return x, dx, ch, K


def gauss(x, x0, s, poff):
    psi = np.exp(-(x - x0) ** 2 / (4.0 * s * s)) * np.exp(1j * poff * (x - x0) / hb)
    return psi / math.sqrt(np.sum(np.abs(psi) ** 2) * (x[1] - x[0]))


def segment_current(x, sigma, nt=16):
    """J(z) = 1/2 sum sum sigma_ij (x_i - x_j) Int_0^1 delta(z - x_i - t(x_j-x_i)) dt."""
    N = len(x)
    dx = x[1] - x[0]
    J = np.zeros(N)
    X = x[:, None]
    Y = x[None, :]
    diff = X - Y
    wgt = 0.5 * sigma * diff
    dt = 1.0 / nt
    for k in range(nt):
        t = (k + 0.5) * dt
        pos = x[:, None] + t * (x[None, :] - x[:, None])
        val = wgt * dt
        idx = np.floor((pos + L) / dx).astype(np.int64)
        frac = (pos + L) / dx - idx
        m = (idx >= 0) & (idx < N - 1)
        ii = idx[m]
        ff = frac[m]
        vv = val[m]
        np.add.at(J, ii, vv * (1.0 - ff))
        np.add.at(J, ii + 1, vv * ff)
    return J


def run(N, Np, label):
    x, dx, ch, K = build(N, Np)
    psi = gauss(x, 0.0, 0.6, 0.002)
    Hpsi = (K @ psi) * dx
    rho = np.abs(psi) ** 2
    sig = (2.0 / hb) * np.imag(K * np.conj(psi)[:, None] * psi[None, :])

    antis = np.max(np.abs(sig + sig.T))
    bil = np.abs(np.sum(sig, axis=1) * dx - (2.0 / hb) * np.imag(np.conj(psi) * Hpsi))
    bil_rel = np.max(bil) / max(np.max((2.0 / hb) * np.abs(np.imag(np.conj(psi) * Hpsi))), 1e-30)

    lam, V = np.linalg.eigh(K)
    lam = lam * dx
    tau = 2e-3
    Upsi = V @ (np.exp(-1j * tau * lam) * (np.conj(V.T) @ psi))
    rho_t = np.abs(Upsi) ** 2

    phi = smp((2.2 - np.abs(x)) / 0.6)
    A = (np.sum(phi * rho_t) - np.sum(phi * rho)) * dx / tau
    Bw = 0.5 * np.sum(sig * (phi[None, :] - phi[:, None])) * dx * dx
    J = segment_current(x, sig)
    dphi = np.gradient(phi, dx)
    C = -np.sum(J * dphi) * dx

    xstar = 0.0
    i_star = int(np.argmin(np.abs(x - xstar)))
    v_bohm = J[i_star] / rho[i_star]
    mass_left = np.cumsum(rho) * dx
    dtau_mass = -(np.sum(rho_t[:i_star + 1]) - np.sum(rho[:i_star + 1])) * dx / tau

    print(f"[{label}] N={N} dx={dx:.5f}")
    print(f"  (1) Antisymmetrie max|sigma+sigma^T| = {antis:.3e}")
    print(f"  (2) Bilanz max|Int sigma dy - (2/hb)Im(psi* H psi)| = {np.max(bil):.3e} (rel {bil_rel:.3e})")
    print(f"  (3a) schwach (phi,rho_tau)/tau = {A:.9f}")
    print(f"  (3b) Paarform 1/2 IntInt sigma(phi(y)-phi(x)) = {Bw:.9f}  rel Diff zu 3a = {abs(A-Bw)/abs(A):.3e}")
    print(f"  (3c) Segmentform -Int J grad phi = {C:.9f}  rel Diff zu 3a = {abs(A-C)/abs(A):.3e}")
    print(f"  (4) Dichte bei x*=0: rho={rho[i_star]:.9f}, J(x*)={J[i_star]:.6e}, v=J/rho={v_bohm:.6e}")
    print(f"  (4) Massenstrom links von x* aus Evolution = {dtau_mass:.6e}, aus J = {-J[i_star]:.6e}")
    return v_bohm, rho[i_star], abs(A - C) / abs(A)


for N, Np in [(301, 1201), (601, 2401)]:
    run(N, Np, "Gitter")
