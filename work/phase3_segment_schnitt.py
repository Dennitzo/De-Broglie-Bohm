"""Segmentstrom als Schnittfluss mit exakter 1D-Formel, geeicht an bekannten Symbolen.

VERWORFEN (29.11.2026, zu 19.20). Schnittform und schwache Kontinuitaet sind
hier korrekt; die Fuehrung wird aber am Gitterpunkt statt an der Zellgrenze
ausgewertet, ohne Stokes-Bilanz, Eichserie, Heisenbergvergleich und h_phys-
Serie. Vollstaendig ersetzt durch work/phase3_strom_segment.py.

In einer Dimension ist die Segmentverteilung exakt auswertbar: liegt z strikt
zwischen x und y, so ist Int_0^1 delta(z-x-t(y-x)) dt = 1/|y-x|, also

    J(z) = 1/2 Int Int sigma(x,y) sgn(x-y) 1_{(x-z)(y-z)<0} dx dy
         = - Int_{x<z} Int_{y>z} sigma(x,y) dy dx      (Schnittfluss durch z).

Daraus folgt exakt dJ/dz = -Int sigma(z,.) = -d_rho/dtau, weil sigma antisymmetrisch ist.

Eichung:
  g(p) = p            ->  H = -i hbar d/dx  ->  Gruppengeschwindigkeit 1
  g(p) = p^2/(2m)     ->  Gruppengeschwindigkeit hbar k / m
  g(p) = h_phys(p)    ->  Gruppengeswindigkeit h'(hbar k)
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


def Hm(pt, b):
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
Bmax = lo


def bs(vv):
    b = 2 * vv
    for _ in range(200):
        g = D(b)
        if abs(g) < 1e-13:
            break
        b = min(max(b - (d(b) - vv) / g, -0.9999 * Bmax), 0.9999 * Bmax)
    return b


def hphys(vv):
    b = bs(vv)
    return -math.sqrt(P0 * P0 + 2 * Hm(P0, b) / E(b))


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


def kernel(gfun, x, pg, dx, dp):
    g = gfun(pg) * smp((0.013 - np.abs(pg)) / 0.003)
    N = len(x)
    v = (np.arange(-(N - 1), N)) * dx
    G = np.empty(2 * N - 1, complex)
    for i in range(0, 2 * N - 1, 250):
        j = min(2 * N - 1, i + 250)
        G[i:j] = (np.exp(1j * np.outer(v[i:j], pg) / hb) @ g) * dp / (2 * math.pi * hb)
    kk = np.arange(N)
    U = 0.5 * (x[:, None] + x[None, :])
    return smp((2.0 - np.abs(U)) / 0.4) * G[(kk[:, None] - kk[None, :]) + (N - 1)]


def cut_flux(sigma, dx):
    """J_k = -dx^2 * sum_{i<k} sum_{j>k} sigma_ij  (Blocksumme via 2D-Kumulation)."""
    cs = np.cumsum(np.cumsum(sigma, axis=0), axis=1)
    N = sigma.shape[0]
    J = np.zeros(N)
    rows = np.arange(1, N - 1)
    J[1:N - 1] = -(cs[rows - 1, N - 1] - cs[rows - 1, rows]) * dx * dx
    return J


def case(name, gfun, N=801, Np=3201, x0=0.0, sw=0.6, poff=0.002, mstar=1.0):
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    pg = np.linspace(-PM, PM, Np)
    dp = pg[1] - pg[0]
    K = kernel(gfun, x, pg, dx, dp)
    psi = np.exp(-(x - x0) ** 2 / (4 * sw * sw)) * np.exp(1j * poff * (x - x0) / hb)
    psi = psi / math.sqrt(np.sum(np.abs(psi) ** 2) * dx)
    Hpsi = (K @ psi) * dx
    rho = np.abs(psi) ** 2
    sigma = (2.0 / hb) * np.imag(K * np.conj(psi)[:, None] * psi[None, :])
    J = cut_flux(sigma, dx)
    drho = (2.0 / hb) * np.imag(np.conj(psi) * Hpsi)

    lam, V = np.linalg.eigh(K)
    lam = lam * dx
    tau = 2e-3
    Upsi = V @ (np.exp(-1j * tau * lam) * (np.conj(V.T) @ psi))
    rho_t = np.abs(Upsi) ** 2

    i0 = int(np.argmin(np.abs(x - x0)))
    inner = np.abs(x) < 1.5
    strong = np.max(np.abs(np.gradient(J, dx) + drho)[inner])
    phi = smp((2.4 - np.abs(x)) / 0.6)
    weak_lhs = np.sum(J * np.gradient(phi, dx)) * dx
    weak_rhs = np.sum(drho * phi) * dx
    flux_evo = -(np.sum(rho_t[:i0 + 1]) - np.sum(rho[:i0 + 1])) * dx / tau
    v_expect = {"g=p": 1.0,
                "g=p^2/2": poff / mstar,
                "g=h_phys": None}.get(name)
    print(f"{name}: N={N}")
    print(f"   rho(x*)={rho[i0]:.9f}   J(x*)={J[i0]:+.6e}   v=J/rho={J[i0]/rho[i0]:+.6f}"
          + (f"   erwartet {v_expect:+.6f}" if v_expect is not None else ""))
    print(f"   stark max|J'+drho| = {strong:.3e}   schwach |Int J phi'-Int drho phi| = {abs(weak_lhs-weak_rhs):.3e}")
    print(f"   Fluss aus Evolution = {flux_evo:+.6e}   aus Schnitt = {-J[i0]:+.6e}"
          f"   rel Diff = {abs(flux_evo+J[i0])/max(abs(flux_evo),1e-30):.3e}")


case("g=p", lambda p: p.copy())
case("g=p^2/2", lambda p: p * p / 2.0)
case("g=h_phys", lambda p: np.array([hphys(float(q)) for q in p]))
