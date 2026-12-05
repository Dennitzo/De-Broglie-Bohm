"""Gegenprobe: nichtlokaler Strom sigma, Schnittstrom J und Bohmsche Fuehrung.

Rolle: Pruefskript (Identitaets-, Bilanz-, Eich- und Konvergenzkontrolle; keine Simulation, kein Plot).

Konvention (passend zu 19.18 und 19.19). Die Entwicklung in der physikalischen Uhr tau ist
    i*hbar*d_tau psi = h psi,   d.h.   psi(tau) = U(tau/hbar) psi_0,  U(t) = exp(-i t h),
mit dem abgeschnittenen Weyl-Operator aus 19.19,
    (h psi)(x) = Int K(x,y) psi(y) dy,   K(x,y) = chi((x+y)/2) G(x-y),
    G(v) = (1/2 pi hbar) Int g(p) e^{i p v/hbar} dp.
Diese Skalierung ist wesentlich: nur fuer i*hbar*d_tau psi = h psi kommt die Fuehrungsgeschwindigkeit
in der Uhr tau heraus und stimmt mit dx/dtau = partial_p h_phys aus 19.18 ueberein (ohne den Faktor
1/hbar, weil die Wellenzahl k = p/hbar ist: Gruppen- und Heisenberggeschwindigkeit sind partial_p g).

Objekte:
  sigma(x,y) = (2/hbar) Im[ K(x,y) conj(psi(x)) psi(y) ]      paarweise Uebertragung
  J(z)       = - Int_{x<z} Int_{y>z} sigma(x,y) dy dx          Schnittstrom durch z
               (in 1D ist Int_0^1 delta(z - x - t(y-x)) dt = 1/|y-x| fuer z zwischen x und y;
                das ergibt nach Umordnung exakt die Schnittformel)
  v(z)       = J(z)/rho(z)                                     Fuehrung

Geprueft (jeweils mit den im Kopf kommentierten Zahlen):
  (1) Antisymmetrie sigma(x,y) = -sigma(y,x),
  (2) Bilanz  Int sigma(x,y) dy = (2/hbar) Im(conj psi h psi) = d_rho/d_tau,
  (3) diskrete Stokes-Bilanz an den Zellgrenzen:  -sum_{m<=i} drho_m dx = Jb_i  (exakt),
      zusaetzlich direkte Quadrantensumme gegen die kumulierte Formel,
  (4) Massenfluss der unitaeren Entwicklung gegen den Schnittstrom, Konvergenz in tau,
  (5) schwache Kontinuitaet (Testfunktion) und starke Kontinuitaet mit dx-Konvergenz,
  (6) Eichung g=p -> v=1 und g=p^2/2 -> v=p0, mit Fenster- und dx-Abhaengigkeit,
  (7) Heisenberg-/Schwerpunktgeschwindigkeit der Entwicklung gegen Int rho partial_p g,
  (8) physikalischer Fall g=h_phys: v gegen h'_phys(p0) als Serie in hbar und in p0.
"""
import math
import time
import numpy as np

T0 = time.time()


def stamp(msg):
    print(f"[{time.time() - T0:7.2f}s] {msg}", flush=True)


# ---------------------------------------------------------------- Symbol aus 19.18
NT = 2048
th = 2 * np.pi * np.arange(NT) / NT
wq = 1.0 / NT
z2 = np.cos(2 * th)
s1 = np.sin(th)
S2 = np.sin(2 * th)
C1 = np.cos(th)
P0 = math.sqrt(7.0 / 18.0)


def Hm(pt, b):
    al = b * z2 - 0.75 * b * b
    P = pt * (1 + 3 * b * z2) + (4.0 / 3.0) * np.exp(-0.75 * b) * s1
    p = 1 + 2 * (4 * (1.0 / 3.0 + b) * np.exp(-1.5 * b) - 1) * z2
    a = -2 * b * S2
    q = C1 * np.exp(0.75 * b) / 3
    return wq * np.sum(0.5 * np.exp(-3 * al) * (-P * P + p * p)
                       + np.exp(al) * (-a * a / 6 + q * q / 2))


def E(b):
    return wq * np.sum(np.exp(-3 * (b * z2 - 0.75 * b * b)) * (1 + 3 * b * z2) ** 2)


def dfun(b):
    return 4 * (1.0 / 3.0 + b) * math.exp(-1.5 * b) - 4.0 / 3.0 - 1.5 * b


def Dfun(b):
    return math.exp(-1.5 * b) * (2 - 6 * b) - 1.5


lo, hi = 0.0, 0.12
for _ in range(200):
    m = (lo + hi) / 2
    lo, hi = (m, hi) if Dfun(m) > 0 else (lo, m)
Bmax = lo


def bs(vv):
    b = 2 * vv
    for _ in range(200):
        g = Dfun(b)
        if abs(g) < 1e-14:
            break
        b = min(max(b - (dfun(b) - vv) / g, -0.9999 * Bmax), 0.9999 * Bmax)
    return b


def hphys(vv):
    b = bs(vv)
    return -math.sqrt(P0 * P0 + 2 * Hm(P0, b) / E(b))


def hprime(vv, eps=1e-6):
    return (hphys(vv + eps) - hphys(vv - eps)) / (2 * eps)


def ghys(vv, eps=1e-6):
    """Ableitung des abgeschnittenen Symbols: hier identisch zu h'_phys im flachen Fenster."""
    return hprime(vv, eps)


def hg(p):
    return np.array([hphys(float(q)) for q in p])


def hgp(p):
    return np.array([ghys(float(q)) for q in p])


def smp(t):
    """C^infty-Uebergangsfunktion: 0 fuer t<=0, 1 fuer t>=1."""
    t = np.asarray(t, float)
    o = np.zeros_like(t)
    m = (t > 0) & (t < 1)
    u = t[m]
    e = np.exp(-1.0 / u)
    f = np.exp(-1.0 / (1 - u))
    o[m] = e / (e + f)
    o[t >= 1] = 1
    return o


# ---------------------------------------------------------------- Kern und Schnitte
PM = 0.016      # Rand des p-Gitters
P1 = 0.013      # p-Fenster: chi_p = 0 fuer |p| >= P1
PW = 0.003      # Boeschung des p-Fensters (chi_p = 1 fuer |p| <= P1-PW = 0.010)


def build(gfun, N, Np, R0, R1, hb):
    L = 1.6 * R1
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    pg = np.linspace(-PM, PM, Np)
    dp = pg[1] - pg[0]
    g = gfun(pg) * smp((P1 - np.abs(pg)) / PW)
    v = np.arange(-(N - 1), N) * dx
    G = np.empty(2 * N - 1, complex)
    for i in range(0, 2 * N - 1, 250):
        j = min(2 * N - 1, i + 250)
        G[i:j] = (np.exp(1j * np.outer(v[i:j], pg) / hb) @ g) * dp / (2 * math.pi * hb)
    kk = np.arange(N)
    U = 0.5 * (x[:, None] + x[None, :])
    chi = smp((R1 - np.abs(U)) / (R1 - R0))
    K = chi * G[(kk[:, None] - kk[None, :]) + (N - 1)]
    return x, dx, K


def cuts(sigma, dx):
    """Schnittstroeme: Jp[i] am Gitterpunkt x_i, Jb[i] an der Grenze Zelle i / Zelle i+1."""
    N = sigma.shape[0]
    cs = np.cumsum(np.cumsum(sigma, axis=0), axis=1)
    Jp = np.zeros(N)
    Jb = np.zeros(N - 1)
    i = np.arange(1, N - 1)
    Jp[i] = -(cs[i - 1, N - 1] - cs[i - 1, i]) * dx * dx
    j = np.arange(0, N - 1)
    Jb[j] = -(cs[j, N - 1] - cs[j, j]) * dx * dx
    return Jp, Jb


def direct_cut(sigma, x, dx, i):
    """Quadrantensumme {x < x_i} x {y > x_i} ohne kumulierte Buchhaltung."""
    m = (x[:, None] < x[i]) & (x[None, :] > x[i])
    return -np.sum(sigma[m]) * dx * dx


def direct_cut_b(sigma, x, dx, i):
    """Quadrantensumme {x <= x_i} x {y >= x_{i+1}} an der Zellgrenze."""
    m = (x[:, None] <= x[i]) & (x[None, :] >= x[i + 1])
    return -np.sum(sigma[m]) * dx * dx


# ---------------------------------------------------------------- Einzelfall
def case(name, gfun, hb, R0, R1, sw, p0, N=801, Np=3201, x0=0.0,
         vexp=None, taus=(2e-3, 1e-3, 5e-4), gpfun=None, quiet=False):
    x, dx, K = build(gfun, N, Np, R0, R1, hb)
    psi = np.exp(-(x - x0) ** 2 / (4 * sw * sw)) * np.exp(1j * p0 * (x - x0) / hb)
    psi = psi / math.sqrt(np.sum(np.abs(psi) ** 2) * dx)
    rho = np.abs(psi) ** 2
    Hpsi = (K @ psi) * dx
    drho = (2.0 / hb) * np.imag(np.conj(psi) * Hpsi)
    sigma = (2.0 / hb) * np.imag(K * np.conj(psi)[:, None] * psi[None, :])
    Jp, Jb = cuts(sigma, dx)

    i0 = int(np.argmin(np.abs(x - x0)))
    ib = int(np.argmin(np.abs(0.5 * (x[:-1] + x[1:]) - x0)))
    inner = np.abs(x - x0) < 0.55 * R0

    antis = np.max(np.abs(sigma + sigma.T))
    bil = np.max(np.abs(np.sum(sigma, axis=1) * dx - drho))
    # (3) exakte diskrete Stokes-Bilanz an den Zellgrenzen
    left = np.cumsum(drho) * dx
    stok = np.max(np.abs(left[:-1] + Jb)[inner[:-1]])
    dc = max(abs(direct_cut(sigma, x, dx, i) - Jp[i]) for i in (N // 4, N // 3, i0, 2 * N // 3))
    dcb = abs(direct_cut_b(sigma, x, dx, ib) - Jb[ib])

    out = {"name": name, "antis": antis, "bil": bil, "stok": stok, "dc": dc, "dcb": dcb}
    if not quiet:
        print(f"{name}: N={N}, dx={dx:.5f}, hb={hb:.1e}, R=({R0},{R1}), sw={sw}, p0={p0}")
        print(f"   (1) Antisymmetrie   max|sigma+sigma^T|            = {antis:.3e}")
        print(f"   (2) Bilanz          max|Int sigma dy - rho_dot|   = {bil:.3e}")
        print(f"   (3) Stokes (Zellgrenze) max|sum drho dx + Jb|     = {stok:.3e}")
        print(f"       direkte Quadrantensumme vs. kumuliert         = {dc:.3e} / {dcb:.3e}")

    # (4) Massenfluss der unitaeren Entwicklung gegen den Schnittstrom
    lam, V = np.linalg.eigh(K)
    lam = lam * dx
    Vh = np.conj(V.T)
    c0 = np.sum(rho[:ib + 1])
    for tau in taus:
        Up = V @ (np.exp(-1j * (tau / hb) * lam) * (Vh @ psi))
        rt = np.abs(Up) ** 2
        e_fd = np.max(np.abs((rt - rho) / tau - drho)[inner])
        flux = -(np.sum(rt[:ib + 1]) - c0) * dx / tau
        rel = abs(flux - Jb[ib]) / max(abs(Jb[ib]), 1e-300)
        if not quiet:
            print(f"   (4) tau={tau:.1e}: FD-Fehler {e_fd:.3e}  Massenfluss {flux:+.9e}"
                  f"  Schnittstrom {Jb[ib]:+.9e}  rel {rel:.3e}")
        out[f"rel_{tau}"] = rel
        out[f"fd_{tau}"] = e_fd
        if tau == taus[-1]:
            # (7) Schwerpunktgeschwindigkeit der Entwicklung
            xm = float(np.sum(x * rt) * dx)
            xm0 = float(np.sum(x * rho) * dx)
            out["v_cm"] = (xm - xm0) / tau

    strong = float(np.max(np.abs(np.gradient(Jp, dx) + drho)[inner]))
    phi = smp((R0 - 0.4 - np.abs(x - x0)) / 0.6)
    weak = abs(np.sum(Jp * np.gradient(phi, dx)) * dx - np.sum(drho * phi) * dx)
    out["strong"] = strong
    out["weak"] = weak

    v_pt = Jp[i0] / rho[i0]
    v_bn = Jb[ib] / rho[i0]
    out["v_pt"] = v_pt
    out["v_bn"] = v_bn
    if not quiet:
        print(f"   (5) stark max|J'+rho_dot| = {strong:.3e}   schwach |Int J phi' - Int rho_dot phi| = {weak:.3e}")
        txt = f"   (6) rho(x*)={rho[i0]:.9f}  v_punkt={v_pt:+.8f}  v_grenze={v_bn:+.8f}"
        if vexp is not None:
            txt += f"  erwartet {vexp:+.8f}  rel {abs(v_pt - vexp) / abs(vexp):.3e}"
        print(txt)
        if gpfun is not None:
            xg, dxg, Kg = build(gpfun, N, Np, R0, R1, hb)
            # Operatoranwendung ist (Kg psi)_i = sum_j Kg_ij psi_j dx, Erwartungswert zusaetzlich dx
            gp_exp = float(np.real(np.sum(np.conj(psi) * ((Kg @ psi) * dx)) * dx))
            print(f"   (7) <partial_p g> = {gp_exp:+.8f}   Schwerpunkt v_cm = {out['v_cm']:+.8f}"
                  f"   rel {abs(out['v_cm'] - gp_exp) / max(abs(gp_exp), 1e-300):.3e}")
            out["gp_exp"] = gp_exp
    # Gewicchteter Anteil der Impulsdichte ausserhalb des flachen Fensters
    dp_ = hb / (2 * sw)
    out["dp"] = dp_
    out["tail"] = 0.5 * math.erfc((P1 - PW - abs(p0)) / (math.sqrt(2) * dp_))
    if not quiet:
        print(f"       Impulsbreite dp={dp_:.3e}, Anteil ausserhalb des flachen p-Fensters {out['tail']:.2e}")
    return out


def dxcv(name, gfun, hb, R0, R1, sw, p0):
    """dx-Konvergenz der starken Kontinuitaet am Punktstrom."""
    r = []
    for N in (401, 801, 1601):
        o = case(name, gfun, hb, R0, R1, sw, p0, N=N, quiet=True)
        r.append((N, o["strong"], o["antis"], o["stok"], o["v_pt"]))
    print(f"{name}: dx-Konvergenz der starken Kontinuitaet und der Fuehrung")
    prev = None
    for N, s, a, st, v in r:
        q = "" if prev is None else f"  Quotient {prev / s:5.2f}"
        print(f"   N={N:5d}: |J'+rho_dot|={s:.3e}{q}   Antisym {a:.2e}   Stokes {st:.2e}   v={v:+.8f}")
        prev = s
    return r


def diag():
    """Diagnose: Kernnormierung, Matrix- gegen Impulsraum-Erwartung, lokales Symbol.

    Prueft genau die Buchhaltung, die in (7) auffiel. Dieselbe Bauweise des Kerns muss
    (a) in der Zeilensumme sum_j K_ij dx den Wert g(0) liefern,
    (b) an einer ebenen Welle den Symbolwert g(p0) ergeben,
    (c) im Matrix-Erwartungswert mit dem Impulsraum-Integral Int |psi_t|^2 g dp uebereinstimmen.
    """
    hb, N, Np, R0, R1, sw, p0 = 0.005, 801, 3201, 6.0, 7.5, 2.0, 0.002
    x, dx, _ = build(lambda p: p.copy(), N, Np, R0, R1, hb)
    psi = np.exp(-(x - 0.0) ** 2 / (4 * sw * sw)) * np.exp(1j * p0 * x / hb)
    psi = psi / math.sqrt(np.sum(np.abs(psi) ** 2) * dx)
    pg = np.linspace(-PM, PM, Np)
    dp = pg[1] - pg[0]
    win = smp((P1 - np.abs(pg)) / PW)
    dpb = hb / (2 * sw)
    dens = np.exp(-(pg - p0) ** 2 / (2 * dpb * dpb)) / (math.sqrt(2 * math.pi) * dpb)
    dens = dens / (np.sum(dens) * dp)
    psit = (np.exp(-1j * np.outer(pg, x) / hb) @ psi) * dx / math.sqrt(2 * math.pi * hb)
    print(f"diag: hb={hb}, N={N}, dx={dx:.5f}, Np={Np}, dp={dp:.3e}, sw={sw}, p0={p0}")
    print(f"      Norm sum|psi|^2 dx = {np.sum(np.abs(psi) ** 2) * dx:.12f}")
    print(f"      Int dens dp = {np.sum(dens) * dp:.12f}   Int |psi_t|^2 dp = {np.sum(np.abs(psit) ** 2) * dp:.12f}")
    for nm, gf in (("window      ", lambda p: np.ones_like(p)),
                   ("p*window    ", lambda p: p.copy()),
                   ("h*window    ", hg),
                   ("hprime*window", hgp)):
        _, _, Kg = build(gf, N, Np, R0, R1, hb)
        mat = float(np.real(np.sum(np.conj(psi) * ((Kg @ psi) * dx)) * dx))
        row = float(np.real(np.sum(Kg[N // 2, :]) * dx))
        gval = float(gf(np.array([p0]))[0])
        pint = float(np.sum(dens * gf(pg) * win) * dp)
        pint_num = float(np.real(np.sum(np.abs(psit) ** 2 * gf(pg) * win)) * dp)
        print(f"      {nm}: Matrix {mat:+.8f}  Impuls(analyt) {pint:+.8f}  Impuls(num) {pint_num:+.8f}"
              f"  Zeilensumme {row:+.8f}  g(p0)={gval:+.8f}")
    pw = np.exp(1j * p0 * x / hb)
    for nm, gf in (("window      ", lambda p: np.ones_like(p)),
                   ("p*window    ", lambda p: p.copy()),
                   ("hprime*window", hgp)):
        _, _, Kg = build(gf, N, Np, R0, R1, hb)
        loc = (Kg @ pw)[N // 2] * dx / pw[N // 2]
        print(f"      {nm}: ebene Welle (K pw)/pw = {loc.real:+.8f} (imag {loc.imag:+.2e})"
              f"  g(p0)={float(gf(np.array([p0]))[0]):+.8f}")


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "diag":
        diag()
        raise SystemExit(0)
    print("Eichung am oertlichen Grenzfall (breites Fenster, Paket schmal gegen hbar/Paketbreite):")
    case("g=p      ", lambda p: p.copy(), hb=0.005, R0=6.0, R1=7.5, sw=2.0, p0=0.002,
         vexp=1.0, gpfun=lambda p: np.ones_like(p))
    stamp("Eichfall g=p fertig")
    case("g=p      (grosses Fenster)", lambda p: p.copy(), hb=0.005, R0=12.0, R1=15.0,
         N=1801, sw=2.0, p0=0.002, vexp=1.0)
    stamp("Eichfall g=p, grosses Fenster fertig")
    case("g=p^2/2  ", lambda p: p * p / 2.0, hb=0.005, R0=12.0, R1=15.0, N=1801,
         sw=2.0, p0=0.002, vexp=0.002, gpfun=lambda p: p.copy())
    stamp("Eichfall g=p^2/2 fertig")

    print()
    print("dx-Konvergenz:")
    dxcv("g=p      ", lambda p: p.copy(), 0.005, 6.0, 7.5, 2.0, 0.002)
    dxcv("g=p^2/2  ", lambda p: p * p / 2.0, 0.005, 6.0, 7.5, 2.0, 0.002)
    stamp("dx-Konvergenz fertig")

    print()
    print("Physikalischer Fall g=h_phys: Serie in hbar (p-Fenster und x-Fenster wie 19.19).")
    for hb, sw in ((5e-3, 0.6), (2e-3, 0.6), (1e-3, 0.5), (5e-4, 0.5)):
        o = case(f"g=h_phys hb={hb:.0e}", hg, hb=hb, R0=1.6, R1=2.0, sw=sw, p0=0.002,
                 vexp=hprime(0.002), gpfun=hgp)
        print(f"       h'_phys(0,002) = {hprime(0.002):+.8f}   v = {o['v_pt']:+.8f}"
              f"   gleiches Vorzeichen: {(o['v_pt'] < 0) == (hprime(0.002) < 0)}")
        stamp(f"hbar-Serie hb={hb:.0e} fertig")

    print()
    print("Physikalischer Fall: Serie in p0 bei hb=1e-3.")
    for p0 in (0.001, 0.002, 0.004):
        o = case(f"g=h_phys p0={p0:.3f}", hg, hb=1e-3, R0=1.6, R1=2.0, sw=0.5, p0=p0,
                 vexp=hprime(p0), gpfun=hgp)
        print(f"       h'_phys({p0:.3f}) = {hprime(p0):+.8f}   v = {o['v_pt']:+.8f}"
              f"   gleiches Vorzeichen: {(o['v_pt'] < 0) == (hprime(p0) < 0)}")
        stamp(f"p0-Serie {p0:.3f} fertig")
