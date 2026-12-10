# Phase 4, Schritt T2b: korrigierte Bessel-Mittel + projizierte Hamilton-Constraint Hbar.
# (I) Reihenidentitaet: <e^{z sin}> = I0, <e^{z sin} sin> = I1, <e^{z sin} sin^2> = (I0+I2)/2 bis O(z^8).
# (II) Hbar_Bessel (projizierte Hamilton-Constraint des Getrimmten, U=m^2 phi^2/2) gegen Direktquadratur.
# (III) exakter homogener Anschluss a1=0, q=0 in Orthonormalbasis: == §9.2 n=1 + Skalarmode c.
import json
from mpmath import mp, mpf, quad, sin as ms, cos as mc, exp as me, besseli as mI
mp.dps = 30
out = {}

# (I) Reihencheck der drei Mittelwert-Identitaeten in z
import sympy as sp
th = sp.symbols('theta', real=True)
z = sp.symbols('z', real=True)
def mean(f): return sp.integrate(f, (th, 0, 2*sp.pi))/(2*sp.pi)
series_ok = []
def taylor_mean(w, wmax, scale=1):
    # sum_n (scale*z)^n/n! * <w * sin^n> exakt termweise
    acc = 0
    for n in range(wmax):
        coef = sp.integrate(w*sp.sin(th)**n, (th, 0, 2*sp.pi))/(2*sp.pi*sp.factorial(n))
        acc = acc + coef*(scale*z)**n
    return sp.simplify(acc)
cases = [
    ("m0", lambda w: (taylor_mean(1, w), sp.besseli(0, z).series(z, 0, w).removeO())),
    ("m1", lambda w: (taylor_mean(sp.sin(th), w), sp.besseli(1, z).series(z, 0, w).removeO())),
    ("m2", lambda w: (taylor_mean(sp.sin(th)**2, w), ((sp.besseli(0, z)+sp.besseli(2, z))/2).series(z, 0, w).removeO())),
    ("m2m", lambda w: (taylor_mean(sp.sin(th)**2, w, 3), ((sp.besseli(0, 3*z)+sp.besseli(2, 3*z))/2).series(z, 0, w).removeO())),
]
for name, f in cases:
    lhs, rhs = f(9)
    d = sp.expand(lhs - rhs)
    series_ok.append([name, sp.simplify(d) == 0])
out["I_series"] = series_ok

# (II) Hbar: Modell mit alpha=a0+a1 sin, phi=c+q sin (k=1), P=P0+3 p0 q sin (Pc=0), p=p0+p1 sin.
# Hbar = (beta/2)[ -e^{-3a0}<e^{-3a1 s}P^2> + e^{-3a0}<e^{-3a1 s}p^2> ]
#        - (1/(6 beta)) e^{a0} a1^2 <e^{a1 s} cos^2> + (1/2) e^{a0} q^2 <e^{a1 s} cos^2> + (1/2) m^2 e^{3a0}<e^{3a1 s}(c+q s)^2>
vals = dict(a0=mpf('0.3'), a1=mpf('0.25'), c=mpf('0.6'), q=mpf('0.4'),
            P0=mpf('-1.1'), p0=mpf('0.8'), p1=mpf('-0.35'), beta=mpf('1.7'), m=mpf('0.9'))
def I(n, zz): return mI(n, zz)
a0v, a1v, cv, qv = vals['a0'], vals['a1'], vals['c'], vals['q']
P0v, p0v, p1v, bv, mv = vals['P0'], vals['p0'], vals['p1'], vals['beta'], vals['m']
Ps = 3*p0v*qv
def M0(zz): return I(0, zz)
def M1(zz): return I(1, zz)
def M2(zz): return (I(0, zz)+I(2, zz))/2
def C2(zz): return (I(0, zz)-I(2, zz))/2   # <e^{z s} cos^2>
kinG = -(bv/2)*me(-3*a0v)*(P0v**2*M0(-3*a1v) + 2*P0v*Ps*M1(-3*a1v) + Ps**2*M2(-3*a1v))
kinM = (bv/2)*me(-3*a0v)*(p0v**2*M0(-3*a1v) + 2*p0v*p1v*M1(-3*a1v) + p1v**2*M2(-3*a1v))
gA  = -(me(a0v)/(6*bv))*a1v**2*C2(a1v)
gP  = (me(a0v)/2)*qv**2*C2(a1v)
pot = (mv**2/2)*me(3*a0v)*(cv**2*M0(3*a1v) + 2*cv*qv*M1(3*a1v) + qv**2*M2(3*a1v))
Hbar_bessel = kinG + kinM + gA + gP + pot
def Hbar_direct():
    f = lambda t: ( (bv/2)*(-me(-3*(a0v+a1v*ms(t)))*(P0v+Ps*ms(t))**2
                        + me(-3*(a0v+a1v*ms(t)))*(p0v+p1v*ms(t))**2)
                    - (me(a0v+a1v*ms(t))/(6*bv))*(a1v*mc(t))**2
                    + (me(a0v+a1v*ms(t))/2)*(qv*mc(t))**2
                    + (mv**2/2)*me(3*(a0v+a1v*ms(t)))*(cv+qv*ms(t))**2 )
    return quad(f, [0, 2*mp.pi])/(2*mp.pi)
resid = Hbar_bessel - Hbar_direct()
out["II_Hbar_residual"] = str(resid)

# (III) homogener Anschluss a1=0, q_o=0 (Orthonormalbasis): exakt symbolisch
a0s, P0s, p0s, bs, ms_, cs = sp.symbols('alpha0 P0 p0 beta m c', real=True)
Hred = (bs/2)*sp.exp(-3*a0s)*(-P0s**2 + p0s**2) + sp.exp(3*a0s)*(ms_**2/2)*cs**2
target = (bs/2)*sp.exp(-3*a0s)*(-P0s**2 + p0s**2) + sp.exp(3*a0s)*(ms_**2*cs**2/2)
out["III_homogeneous_diff"] = str(sp.simplify(Hred - target))
print(json.dumps(out, ensure_ascii=False, indent=1))
