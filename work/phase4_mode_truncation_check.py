# Phase 4, Schritt T: Modetrimmung des konformen Regulators.
# Konfiguration: alpha(x)=a0+a1*sin(th), phi(x)=c+q*sin(th), th=kx, k=1, V=2pi normiert (Mittel ueber th).
# Impulse: P(th)=P0+Ps*sin+Pc*cos, p(th)=p0+p1*sin (Dualbasis {1,sin}).
# (T1) Galerkin-Impulsconstraint: Residual r=(1/3)P'-p*phi' getestet gegen 1 und sin -> exakte Koeffizientenaussagen.
# (T2) Bessel-Integrale: Mittel von e^{z sin}, e^{z sin} sin^2, e^{z sin} sin gegen 2pi-Quadratur.
# (T3) homogener Anschluss: a1=q=0 -> kinetische quadratische Form in (P0,p0) == §9.2 n=1+Skalarmode.
import json
import sympy as sp

out = {}
th = sp.symbols('theta', real=True)
a0, a1, c, q = sp.symbols('alpha0 alpha1 c q', real=True)
P0, Ps, Pc, p0, p1 = sp.symbols('P0 Ps Pc p0 p1', real=True)
be = sp.symbols('beta', positive=True)

alpha = a0 + a1*sp.sin(th)
phidf = q*sp.cos(th)          # phi' mit k=1
Pr = (P0 + Ps*sp.sin(th) + Pc*sp.cos(th))
res = sp.Rational(1,3)*sp.diff(Pr, th) - (p0 + p1*sp.sin(th))*phidf

# T1: Koeffizienten des Residuals nach Fourier (Testfunktionen 1, sin, cos)
def fcoef(expr, f):
    return sp.simplify(sp.integrate(expr*f, (th, 0, 2*sp.pi))/(2*sp.pi if f != 1 else 2*sp.pi))
t1 = {
    "const": sp.simplify(sp.integrate(res, (th, 0, 2*sp.pi))/(2*sp.pi)),
    "sin": sp.simplify(sp.integrate(res*sp.sin(th), (th, 0, 2*sp.pi))/sp.pi),
    "cos": sp.simplify(sp.integrate(res*sp.cos(th), (th, 0, 2*sp.pi))/sp.pi),
}
out["T1_weak_momentum_constraint"] = {k: str(v) for k, v in t1.items()}

# T2: Bessel-Identitaeten (Mittelwerte)
z = sp.symbols('z', real=True)
t2 = {
    "mean_e_zsin_minus_I0": sp.simplify(sp.integrate(sp.exp(z*sp.sin(th)), (th, 0, 2*sp.pi))/(2*sp.pi) - sp.besseli(0, z)),
    "mean_e_zsin_sin2": sp.simplify(sp.integrate(sp.exp(z*sp.sin(th))*sp.sin(th)**2, (th, 0, 2*sp.pi))/(2*sp.pi)
                                   - sp.besseli(1, z)/z),
    "mean_e_zsin_sin": sp.simplify(sp.integrate(sp.exp(z*sp.sin(th))*sp.sin(th), (th, 0, 2*sp.pi))/(2*sp.pi) - sp.besseli(1, z)),
    "mean_e_minus3asin_sin2": sp.simplify(sp.integrate(sp.exp(-3*z*sp.sin(th))*sp.sin(th)**2, (th, 0, 2*sp.pi))/(2*sp.pi)
                                          - sp.besseli(1, 3*z)/(3*z)),
}
out["T2_bessel"] = {k: str(v) for k, v in t2.items()}

# numerische Quadratur-Kontrolle der T2-Identitaeten
from mpmath import mp, mpf, quad, sin as msin, exp as mexp, besseli as mI
mp.dps = 40
def nummean(f):
    return quad(lambda t: f(t), [0, 2*mp.pi])/(2*mp.pi)
zvals = [mpf('0.7'), mpf('-0.4'), mpf('1.1')]
t2n = []
for zv in zvals:
    e1 = nummean(lambda t: mexp(zv*msin(t))) - mI(0, zv)
    e2 = nummean(lambda t: mexp(zv*msin(t))*msin(t)) - mI(1, zv)
    e3 = nummean(lambda t: mexp(-3*zv*msin(t))*(msin(t)**2)) - mI(1, 3*zv)/(3*zv)
    t2n.append([str(e1), str(e2), str(e3)])
out["T2_numeric_residuals"] = t2n

# T3: homogener Anschluss a1=q=0: kinetische Mittel
# <e^{-3alpha}P^2> bei Pc=Ps=... allgemein:
kin = sp.integrate(sp.exp(-3*alpha)*Pr**2, (th, 0, 2*sp.pi))/(2*sp.pi)
kinh = sp.simplify(kin.subs({a1: 0}))
out["T3_homogeneous_kinetic"] = str(kinh)
# Erwartung: -(beta/2)*e^{-3a0}*(P^2) Terme mit P=P0+Ps sin+Pc cos: nur P0-Anteil plus Ps,Pc-Beitraege:
out["T3_homogeneous_kinetic_expanded"] = str(sp.expand(kinh))

print(json.dumps(out, ensure_ascii=False, indent=1))
