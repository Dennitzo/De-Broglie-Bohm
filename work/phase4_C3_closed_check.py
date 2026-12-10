# Phase 4, Schritt P-KORR-2: geschlossene Bessel-Form von d/dalpha_c Hbar bei alpha_c = 0
# und damit von C3 = {C_s, Hbar} = -(1/3) d/dalpha_c Hbar.
#
# Behauptung (aus der Dichte des getrimmten Modells, alpha = a0 + a1 sin + ac cos):
#   d/dac Hbar|_{ac=0} = (3 beta / 2) e^{-3 a0} [ 4 P0 Pc * <e^{z s} cos^2> + 8 P1 Pc * <e^{z s} sin cos^2> ]_{z=-3 a1}
#   <e^{z s} cos^2>        = (I0(z) - I2(z))/2
#   <e^{z s} sin cos^2>     = I0(z)/z - 2 I1(z)/z^2      (aus I0''' = I1 - I0/z + 2 I1/z^2)
#   <e^{z s} cos> = <e^{z s} cos sin> = <e^{z s} cos sin^2> = <e^{z s} cos^3> = 0
# Gegentests: (i) Reihenidentitaeten der Momente, (ii) Quadratur beider Momente, (iii) Quadratur der
# analytischen alpha_c-Ableitung der vollen Dichte, (iv) zentrale Differenz von Hbar selbst.
import json
import sympy as sp
from mpmath import mp, mpf, quad, sin as ms, cos as mc, exp as me, besseli as mI
mp.dps = 30
out = {}

th, z = sp.symbols('theta z', real=True)
mean = lambda f: sp.simplify(sp.integrate(f, (th, 0, 2 * sp.pi)) / (2 * sp.pi))

# (i) Momente symbolisch
m_cos2 = mean(sp.exp(z * sp.sin(th)) * sp.cos(th) ** 2)
m_sincos2 = mean(sp.exp(z * sp.sin(th)) * sp.sin(th) * sp.cos(th) ** 2)
out["m_cos2"] = str(m_cos2)
out["m_sincos2"] = str(m_sincos2)
out["m_cos"] = str(mean(sp.exp(z * sp.sin(th)) * sp.cos(th)))
out["m_cos_sin"] = str(mean(sp.exp(z * sp.sin(th)) * sp.cos(th) * sp.sin(th)))
out["m_cos_sin2"] = str(mean(sp.exp(z * sp.sin(th)) * sp.cos(th) * sp.sin(th) ** 2))
out["m_cos3"] = str(mean(sp.exp(z * sp.sin(th)) * sp.cos(th) ** 3))

# Identitaet <e^{z s} sin cos^2> = I0/z - 2 I1/z^2: Reihenvergleich bis O(z^9)
def taylor(w, wmax, scale=1):
    acc = 0
    for n in range(wmax):
        coef = sp.integrate(w * sp.sin(th) ** n, (th, 0, 2 * sp.pi)) / (2 * sp.pi * sp.factorial(n))
        acc = acc + coef * (scale * z) ** n
    return sp.simplify(acc)


lhs = taylor(sp.sin(th) * sp.cos(th) ** 2, 10)
rhs = sp.series(sp.besseli(0, z) / z - 2 * sp.besseli(1, z) / z ** 2, z, 0, 10).removeO()
out["ident_sincos2_series_diff"] = str(sp.simplify(lhs - rhs))
lhs2 = taylor(sp.cos(th) ** 2, 10)
rhs2 = sp.series((sp.besseli(0, z) - sp.besseli(2, z)) / 2, z, 0, 10).removeO()
out["ident_cos2_series_diff"] = str(sp.simplify(lhs2 - rhs2))
dump = None

# numerische Quadratur der beiden Momente bei z = -0.75
num = {}
num["cos2_quad"] = str(quad(lambda t: me(-mpf('0.75') * ms(t)) * mc(t) ** 2, [0, 2 * mp.pi]) / (2 * mp.pi))
num["cos2_bessel"] = str((mI(0, mpf('-0.75')) - mI(2, mpf('-0.75'))) / 2)
num["sincos2_quad"] = str(quad(lambda t: me(-mpf('0.75') * ms(t)) * ms(t) * mc(t) ** 2, [0, 2 * mp.pi]) / (2 * mp.pi))
num["sincos2_bessel"] = str(mI(0, mpf('-0.75')) / mpf('-0.75') - 2 * mI(1, mpf('-0.75')) / mpf('0.5625'))
out["moments_numeric"] = num

# (iii)+(iv) volle alpha_c-Ableitung: Quadratur, geschlossene Form, zentrale Differenz
pv = dict(a0=mpf('0.3'), a1=mpf('0.25'), c=mpf('0.6'), q=mpf('0.4'),
          P0=mpf('-1.1'), P1=mpf('0.2'), Pc=mpf('-0.45'), p0=mpf('0.8'), pq=mpf('-0.35'),
          beta=mpf('1.7'), m=mpf('0.9'))


def Hnum(acv):
    def dens(t):
        A = pv['a0'] + pv['a1'] * ms(t) + acv * mc(t)
        Ap = pv['a1'] * mc(t) - acv * ms(t)
        Pph = pv['P0'] + 2 * pv['P1'] * ms(t) + 2 * pv['Pc'] * mc(t)
        pph = pv['p0'] + 2 * pv['pq'] * ms(t)
        return (pv['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2) \
            - me(A) * Ap ** 2 / (6 * pv['beta']) + me(A) * (pv['q'] * mc(t)) ** 2 / 2 \
            + (pv['m'] ** 2 / 2) * me(3 * A) * (pv['c'] + pv['q'] * ms(t)) ** 2
    return quad(dens, [0, 2 * mp.pi]) / (2 * mp.pi)


def dac_quad(acv):
    def d(t):
        A = pv['a0'] + pv['a1'] * ms(t) + acv * mc(t)
        Ap = pv['a1'] * mc(t) - acv * ms(t)
        Pph = pv['P0'] + 2 * pv['P1'] * ms(t) + 2 * pv['Pc'] * mc(t)
        pph = pv['p0'] + 2 * pv['pq'] * ms(t)
        return (-3 * mc(t) * (pv['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2)
                + (mc(t) / (6 * pv['beta'])) * me(A) * Ap ** 2
                - (me(A) / (3 * pv['beta'])) * Ap * (-ms(t))
                + (mc(t) / 2) * me(A) * (pv['q'] * mc(t)) ** 2
                + (3 * pv['m'] ** 2 / 2) * mc(t) * me(3 * A) * (pv['c'] + pv['q'] * ms(t)) ** 2)
    return quad(d, [0, 2 * mp.pi]) / (2 * mp.pi)


def dac_closed():
    # d/dac Hbar|_{ac=0} = 3 beta e^{-3 a0} Pc [ P0 (I0-I2)(3a1) + 4 P1 ( -I0(3a1)/(3a1) + 2 I1(3a1)/(9 a1^2) ) ]
    a1 = pv['a1']
    A0 = mI(0, 3 * a1)
    A1 = mI(1, 3 * a1)
    A2 = mI(2, 3 * a1)
    return 3 * pv['beta'] * me(-3 * pv['a0']) * pv['Pc'] * (
        pv['P0'] * (A0 - A2) + 4 * pv['P1'] * (-A0 / (3 * a1) + 2 * A1 / (9 * a1 ** 2)))


vals = {}
vals["dac_quad_ac0"] = str(dac_quad(mpf('0')))
vals["dac_closed_ac0"] = str(dac_closed())
h = mpf('1e-5')
vals["dac_fd_ac0"] = str((Hnum(h) - Hnum(-h)) / (2 * h))
h2 = mpf('1e-3')
vals["dac_fd2_ac0"] = str((Hnum(h2) - Hnum(-h2)) / (2 * h2))
vals["C3_quad"] = str(-dac_quad(mpf('0')) / 3)
vals["C3_closed"] = str(-dac_closed() / 3)
vals["rel_quad_vs_closed"] = str(abs(dac_quad(mpf('0')) - dac_closed()) / abs(dac_closed()))
vals["rel_quad_vs_fd"] = str(abs(dac_quad(mpf('0')) - mpf(vals["dac_fd_ac0"])) / abs(dac_closed()))
# Linearitaet in Pc bei ac = 0
lin = {}
for pc in ['0', '-0.45', '0.45', '-0.9']:
    pv['Pc'] = mpf(pc)
    lin["Pc" + pc] = str(dac_quad(mpf('0')))
out["linearity_in_Pc"] = lin
out["values"] = vals
print(json.dumps(out, ensure_ascii=False, indent=1))
