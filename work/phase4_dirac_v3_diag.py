# Diagnose: Paritaet der alpha_c-Ableitung der projizierten Hamilton-Constraint.
# Frage: Ist d/dalpha_c <H>|_{alpha_c=0} = 0 (termweise Paritaetsargument) oder nicht?
# Routen: (A) termweise Quadratur der analytischen Ableitung, (B) zentrale Differenz der Direktquadratur.
import json
from mpmath import mp, mpf, quad, sin as ms, cos as mc, exp as me
mp.dps = 30
out = {}

p_ = dict(a0=mpf('0.3'), a1=mpf('0.25'), ac=mpf('0'), c=mpf('0.6'), q=mpf('0.4'),
          P0=mpf('-1.1'), P1=mpf('0.2'), Pc=mpf('-0.45'), p0=mpf('0.8'), pq=mpf('-0.35'),
          beta=mpf('1.7'), m=mpf('0.9'))
twopi = 2 * mp.pi
mean = lambda f: quad(f, [0, twopi]) / twopi


def parts(t, acv):
    A = p_['a0'] + p_['a1'] * ms(t) + acv * mc(t)
    Ap = p_['a1'] * mc(t) - acv * ms(t)
    Pph = p_['P0'] + 2 * p_['P1'] * ms(t) + 2 * p_['Pc'] * mc(t)
    pph = p_['p0'] + 2 * p_['pq'] * ms(t)
    # d/dac des Integrands, aufgeteilt in die funf Dichteterme
    dG = -3 * mc(t) * (p_['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2)          # e^{-3a} kin
    dGA = (mc(t) / (6 * p_['beta'])) * me(A) * Ap ** 2 - (me(A) / (3 * p_['beta'])) * Ap * (-ms(t))  # (a')^2/(6 beta)
    dGP = (mc(t) / 2) * me(A) * (p_['q'] * mc(t)) ** 2                                  # (phi')^2/2
    dV = (3 * p_['m'] ** 2 / 2) * mc(t) * me(3 * A) * (p_['c'] + p_['q'] * ms(t)) ** 2  # Potential
    return dG, dGA, dGP, dV


row = {}
for name, k in [("kin", 0), ("gradA", 1), ("gradPhi", 2), ("pot", 3)]:
    row[name] = str(mean(lambda t: parts(t, p_['ac'])[k]))
row["sum"] = str(sum(mean(lambda t: parts(t, p_['ac'])[k]) for k in range(4)))
out["A_terms_ac0"] = row

# Termweise nach Fourier-Typen aufgespalten (Paritaetscheck)
sub = {}
f_ = p_['a1']
sub["mean_e_zsin_cos"] = str(mean(lambda t: me(f_ * ms(t)) * mc(t)))
sub["mean_e_zsin_sin_cos"] = str(mean(lambda t: me(f_ * ms(t)) * ms(t) * mc(t)))
sub["mean_e_zsin_cos_sin2"] = str(mean(lambda t: me(f_ * ms(t)) * mc(t) * ms(t) ** 2))
sub["mean_e_zsin_cos3"] = str(mean(lambda t: me(f_ * ms(t)) * mc(t) ** 3))
out["A_parity_moments"] = sub


def Hnum(acv):
    def dens(t):
        A = p_['a0'] + p_['a1'] * ms(t) + acv * mc(t)
        Ap = p_['a1'] * mc(t) - acv * ms(t)
        Pph = p_['P0'] + 2 * p_['P1'] * ms(t) + 2 * p_['Pc'] * mc(t)
        pph = p_['p0'] + 2 * p_['pq'] * ms(t)
        return (p_['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2) \
            - me(A) * Ap ** 2 / (6 * p_['beta']) + me(A) * (p_['q'] * mc(t)) ** 2 / 2 \
            + (p_['m'] ** 2 / 2) * me(3 * A) * (p_['c'] + p_['q'] * ms(t)) ** 2
    return mean(dens)


for e in ['1e-2', '1e-3', '1e-4']:
    ee = mpf(e)
    out["B_fd_ac_" + e] = str((Hnum(ee) - Hnum(-ee)) / (2 * ee))
out["H_ac0"] = str(Hnum(mpf('0')))
out["H_ac_p1e-3"] = str(Hnum(mpf('1e-3')))
out["H_ac_m1e-3"] = str(Hnum(mpf('-1e-3')))

# mpmath quad mit Intervallaufteilung (funf Teilintervalle) gegen Standard-quad
def Hsplit(acv):
    def dens(t):
        A = p_['a0'] + p_['a1'] * ms(t) + acv * mc(t)
        Ap = p_['a1'] * mc(t) - acv * ms(t)
        Pph = p_['P0'] + 2 * p_['P1'] * ms(t) + 2 * p_['Pc'] * mc(t)
        pph = p_['p0'] + 2 * p_['pq'] * ms(t)
        return (p_['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2) \
            - me(A) * Ap ** 2 / (6 * p_['beta']) + me(A) * (p_['q'] * mc(t)) ** 2 / 2 \
            + (p_['m'] ** 2 / 2) * me(3 * A) * (p_['c'] + p_['q'] * ms(t)) ** 2
    step = twopi / 5
    return sum(quad(dens, [k * step, (k + 1) * step]) for k in range(5)) / twopi


out["Hsplit_ac0"] = str(Hsplit(mpf('0')))
out["B_fd_split"] = str((Hsplit(mpf('1e-3')) - Hsplit(mpf('-1e-3'))) / (2 * mpf('1e-3')))


# (C) Proportionalitaet der alpha_c-Ableitung zu Pc bei ac = 0 (C_s-Flaehe: Pc = 0)
def parts2(t, acv, Pcv):
    A = p_['a0'] + p_['a1'] * ms(t) + acv * mc(t)
    Pph = p_['P0'] + 2 * p_['P1'] * ms(t) + 2 * Pcv * mc(t)
    pph = p_['p0'] + 2 * p_['pq'] * ms(t)
    return -3 * mc(t) * (p_['beta'] / 2) * me(-3 * A) * (-Pph ** 2 + pph ** 2)


rows = {}
for pv in ['0', '-0.45', '0.45', '-0.9', '0.9']:
    rows["Pc_" + pv] = str(mean(lambda t: parts2(t, mpf('0'), mpf(pv))))
out["C_dalpha_c_at_ac0_vs_Pc"] = rows
out["C_prop_ratio_045_vs_09"] = str(mpf('0.9') / mpf('0.45')
                                    * mpf(rows["Pc_-0.45"]) / mpf(rows["Pc_-0.9"]))
print(json.dumps(out, ensure_ascii=False, indent=1))
