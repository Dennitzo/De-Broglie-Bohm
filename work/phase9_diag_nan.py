"""Kurze Diagnose: woher kommt nan bei A = 0 in D = -(1/3) d_A Hbar_new?"""
import time
import sympy as sp

T0 = time.time()
a0, A, B, c, q = sp.symbols("a0 A B c q", real=True)
P0, P1, Pc, p0, pq = sp.symbols("P0 P1 Pc p0 pq", real=True)
beta, m = sp.symbols("beta m", positive=True)
na0, nc, nq, K0, Pi, k0, kp = sp.symbols("na0 nc nq K0 Pi k0 kp", real=True)

I0, I1, I2 = (sp.besseli(n, 3 * A) for n in (0, 1, 2))
gA = (sp.besseli(0, A) - sp.besseli(2, A)) / 2
kin_geo = (P0 ** 2 * I0 - 4 * P0 * P1 * I1 + 4 * P1 ** 2 * (I0 + I2) / 2
           + 4 * Pc ** 2 * (I0 - I2) / 2)
kin_mat = p0 ** 2 * I0 - 4 * p0 * pq * I1 + 4 * pq ** 2 * (I0 + I2) / 2
pot = c ** 2 * I0 + 2 * c * q * I1 + q ** 2 * (I0 + I2) / 2
Hbar = (beta / 2 * sp.exp(-3 * a0) * (-kin_geo + kin_mat)
        - sp.exp(a0) / (6 * beta) * A ** 2 * gA
        + sp.exp(a0) / (2 * beta) * q ** 2 * gA
        + m ** 2 / (2 * beta) * sp.exp(3 * a0) * pot)

sub_old = {
    a0: na0 - sp.Rational(3, 4) * A ** 2,
    c: nc - sp.Rational(3, 2) * A * q,
    q: nq,
    P0: K0,
    P1: Pi + sp.Rational(3, 2) * (K0 * A + k0 * q),
    p0: k0,
    pq: kp + sp.Rational(3, 2) * A * k0,
    B: 0,
    Pc: 0,
}
ref = {na0: 0, A: 0, nc: 0, nq: 0, K0: 1, k0: 1, kp: 0, beta: 1, m: 0}

H_raw = Hbar.subs(sub_old)
H_simpl = sp.simplify(H_raw)
print("H_raw enthalt Division:", H_raw.has(sp.Pow) and any(
    isinstance(arg, sp.Pow) and arg.exp.could_extract_minus_sign()
    for arg in H_raw.atoms(sp.Pow)), "(%.1f s)" % (time.time() - T0), flush=True)

d_raw = sp.expand(sp.diff(H_raw, A))
d_simpl = sp.simplify(sp.diff(H_simpl, A))
for tag, e in (("roh", d_raw), ("simplify", d_simpl)):
    val = sp.simplify(e.subs(Pi, 0).subs(ref))
    print("%-9s : d_A Hbar bei A=0, Pi=0, ref ->" % tag, val,
          "(%.1f s)" % (time.time() - T0), flush=True)

d2_raw = sp.expand(sp.diff(H_raw, A, 2))
d2_simpl = sp.simplify(sp.diff(H_simpl, A, 2))
for tag, e in (("roh", d2_raw), ("simplify", d2_simpl)):
    val = sp.simplify(e.subs(Pi, 0).subs(ref))
    print("%-9s : d_A^2 Hbar bei A=0, Pi=0, ref ->" % tag, val,
          "(%.1f s)" % (time.time() - T0), flush=True)

# Zeigt die problematische Struktur:
simpl_subs = sp.simplify(sp.diff(H_simpl, A).subs(Pi, 0))
bad = [x for x in simpl_subs.atoms(sp.Pow) if x.base.has(sp.Symbol("A"))]
print("Potenzen im simplify-Zweig:", {str(b) for b in bad}, flush=True)
print("Brueche:", {str(x) for x in sp.fraction(sp.together(simpl_subs))[1:]}, flush=True)
