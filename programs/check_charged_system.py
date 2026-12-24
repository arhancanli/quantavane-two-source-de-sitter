#!/usr/bin/env python3
"""Consistency of the charged scalar equations of arXiv:1209.2867 for a general Lovelock polynomial W (degree 1 to 5), exact fractions, K=1.
Given: the coupled equations (67) (from Maxwell) and (68) (from the Lovelock equations) for phi and B, static case, and our symmetric energy form of (72) in
u = T phi/2 and n m v = B - (n eps/A) phi [(69) with sqrt(n(kappa_s-n)) in the DENOMINATOR of zeta], eps = r^n E, A = 2 H:   (w_u u')' = U_g u + U_c v,   (n m w_v v')' = n m U_e v + U_c u.
At random points and random data u, u', v, v' the second derivatives are taken from the energy form and inserted in (67), (68): both must vanish.
The fraction in front of the bracket of (67) is garbled in our text copy. By (57), (59), (65) it must be f/(2rAT); other candidates are tried too and must fail. Controls: a changed coefficient."""
from fractions import Fraction as F
import random, sys
from check_identity_ds import O, mul, inv, add, sc, d, con, power, poly
def background(rng, n):
    while True:
        r0 = F(rng.randint(6, 30), 10); psi0 = F(rng.randint(-15, 15), 10); c = [F(rng.randint(-5, 5), 7), F(1)] + [F(rng.randint(-9, 9), rng.randint(3, 12)) for _ in range(rng.choice((0, 1, 2, 3, 4)))]
        dc = [k * c[k] for k in range(1, len(c))]; W0 = sum(x * psi0 ** k for k, x in enumerate(c)); W1 = sum(x * psi0 ** k for k, x in enumerate(dc)); eps = F(rng.randint(1, 30), rng.randint(3, 9))
        if W1 > 0: break
    Q2 = eps ** 2 / (n * (n - 1)); r = [r0, F(1)] + [F(0)] * (O - 2); ri = inv(r); M = (W0 + Q2 / r0 ** (2 * n)) * r0 ** (n + 1); rhs = add(sc(M, power(ri, n + 1)), sc(-Q2, power(ri, 2 * n))); psi = con(psi0)
    for k in range(1, O): e = add(poly(c, psi), sc(-1, rhs)); psi[k] -= e[k] / W1
    return r, ri, mul(power(r, n - 1), poly(dc, psi)), add(con(1), sc(-1, mul(mul(r, r), psi))), eps, len(c) - 1
def ld(a): return mul(d(a), inv(a))
def test(rng, change=0):
    n = rng.randint(2, 9); r, ri, T, f, eps, deg = background(rng, n); g = F(rng.randint(1, 60), rng.choice((1, 2))) + n; m = g - n
    T1 = d(T); H = add(con(m), sc(F(n, 2), add(mul(r, d(f)), sc(-2, f), con(2))));
    if 0 in (T1[0], H[0], f[0]): return None
    A = sc(2, H); G = mul(T1, inv(mul(mul(H, T), mul(H, T)))); rn = power(ri, n); AT = mul(A, T); HT = mul(H, T)
    fl = mul(f, add(ld(f), ld(T1), sc(-(n - 2), ri), sc(-2, ld(AT)))); fk = mul(f, add(sc(2 * n - 2, ri), sc(2, ld(AT)), sc(-1, ld(f))))
    r2 = mul(r, r); wu = mul(mul(f, r2), G); wv = sc(n * m, mul(mul(f, r2), rn))
    Ug = mul(mul(r2, G), add(sc(g / n, mul(ri, add(sc(2 * m, mul(T1, inv(HT))), sc(-1, ld(T1))))), sc(n * eps ** 2, mul(mul(rn, inv(HT)), fl))))
    Ue = sc(n * m, mul(mul(r2, rn), add(sc(g, mul(mul(ri, ri), add(con(1), sc(2 * eps ** 2, mul(mul(r, rn), inv(HT)))))), sc(n * eps ** 2, mul(mul(rn, inv(HT)), fk)))))
    Uc = sc(m * eps, mul(mul(r2, rn), mul(G, add(sc(-2 * g, ri), sc(n, fl)))))
    if change == 1: Uc = sc(F(101, 100), Uc)
    z = lambda: F(rng.randint(-20, 20), rng.randint(1, 7)); u0, u1, v0, v1 = z(), z(), z(), z()
    u2 = (Ug[0] * u0 + Uc[0] * v0 - d(wu)[0] * u1) / wu[0]; v2 = (Ue[0] * v0 + Uc[0] * u0 - d(wv)[0] * v1) / wv[0]
    u = [u0, u1, u2 / 2] + [F(0)] * (O - 3); v = [v0, v1, v2 / 2] + [F(0)] * (O - 3); phi = sc(2, mul(u, inv(T))); B = add(sc(n * m, v), sc(n * eps, mul(phi, inv(A))))
    p0, p1, p2, B0, B1, B2 = phi[0], phi[1], 2 * phi[2], B[0], B[1], 2 * B[2]; f0, r0, T0, a0 = f[0], r[0], T[0], A[0]; E = eps * rn[0]
    lnt = add(ld(f), ld(T1), sc(-(n - 2), ri), sc(-2, ld(AT)))[0]
    e68 = -f0 ** 2 * p2 + f0 ** 2 * add(sc(2, ld(A)), sc(-2, ri), sc(-1, ld(f)), sc(-1, ld(T1)))[0] * p1 + f0 / (n * r0 ** 2 * T0) * ((2 * ld(AT)[0] - ld(T1)[0]) * (g * r0 * T0 + n * r0 ** 2 * f0 * T1[0]) - n * d(mul(mul(r2, f), T1))[0]) * p0 \
        + (-f0 * 4 * g * eps * rn[0] * ri[0] / (n * T0) + 2 * f0 ** 2 * eps * rn[0] / T0 * lnt) * B0
    br = 4 * n * r0 * E * f0 * B0 - 2 * n * r0 * f0 * T0 * p1 - 2 * (g * T0 + n * r0 * f0 * T1[0]) * p0; ln2 = add(sc(n, ri), ld(T1))[0]
    b67 = -f0 ** 2 * B2 + f0 ** 2 * add(sc(n - 2, ri), sc(-1, ld(f)))[0] * B1 + g * f0 / r0 ** 2 * B0
    cand = {'f/(2rAT)': f0 / (2 * r0 * a0 * T0), 'f/(rAT)': f0 / (r0 * a0 * T0), 'f^2/(2rAT)': f0 ** 2 / (2 * r0 * a0 * T0), 'f^2/(rAT)': f0 ** 2 / (r0 * a0 * T0), 'f/(2AT)': f0 / (2 * a0 * T0), 'f/(AT)': f0 / (a0 * T0), 'f^2/(2AT)': f0 ** 2 / (2 * a0 * T0), 'f^2/(AT)': f0 ** 2 / (a0 * T0)}
    if u0 == 0 or v0 == 0 or r0 == 1 or f0 == 1 or r0 * f0 == 1 or f0 == r0 or 2 in (r0, f0) or F(1, 2) in (r0, f0) or br * ln2 == 0: return None      # there some candidates coincide
    return e68 == 0, {k: b67 + eps * c * ln2 * br == 0 for k, c in cand.items()}, deg
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); a = []; b = []
    while len(a) < 60:
        x = test(rng); a += [x] if x else []
    while len(b) < 20:
        x = test(rng, 1); b += [x] if x else []
    print('(68):', sum(x[0] for x in a), 'of 60, degrees of W', sorted({x[2] for x in a})); s = {k: sum(x[1][k] for x in a) for k in a[0][1]}; print('(67), candidates for the prefactor:', s)
    print('controls: (68)', sum(x[0] for x in b), ' (67)', max(sum(x[1][k] for x in b) for k in s), 'of 20'); assert all(x[0] for x in a) and s['f/(2rAT)'] == 60 and sorted(s.values())[-2] == 0 and sum(x[0] for x in b) == 0
    print('RESULT ALL CHECKS PASSED')
