#!/usr/bin/env python3
"""Theorem 9 (ii), exact fractions (here also for K=0, -1). 1. General S-deformation: for an arbitrary function s(r), theta = 2 gamma tau X/(n N), N = H Z + 2 tau X f, Z = r f' + s:
   V + f S' - S^2 = (f/r^2) (2 gamma tau X H/n) [ J H Z^2/(2X) - s^2 - d s - f (r s' + tau X s/H) ] / N^2,  S = f (ln h)' + f theta/r.
2. The polynomial in Section 5 (c), r(J-2X/H)' = G/tau^3: exact signs at sample points of 0 <= t <= min(t*, (n+1)/2) and on the whole range.
3. The polynomial behind t_c at a double horizon."""
from fractions import Fraction as F
import random, sys
from check_identity_ds import O, mul, inv, add, sc, d, con, background
def general(rng, change=0):
    n = rng.randint(2, 11); K = rng.choice((1, 0, -1)); r, mu, T, f, order = background(rng, n, K)
    gam = F(rng.randint(1, 80), rng.choice((1, 2, 3))) + max(n * K, 0); m = gam - n * K; c = F(n * (n + 1), 2) * mu
    T1 = d(T); T2 = d(T1); ri = inv(r); X = sc(c, inv(T)); H = add(con(m), X)
    if T1[0] == 0 or H[0] == 0 or m == 0 or f[0] == 0: return None
    tau = mul(r, mul(T1, inv(T))); s = [F(rng.randint(-20, 20), rng.randint(1, 9)) for _ in range(O)]; Z = add(mul(r, d(f)), s)
    N = add(mul(H, Z), sc(2, mul(tau, mul(X, f))))
    if N[0] == 0 or X[0] == 0: return None
    lN = add(mul(d(H), inv(H)), sc(-1, ri), sc(F(-1, 2), mul(T2, inv(T1)))); lT = mul(T1, inv(T)); ff = mul(f, f)
    V = add(sc(2 * gam / n, mul(mul(f, ri), add(ri, lN, lT))), sc(-1, mul(f, add(d(mul(f, lN)), mul(f, mul(lN, lN))))),
            sc(2, mul(ff, mul(lN, lN))), sc(-1, mul(mul(f, inv(T)), d(mul(f, T1)))), sc(2, mul(ff, mul(lT, lT))), sc(2, mul(ff, mul(lN, lT))))
    th = sc(2 * gam / n, mul(mul(tau, X), inv(N))); S = add(mul(f, add(lN, lT)), mul(mul(f, th), ri))
    lhs = add(V, mul(f, d(S)), sc(-1, mul(S, S)))[0]
    H0, X0, f0, t0, s0, Z0, r0 = H[0], X[0], f[0], tau[0], s[0], Z[0], r[0]
    J = r0 * (2 * T1[0] ** 2 - T[0] * T2[0]) / (T[0] * T1[0]) / t0; dd = F(2, n) * (X0 - n * K); rs1 = r0 * s[1]
    if change: rs1 += 1
    br = J * H0 * Z0 ** 2 / (2 * X0) - s0 ** 2 - dd * s0 - f0 * (rs1 + t0 * X0 * s0 / H0)
    return lhs == f0 / r0 ** 2 * (2 * gam * t0 * X0 * H0 / n) * br / N[0] ** 2
def G(n, t):
    N = n * (n - 1) - 3 * n * t + 3 * t * t; M = (n - 1) * (n - 2) - (n - 4) * t - t * t
    return t * (n + 1 - 2 * t) * (n * (n - 1) - 3 * (n - 2) * t) + N * M / 2, N, M
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); a = []; b = []
    while len(a) < 80:
        x = general(rng)
        if x is not None: a.append(x)
    while len(b) < 30:
        x = general(rng, 1)
        if x is not None: b.append(x)
    print('general S-deformation:', sum(a), 'of', len(a), '; control accepted:', sum(b), 'of 30'); assert all(a) and not any(b)
    neg = {}
    for n in range(3, 41):
        lim = F(1) if n == 3 else F(n + 1, 2); bad = [t for t in (lim * F(i, 2000) for i in range(2000)) if G(n, t)[0] <= 0 and G(n, t)[2] > 0]
        neg[n] = (float(min(bad)), float(max(bad))) if bad else None
        ts = F(n * (n - 1), 3 * (n - 2)); assert all(G(n, min(ts, lim) * F(i, 500))[0] > 0 for i in range(500))
    print('G > 0 at 500 points of [0, t*) for n = 3..40; ranges of t in (t*, (n+1)/2) with G <= 0 (2000 points):', {k: v for k, v in neg.items() if v})
    e = lambda n, t, g: g * (n * (n - 1) - 3 * n * t + 3 * t * t) - 2 * n * (n - 1 - t) ** 2
    assert all(e(n, F(4 * p, q + 2 * p), 2 * (n + 1)) == 2 * (2 * n * (n - 1) - n * (n + 5) * F(4 * p, q + 2 * p) + (2 * n + 3) * F(4 * p, q + 2 * p) ** 2) for n in range(3, 20) for p in range(1, 9) for q in range(1, 9))
    print('RESULT ALL CHECKS PASSED')
