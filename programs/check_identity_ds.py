#!/usr/bin/env python3
"""Theorem 9 (i): the S-deformation that works for every sign of the cosmological constant (here also for K=0, -1).

Part 1 starts from the scalar potential (6.19) of Takahashi and Soda, arXiv:1008.1385, typed term by term, on random Lovelock
backgrounds (W of degree 1 to 5, K = 1, 0, -1, both signs of mu), truncated Taylor series, exact fractions:
   V + f S' - S^2 = f/(r^2) * R,   S = f (ln h)' + f theta/r,   theta = gamma m tau / N,   N = gamma H + n m tau f,
   R = [ (gamma^3/n) H^2 e + gamma m tau f (4 gamma H + n m tau f) ] / N^2,   e = r p''/P - (2 n K/gamma) tau,  p = 1/T, P = -p'.
Part 2 checks the same statement with all letters free (H, f, tau, rho independent random numbers and the differentiation rules).
Controls: a changed constant must be rejected.   Usage: check_identity_ds.py [seed] [number]
"""
from fractions import Fraction as F
import random, sys
O = 6
def mul(a, b): return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(O)]
def inv(a):
    b = [1 / a[0]]
    for k in range(1, O): b.append(-sum(a[i] * b[k - i] for i in range(1, k + 1)) / a[0])
    return b
def add(*s): return [sum(x) for x in zip(*s)]
def sc(c, a): return [c * x for x in a]
def d(a): return [(k + 1) * a[k + 1] for k in range(O - 1)] + [F(0)]       # last coefficient not valid, never used
def con(c): return [F(c)] + [F(0)] * (O - 1)
def power(a, n):
    r = con(1)
    for _ in range(n): r = mul(r, a)
    return r
def poly(c, x):
    r = con(0)
    for y in reversed(c): r = add(mul(r, x), con(y))
    return r
def background(rng, n, K):
    while True:
        r0 = F(rng.randint(5, 40), 10); psi0 = F(rng.randint(-20, 20), 10)
        c = [F(rng.randint(-5, 5), 7), F(1)] + [F(rng.randint(-9, 9), rng.randint(3, 12)) for _ in range(rng.choice((0, 1, 2, 3, 4)))]
        dc = [k * c[k] for k in range(1, len(c))]
        W0 = sum(x * psi0 ** k for k, x in enumerate(c)); W1 = sum(x * psi0 ** k for k, x in enumerate(dc))
        if W0 != 0 and W1 > 0: break
    r = [r0, F(1)] + [F(0)] * (O - 2); mu = r0 ** (n + 1) * W0; rhs = sc(mu, inv(power(r, n + 1)))
    psi = con(psi0)
    for k in range(1, O):
        e = add(poly(c, psi), sc(-1, rhs)); psi[k] -= e[k] / W1
    T = mul(power(r, n - 1), poly(dc, psi)); f = add(con(K), sc(-1, mul(mul(r, r), psi)))
    return r, mu, T, f, len(c) - 1
def part1(rng, change=0):
    n = rng.randint(2, 11); K = rng.choice((1, 0, -1)); r, mu, T, f, order = background(rng, n, K)
    gam = F(rng.randint(1, 80), rng.choice((1, 2, 3))) + max(n * K, 0); m = gam - n * K
    T1 = d(T); T2 = d(T1); ri = inv(r); H = add(con(m), sc(F(n * (n + 1), 2) * mu, inv(T)))
    if T1[0] == 0 or H[0] == 0 or m == 0 or f[0] == 0: return None   # f = 0: both sides vanish for any theta
    tau = mul(r, mul(T1, inv(T))); Nn = add(sc(gam, H), sc(n * m, mul(tau, f)))
    if Nn[0] == 0: return None
    lN = add(mul(d(H), inv(H)), sc(-1, ri), sc(F(-1, 2), mul(T2, inv(T1)))); lT = mul(T1, inv(T)); ff = mul(f, f)
    V = add(sc(2 * gam / n, mul(mul(f, ri), add(ri, lN, lT))), sc(-1, mul(f, add(d(mul(f, lN)), mul(f, mul(lN, lN))))),
            sc(2, mul(ff, mul(lN, lN))), sc(-1, mul(mul(f, inv(T)), d(mul(f, T1)))), sc(2, mul(ff, mul(lT, lT))), sc(2, mul(ff, mul(lN, lT))))
    th = sc(gam * m, mul(tau, inv(Nn)))
    if change == 1: th = sc(F(101, 100), th)
    S = add(mul(f, add(lN, lT)), mul(mul(f, th), ri))
    lhs = add(V, mul(f, d(S)), sc(-1, mul(S, S)))[0]
    rho = r[0] * (2 * T1[0] ** 2 - T[0] * T2[0]) / (T[0] * T1[0]); t0 = tau[0]; f0 = f[0]; H0 = H[0]
    e = rho - 2 * n * K / gam * t0
    if change == 2: e = rho - F(2 * n * K + 1) / gam * t0
    R = (gam ** 3 / n * H0 ** 2 * e + gam * m * t0 * f0 * ((4 if change != 3 else 3) * gam * H0 + n * m * t0 * f0)) / Nn[0] ** 2
    return lhs == f0 / r[0] ** 2 * R, order, K, mu > 0
def part2(rng, change=0):
    z = lambda: F(rng.randint(-50, 50), rng.randint(1, 30))
    n = rng.randint(2, 40); gam, X, f, tau, rho, nK = z(), z(), z(), z(), z(), z()
    m = gam - nK; H = m + X; N = gam * H + n * m * tau * f
    if gam == 0 or N == 0 or H == 0 or m == 0 or X == nK or tau == 0 or f == 0: return None   # in these cases the control changes nothing
    rX, rtau, rf = -X * tau, tau * (1 - rho + tau), 2 * f + F(2, n) * (X - nK) * (1 if change == 0 else F(11, 10))
    rN = gam * rX + n * m * (rtau * f + tau * rf); th = gam * m * tau / N; rth = gam * m * (rtau / N - tau * rN / N ** 2)
    left = (gam / n - f * th) * (rho - 2 * tau * X / H) + F(2, n) * (X - nK) * th + f * (3 * th + rth - th ** 2)
    e = rho - 2 * nK / gam * tau
    return left == (gam ** 3 / n * H ** 2 * e + gam * m * tau * f * (4 * gam * H + n * m * tau * f)) / N ** 2,
if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; M = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    rng = random.Random(seed)
    def many(fun, k, c=0):
        out = []
        while len(out) < k:
            x = fun(rng, c)
            if x is not None: out.append(x)
        return out
    a = many(part1, M); b = many(part2, 2000)
    print('identity from the printed potential:', sum(x[0] for x in a), 'of', M, '; kinds (order of W, K, sign of mu):', len({x[1:] for x in a}))
    print('identity with free letters:', sum(x[0] for x in b), 'of 2000')
    bad = [sum(x[0] for x in many(part1, 30, c)) for c in (1, 2, 3)] + [sum(x[0] for x in many(part2, 30, 1))]
    print('controls accepted (each of 30):', bad)
    assert all(x[0] for x in a + b) and bad == [0, 0, 0, 0]
    print('RESULT ALL CHECKS PASSED')
