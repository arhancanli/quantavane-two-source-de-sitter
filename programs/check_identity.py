#!/usr/bin/env python3
"""Theorem 2 of the paper, tested from the printed potential.

Input: the scalar potential (6.19) of Takahashi and Soda, arXiv:1008.1385, typed term by term with N = A/(r sqrt(T')),
A = 2(gamma - n K) + n(n+1) mu/T.  The background is a truncated Taylor series at a rational point r0, found by solving
W(psi) = mu/r^(n+1) order by order for a random polynomial W.  All numbers are fractions.  N enters only through N'/N.
Usage: check_identity.py [seed] [number of backgrounds]
"""
from fractions import Fraction as F
import random, sys
O = 6                                              # number of Taylor coefficients

def mul(a, b): return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(O)]
def inv(a):
    b = [1 / a[0]]
    for k in range(1, O): b.append(-sum(a[i] * b[k - i] for i in range(1, k + 1)) / a[0])
    return b
def add(*s): return [sum(x) for x in zip(*s)]
def sc(c, a): return [c * x for x in a]
def d(a): return [(k + 1) * a[k + 1] for k in range(O - 1)] + [F(0)]      # the last coefficient is not valid; it is never used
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

def test(rng, change=0):
    n = rng.randint(2, 11); K = rng.choice((1, 0, -1)); r, mu, T, f, order = background(rng, n, K)
    gam = F(rng.randint(1, 80), rng.choice((1, 2, 3))) + max(n * K, 0)
    T1 = d(T); T2 = d(T1); f1 = d(f); ri = inv(r)
    H = add(con(gam - n * K), sc(F(n * (n + 1), 2) * mu, inv(T))); H1 = d(H)
    G = add(mul(H, f1), sc(-2, mul(H1, f)))
    if T1[0] == 0 or H[0] == 0 or G[0] == 0 or f1[0] == 0: return None
    lN = add(mul(H1, inv(H)), sc(-1, ri), sc(F(-1, 2), mul(T2, inv(T1))))         # N'/N
    lT = mul(T1, inv(T)); ff = mul(f, f)
    V = add(sc(2 * gam / n, mul(mul(f, ri), add(ri, lN, lT))),                      # 2 gam f (rNT)'/(n r^2 N T)
            sc(-1, mul(f, add(d(mul(f, lN)), mul(f, mul(lN, lN))))),                # -(f/N)(f N')'
            sc(2, mul(ff, mul(lN, lN))),                                            # 2 f^2 N'^2/N^2
            sc(-1, mul(mul(f, inv(T)), d(mul(f, T1)))),                             # -(f/T)(f T')'
            sc(2, mul(ff, mul(lT, lT))), sc(2, mul(ff, mul(lN, lT))))               # 2 f^2 T'^2/T^2 + 2 f^2 N'T'/(N T)
    q = mul(mul(H, f1), inv(G))
    if change == 1: q = sc(F(101, 100), q)
    S = add(mul(f, add(lN, lT)), sc(gam / n, mul(ri, add(con(1), sc(-1, q)))))
    lhs = add(V, mul(f, d(S)), sc(-1, mul(S, S)))[0]
    q0 = H[0] * f1[0] / G[0]
    rhs = gam * f[0] / (n * r[0]) * (2 * T1[0] ** 2 - T[0] * T2[0]) / (T[0] * T1[0]) * q0 ** 2
    if change == 2: rhs = rhs / q0 ** 2 if q0 ** 2 != 1 else rhs + 1               # leave the last factor out
    # the case mu <= 0 uses S0 = f (ln NT)' alone; the result is written in terms of m/H
    S0 = mul(f, add(lN, lT)); l0 = add(V, mul(f, d(S0)), sc(-1, mul(S0, S0)))[0]
    r0 = gam * f[0] / (n * r[0]) * (2 * (gam - n * K) / H[0] * T1[0] / T[0] - T2[0] / T1[0])
    return lhs == rhs, l0 == r0, order, K, mu > 0

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; N = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rng = random.Random(seed); ok = ok0 = tot = 0; seen = set()
    while tot < N:
        x = test(rng)
        if x is None: continue
        tot += 1; ok += x[0]; ok0 += x[1]; seen.add(x[2:])
    print('identity V + f S\' - S^2 = right side of (3):', ok, 'of', tot, '; S = f(ln h)\' alone:', ok0, 'of', tot)
    print('kinds of background met (order of W, K, sign of mu):', len(seen))
    bad = [sum(x[0] for x in (test(rng, c) for _ in range(40)) if x) for c in (1, 2)]
    print('controls (q changed by one per cent; last factor left out), accepted:', bad, 'of 40 each')
    assert ok == ok0 == tot and bad == [0, 0]
    print('RESULT ALL CHECKS PASSED')
