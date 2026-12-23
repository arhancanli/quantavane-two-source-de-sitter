#!/usr/bin/env python3
"""Section 3 of the paper, Lemmas 2 and 3: the ends of the exterior region.  Exact fractions.
h_tt = f a S, h_tr = b S, h_rr = (c/f) S, h_ij = r^2 e S g_ij (gauge of Zerilli), all times exp(st); u = T phi, phi the master function.
  e = -(n r f u' + gamma u)/(H T),  b = (r/f) s (phi + e),  c = -gamma phi/(n f) + r e' - H e/(n f),  a = c + r (T''/T') e.
(1) Horizon: for u = exp(s r_*) Phi(r), Phi smooth, the components in the coordinates v = t + r_*, r are smooth:
    f(b - a) vanishes at r_h and f(a + c - 2b) vanishes there to second order.
(2) Infinity, Lambda < 0: for u ~ r^(n-3) (n = 3: log r) one finds a/e -> n-2, c/e -> 0, b/e -> 0 and e -> a constant that is not 0;
    for u = 1 all of them tend to 0.
"""
from fractions import Fraction as F
import random
O = 7
def mul(a, b): return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(O)]
def inv(a):
    b = [1 / a[0]]
    for k in range(1, O): b.append(-sum(a[i] * b[k - i] for i in range(1, k + 1)) / a[0])
    return b
def add(*s): return [sum(x) for x in zip(*s)]
def sc(c, a): return [c * x for x in a]
def d(a): return [(k + 1) * a[k + 1] for k in range(O - 1)] + [F(0)]
def con(c): return [F(c)] + [F(0)] * (O - 1)
def power(a, n):
    r = con(1)
    for _ in range(n): r = mul(r, a)
    return r
def poly(c, x):
    r = con(0)
    for y in reversed(c): r = add(mul(r, x), con(y))
    return r
def solve(c, psi0, rhs):                                       # W(psi) = rhs as a series
    dc = [k * c[k] for k in range(1, len(c))]; w = poly(dc, con(psi0))[0]; psi = con(psi0)
    for k in range(1, O):
        e = add(poly(c, psi), sc(-1, rhs)); psi[k] -= e[k] / w
    return psi, poly(dc, psi)

def horizon(rng, wrong=0):
    n = rng.randint(3, 9); K = rng.choice((1, 0, -1)); rh = F(rng.randint(5, 40), 10); psi0 = K / rh ** 2
    c = [F(rng.randint(1, 5), 3), F(1)] + [F(rng.randint(-9, 9), rng.randint(5, 14)) for _ in range(rng.choice((1, 2, 3)))]
    if poly([k * c[k] for k in range(1, len(c))], con(psi0))[0] <= 0: return None
    mu = rh ** (n + 1) * poly(c, con(psi0))[0]; r = [rh, F(1)] + [F(0)] * (O - 2); ri = inv(r)
    psi, W1 = solve(c, psi0, sc(mu, power(ri, n + 1))); T = mul(power(r, n - 1), W1); f = add(con(K), sc(-1, mul(mul(r, r), psi)))
    gam = F(rng.randint(1, 60), 7) + max(n * K, 0); s = F(rng.randint(1, 30), rng.randint(3, 11)); T1 = d(T); T2 = d(T1)
    H = add(con(gam - n * K), sc(F(n * (n + 1), 2) * mu, inv(T)))
    if f[1] <= 0 or T1[0] == 0 or H[0] == 0: return None
    p = mul(mul(r, r), mul(T1, inv(mul(mul(H, H), mul(T, T)))))  # p = r^2 g
    A = add(mul(mul(r, r), con(0)), sc(gam / n, mul(r, d(mul(p, mul(ri, ri))))))
    # s p Phi' + (s p Phi)' + (p f Phi')' + (gamma/n) r g' Phi = 0, solved order by order
    Ph = con(1)
    def eq(x): return add(sc(s, mul(p, d(x))), sc(s, d(mul(p, x))), d(mul(mul(p, f), d(x))), mul(A, x))
    for k in range(O - 3):
        e0 = eq(Ph)[k]; Ph[k + 1] = -e0 / ((k + 1) * p[0] * (2 * s + (k + 1) * f[1]))
    if wrong: Ph[1] += 1                                        # not a solution any more
    D = lambda x: add(sc(s, x), mul(f, d(x)))                  # f d/dr of exp(s r_*) x, without the exponential
    phi = mul(Ph, inv(T)); e = sc(-1, mul(add(sc(n, mul(r, D(Ph))), sc(gam, Ph)), inv(mul(H, T))))
    fb = sc(s, mul(r, add(phi, e))); fc = add(sc(-gam / n, phi), mul(r, D(e)), sc(F(-1, n), mul(H, e))); fa = add(fc, mul(f, mul(r, mul(mul(T2, inv(T1)), e))))
    x = add(fb, sc(-1, fa)); y = add(fa, fc, sc(-2, fb))
    return x[0] == 0 and y[0] == 0 and y[1] == 0

def infinity(rng, n, second):
    """Series in z = 1/r.  A quantity is r^w (A0(z) + A1(z) log r), stored as (w, A0, A1)."""
    K = rng.choice((1, 0, -1))
    while True:                                                # W'(-k2) > 0
        k2 = F(rng.randint(1, 9), 4); w2 = F(rng.randint(-3, 3), 20); w3 = F(rng.randint(-3, 3), 40)
        if 1 - 2 * w2 * k2 + 3 * w3 * k2 ** 2 > 0: break
    c = [F(0), F(1), w2, w3]; c[0] = -sum(c[j] * (-k2) ** j for j in (1, 2, 3)); mu = F(rng.randint(1, 20), 3)
    z = [F(0), F(1)] + [F(0)] * (O - 2); psi, W1 = solve(c, -k2, sc(mu, power(z, n + 1)))
    gam = F(rng.randint(1, 60), 7) + max(n * K, 0); s = F(rng.randint(1, 30), 7)
    fh = add(sc(-1, psi), sc(K, mul(z, z)))                    # f = r^2 fh, T = r^(n-1) W1
    H = add(con(gam - n * K), sc(F(n * (n + 1), 2) * mu, mul(power(z, n - 1), inv(W1))))
    mz = lambda x: [F(0)] + x[:-1]
    def ddr(q): w, A, B = q; zd = lambda x: [j * x[j] for j in range(O)]; return (w - 1, add(sc(w, A), sc(-1, zd(A)), B), add(sc(w, B), sc(-1, zd(B))))
    def m(ser, dw, q): return (q[0] + dw, mul(ser, q[1]), mul(ser, q[2]))
    def plus(*Q):
        w = max(q[0] for q in Q); out = [con(0), con(0)]
        for v, A, B in Q:
            for _ in range(w - v): A, B = mz(A), mz(B)
            out = [add(out[0], A), add(out[1], B)]
        return (w, out[0], out[1])
    def lead(q):                                              # (power of r, coefficient, coefficient of log)
        for j in range(O):
            if q[1][j] or q[2][j]: return q[0] - j, q[1][j], q[2][j]
        return -99, 0, 0
    u = (0, con(1), con(0)) if not second else ((0, con(0), con(1)) if n == 3 else (n - 3, con(1), con(0)))
    HTi = inv(mul(H, W1)); Ti = inv(W1); fi = inv(fh)
    e = m(HTi, -(n - 1), plus(m(sc(-n, fh), 3, ddr(u)), m(con(-gam), 0, u))); phi = m(Ti, -(n - 1), u)
    b = m(sc(s, fi), -1, plus(phi, e)); c_ = plus(m(sc(-gam / n, fi), -2, phi), m(con(1), 1, ddr(e)), m(sc(F(-1, n), mul(H, fi)), -2, e))
    T = (n - 1, W1, con(0)); T1 = ddr(T); T2 = ddr(T1); a = plus(c_, m(mul(T2[1], inv(T1[1])), 0, e))
    return lead(e), lead(a), lead(b), lead(c_)

rng = random.Random(8); ok = tot = bad = 0
while tot < 120:
    x = horizon(rng)
    if x is None: continue
    tot += 1; ok += x
for _ in range(40): bad += bool(horizon(rng, 1))
print('horizon: components smooth in v, r for', ok, 'of', tot, 'random holes; control (not a solution) accepted:', bad)
good = N = 0
for n in range(3, 10):
    for _ in range(5):
        e, a, b, c = infinity(rng, n, True); N += 1
        good += e[0] == 0 and e[1] != 0 and e[2] == 0 and a[0] == 0 and a[1] == (n - 2) * e[1] and b[0] < 0 and c[0] < 0
        e, a, b, c = infinity(rng, n, False); N += 1
        good += all(q[0] <= 1 - n for q in (e, a, c)) and b[0] <= -n
print('infinity, Lambda < 0, cubic W, n = 3 to 9: orders and the factor n-2 as in the paper in', good, 'of', N, 'cases')
assert ok == tot and bad == 0 and good == N
print('RESULT ALL CHECKS PASSED')
