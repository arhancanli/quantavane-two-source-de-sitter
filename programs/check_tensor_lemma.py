#!/usr/bin/env python3
"""Theorem 6 (b): tensor modes of charged Gauss-Bonnet holes, Lambda<=0, al>0 (exact fractions), and the example in D=5 after it.
1. r^2 T''/T * 4 Y^2 = G with the printed coefficients c0..c4 and 8: T'' is computed from the Taylor series of T = r^(n-1) sqrt(Y), not from the polynomial.
2. Random holes, extremal and not: if T''(r_h) >= 0, then T'' > 0 at every sampled r > r_h; T' > 0 and Y > 0 always.   3. The inequalities used in the proof, n = 3..400.
Control: with the coefficient of v^2 changed, part 1 fails; holes with T''(r_h) < 0 occur."""
from fractions import Fraction as F
import random
def cs(n): return 4 * (n - 1) * (n - 2), 6 * n * n - 18 * n + 24, (n - 3) * (n - 5), 8 * n * n - 12 * n + 16, 2 * n * n - 10 * n + 24
def G(n, A, u, v, k=8): c = cs(n); return c[0] * A * A + c[1] * A * u + c[2] * u * u - v * (c[3] * A + c[4] * u) + k * v * v
def direct(n, A, u, v):           # Y(1+x) to second order; T^2 = r^(2n-2) Y =: B; T''/T = B''/(2B) - (B'/(2B))^2
    Y0, Y1, Y2 = A + u - v, -(n + 1) * u + 2 * n * v, (n + 1) * (n + 2) * u - 2 * n * (2 * n + 1) * v; p = 2 * n - 2
    B0, B1, B2 = Y0, p * Y0 + Y1, p * (p - 1) * Y0 + 2 * p * Y1 + Y2; return (B2 / (2 * B0) - (B1 / (2 * B0)) ** 2) * 4 * Y0 ** 2, B1 / (2 * B0)
if __name__ == '__main__':
    rng = random.Random(8); z = lambda a, b: F(rng.randint(a, b), rng.randint(1, 12)); ok = ctl = 0
    for _ in range(400): n, A, u, v = rng.randint(3, 20), z(1, 40), z(1, 40), z(1, 9); ok += direct(n, A, u, v)[0] == G(n, A, u, v); ctl += direct(n, A, u, v)[0] == G(n, A, u, v, 7)
    print('polynomial G:', ok, 'of 400, control', ctl); holes = good = neg = bad = 0
    while holes < 1500:
        n = rng.randint(3, 13); al = F(rng.randint(1, 60), rng.choice((7, 20, 90))); L = rng.choice((F(0), F(rng.randint(1, 40), 17))); A = 1 - 4 * al * L
        if A <= 0: continue
        q2 = (n - 1 + (n - 3) * al + (n + 1) * L) / (n - 1) * rng.choice((F(1), F(rng.randint(0, 99), 100))); mu = 1 + al + L + q2; holes += 1; s = []
        for r in [F(1)] + [1 + F(k * k, 60) for k in range(1, 16)]:
            u, v = 4 * al * mu / r ** (n + 1), 4 * al * q2 / r ** (2 * n); g, t1 = direct(n, A, u, v); s.append(g); assert A + u - v > 0 and t1 > 0
        if s[0] < 0: neg += 1
        elif min(s[1:]) > 0: good += 1
        else: bad += 1
    print('holes', holes, ': T\'\'(r_h)>=0 and T\'\'>0 outside', good, '; T\'\'(r_h)<0', neg, '; exceptions', bad)
    for n in range(3, 401):
        c0, c1, c2, c3, c4 = cs(n); qm = F(n + 1, 2 * n); assert 16 * qm < c4 and qm < 1
        if n <= 5: assert c2 - c4 * qm + 8 * qm * qm < 0 and c2 <= 0 and all(c2 - c4 * qm * F(i, 50) + 8 * (qm * F(i, 50)) ** 2 < 0 for i in range(1, 51))
        else: assert F(c2, c4 - 8) < F(1, 2) <= F(c1, c3)
    def rho(A, u, v): g, t = direct(3, A, u, v); return 2 * t - g / (4 * (A + u - v) ** 2) / t
    al = F(2); q2 = F(1); mu = 1 + al + q2; ex = rho(F(1), 4 * al * mu, 4 * al * q2), rho(F(1), 4 * al * mu / 9, 4 * al * q2 / 27); print('D=5, extremal, lam=0, al=2: rho at r=1 and at r^2=3:', *ex); assert ex == (3, F(-2169, 3565))
    assert ok == 400 and ctl == 0 and bad == 0 and neg > 50; print('RESULT ALL CHECKS PASSED')
