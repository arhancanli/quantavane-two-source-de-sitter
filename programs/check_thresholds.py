#!/usr/bin/env python3
"""Sections 1.3, 1.4 and 6: effective speeds, Gauss-Bonnet thresholds, and the comparison with printed numbers.  Parts 1 and 2 are exact."""
from fractions import Fraction as F
import math, random
rng = random.Random(7); sq = math.sqrt
def derivs(n, r, mu, W1, W2, W3):
    """T, T', T'' from W(psi) = mu/r^(n+1) and the first three derivatives of W at psi."""
    p1 = -(n + 1) * mu / (r ** (n + 2) * W1); p2 = ((n + 1) * (n + 2) * mu / r ** (n + 3) - W2 * p1 * p1) / W1
    T = r ** (n - 1) * W1; T1 = (n - 1) * r ** (n - 2) * W1 + r ** (n - 1) * W2 * p1
    return T, T1, (n - 1) * (n - 2) * r ** (n - 3) * W1 + 2 * (n - 1) * r ** (n - 2) * W2 * p1 + r ** (n - 1) * (W3 * p1 * p1 + W2 * p2)

# 1. Reall, Tanahashi, Way 1406.3379, (5.13), (5.14), for any Lovelock theory (values of W, W', W'', W''' free): d = n + 2
bad = tot = ctl = 0
while tot < 400:
    n = rng.randint(3, 12); r = F(rng.randint(3, 30), 7); W0, W1, W2, W3 = [F(rng.randint(-20, 20), rng.randint(3, 9)) for _ in range(4)]
    if W1 <= 0: continue
    T, T1, T2 = derivs(n, r, W0 * r ** (n + 1), W1, W2, W3); D = n + 2; A = 1 - F(D - 1, D - 3) * W2 * W0 / W1 ** 2
    if A == 0 or T1 == 0: continue
    B = F((D - 1) ** 2, (D - 3) * (D - 4)) * W0 ** 2 * W3 / (A * W1 ** 3); tot += 1
    cT = -(1 + F(1, D - 4)) * A - (1 - F(1, D - 4)) / A + B + 3
    cS = 3 * (1 - F(1, D - 2)) * A + (1 - F(3, D - 2)) / A - (1 - F(2, D - 2)) * (B + 3)
    good = cT == r * T2 / ((n - 2) * T1) and A == r * T1 / ((n - 1) * T) and cS == r * (2 * T1 ** 2 - T * T2) / (n * T * T1)
    bad += not good; ctl += cS == r * (3 * T1 ** 2 - T * T2) / (n * T * T1)
print('effective speeds c_T, c_V, c_S of Reall, Tanahashi, Way as derivatives of T: failures', bad, 'of', tot, '; control accepted:', ctl)
assert bad == 0 and ctl == 0

# 2. the two quadratic polynomials in t
bad = tot = 0
while tot < 400:
    n = rng.randint(3, 12); al = F(rng.randint(-9, 9), 7); r = F(rng.randint(3, 30), 7); psi = F(rng.randint(-9, 9), 11); lam = F(-rng.randint(0, 9), 13)
    if al == 0 or 1 + 2 * al * psi <= 0 or 1 + 4 * al * lam <= 0: continue
    T, T1, T2 = derivs(n, r, r ** (n + 1) * (-lam + psi + al * psi ** 2), 1 + 2 * al * psi, 2 * al, 0); y = 1 - (1 + 4 * al * lam) / (1 + 2 * al * psi) ** 2
    t = (n + 1) * y / 2; tau = n - 1 - t; tot += 1
    bad += not (r * T1 / T == tau and (tau == 0 or (r * (2 * T1 ** 2 - T * T2) / (T * T1) * tau == n * (n - 1) - 3 * n * t + 3 * t * t
                and r * T2 / T1 * tau == (n - 1) * (n - 2) - (n - 4) * t - t * t)))
print('r T\'/T and the two polynomials of (18): failures', bad, 'of', tot); assert bad == 0

# 3. Corollary 3 against a scan of the two convexity conditions on the whole exterior (floating point)
def convex(n, al, lam, K, rh):
    ph = K / rh ** 2
    if 1 + 2 * al * ph <= 0: return None
    mu = rh ** (n + 1) * (-lam + ph + al * ph * ph)
    if -2 * K + (n + 1) * mu / (rh ** (n - 1) * (1 + 2 * al * ph)) <= 0: return None              # needs f'(r_h) > 0
    for i in range(300):
        r = rh * (1 + (i / 30.0) ** 3); q = 1 + 4 * al * (lam + mu / r ** (n + 1))
        if q <= 0: return None
        psi = (sq(q) - 1) / (2 * al)
        if i and K - r * r * psi <= 0: return None
        T, T1, T2 = derivs(n, r, mu, 1 + 2 * al * psi, 2 * al, 0); assert T1 > 0
        if T2 < -1e-12 * abs(T1 / r) or 2 * T1 * T1 - T * T2 < -1e-12 * T1 * T1: return False
    return True
low = lambda n: -(n - 4 + sq(5 * n * n - 20 * n + 24)) / (n + 1)
def formula(n, y, upper5=.5):
    return low(n) <= y <= (upper5 if n == 3 else 2 * sq(6) / 5 if n == 4 else 1)
tot = mis = mis2 = 0; kinds = set()
for _ in range(900):
    n = rng.randint(3, 9); K = rng.choice((1, 0, -1)); al = rng.choice((1, -1)) * math.exp(rng.uniform(-4, 1.5))
    lam = -rng.choice((0, 1)) * rng.uniform(0, 1.5) if K == 1 else -rng.uniform(.05, 1.5); rh = math.exp(rng.uniform(-1.5, 1.5))
    if 1 + 4 * al * lam <= 0: continue
    v = convex(n, al, lam, K, rh)
    if v is None: continue
    y = 1 - (1 + 4 * al * lam) / (1 + 2 * al * K / rh ** 2) ** 2
    if min(abs(y - low(n)), abs(y - .5), abs(y - 2 * sq(6) / 5)) < 1e-6: continue
    tot += 1; mis += v != formula(n, y); mis2 += v != formula(n, y, .4); kinds.add((K, al > 0, min(n, 5), v))
print('random Gauss-Bonnet holes:', tot, ', mismatches with Corollary 3:', mis, '; kinds (K, sign of alpha, n, stable):', len(kinds), '; control (1/2 replaced by 0.4), mismatches:', mis2)
assert mis == 0 and mis2 > 0

# alpha > 0 is not enough for K = -1 and mu < 0: exact example in D = 7 with alpha = 1, lambda = -21/100, r_h^2 = 50/19
n, K, al, lam, R = 5, -1, F(1), F(-21, 100), F(50, 19); psi = K / R; W0 = -lam + psi + al * psi ** 2; W1 = 1 + 2 * al * psi
y = 1 - (1 + 4 * al * lam) / W1 ** 2; t = (n + 1) * y / 2; tau = n - 1 - t; rf1 = -2 * K + (n + 1) * W0 * R / W1; sT = ((n - 1) * (n - 2) - (n - 4) * t - t * t) / tau
print('example with alpha > 0, K = -1, mu < 0, D = 7: r_h f\'(r_h) = %s > 0, y_h = %s < -4/3, r T\'\'/T\' = %s < 0 at the horizon' % (rf1, y, sT))
assert W0 < 0 < rf1 and y < -F(4, 3) and sT < 0 and convex(n, 1.0, -.21, -1, sq(50 / 19)) is False

# 4. numbers in the literature
def close(a, b): assert abs(a - b) < 1e-9 * (1 + abs(b)), (a, b)
close(2 * (1 + sq(2)), 2 / (sq(2) - 1))                                                                     # D=5: (sqrt2-1)/2 r_h^2 = alpha, 1701.01652
close(3 * 2 * (1 + sq(2)) / 2 + 3 / 2, 9 / 2 + 3 * sq(2))                                                    # D=5: critical mass 9/2 + 3 sqrt2 of hep-th/0703074, where m = 3 mu/(2 alpha), mu = r_h^2 + alpha
close(1 / (2 / (sq(25 + 10 * sq(6)) - 1)), 3 * (sq(25 + 10 * sq(6)) - 1) / 6)                                # D=6 flat, 1701.01652 (coupling there alpha/3)
for D in (5, 6, 7, 8, 9, 10, 11): close(low(D - 2) / 4, -((D - 6) + sq(5 * D * (D - 8) + 84)) / (4 * (D - 1)))  # branes, 0911.4257 (5.15)
close(low(3) / 4, -1 / 8)
print('thresholds agree with the printed ones for D = 5, 6 (flat) and for branes in D = 5 to 11; D = 5: r_h/sqrt(alpha) = %.6f, D = 6: %.6f'
      % (sq(2 + 2 * sq(2)), sq(2 / (sq(25 + 10 * sq(6)) - 1))))
print('RESULT ALL CHECKS PASSED')
