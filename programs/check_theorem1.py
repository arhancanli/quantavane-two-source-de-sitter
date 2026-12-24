#!/usr/bin/env python3
"""Theorem 1 (one multipole decides): the two identities of the proof, exact fractions at random values.
(1) theta=(g/H)beta: (H/g)R = [-2 tau X/n-f beta rho+d beta+f(3 beta+r beta')]-f beta^2+rho H/n+(f/H)[3 tau X beta+(X-n)beta^2].
(5) at eta=eta_*=3 g0 tau X/(H0(X-n)):  f r(eta-eta_*)' = (g0 tau/n)(J-8X/H0)-f eta_*[4+2 tau(2X/(X-n)-J)].   Controls: 3 replaced by 4 in (1), 8 by 7 in (5)."""
from fractions import Fraction as F
import random, sys
rng = random.Random(5); q = lambda a, b: F(rng.randint(a * 7, b * 7), 7)
def one(c1, c2):
    n = rng.randint(3, 9); X = q(1, 20) + F(1, 3); g0 = F(2 * (n + 1)); g = g0 + q(1, 30); H0 = g0 - n + X; H = g - n + X; tau = q(1, 8) + F(1, 5); J = F(rng.randint(0, 40), 20); rho = tau * J; f = F(rng.randint(1, 99), 100); d = F(2, n) * (X - n); b = -q(1, 9) - F(1, 9); bp = q(-9, 9)
    th = g * b / H; thp = g * bp / H + g * b * tau * X / H ** 2; R = (g / n - f * th) * (rho - 2 * tau * X / H) + d * th + f * (3 * th + thp - th * th)
    ok = H / g * R == -2 * tau * X / n - f * b * rho + d * b + f * (3 * b + bp) - f * b * b + rho * H / n + f / H * (c1 * tau * X * b + (X - n) * b * b)
    if X != n:
        e = 3 * g0 * tau * X / (H0 * (X - n)); de = e * (1 - rho + tau * X / H0 + tau * X / (X - n)); fe = (g0 / n) * (rho - 2 * tau * X / H0) - d * e + f * e * (rho - 2 * tau * X / H0 - 3 - e); ok = ok and fe - f * de == (g0 * tau / n) * (J - c2 * X / H0) - f * e * (4 + 2 * tau * (2 * X / (X - n) - J))
    return ok
a = sum(one(3, 8) for _ in range(1000)); c = [sum(one(4, 8) for _ in range(200)), sum(one(3, 7) for _ in range(200))]; print('identities (1), (5):', a, 'of 1000; controls accepted:', c)
if a != 1000 or c[0] > 5 or c[1] > 5: print('FAILED'); sys.exit(1)
print('RESULT ALL CHECKS PASSED')
