#!/usr/bin/env python3
"""Einstein gravity, T = r^(n-1).
(1) The Takahashi-Soda potential becomes the Kodama-Ishibashi potential hep-th/0305147, (3.6), (3.7).
(2) Corollary 4: with S = f (ln h)' + (k^2/(n r))(1-q) one has V + f S' - S^2 = k^2 f q^2 / r^2, tested on the printed
    Kodama-Ishibashi potential, for all n, K and signs of the cosmological constant (positivity needs q finite, so lambda <= 0).
Exact fractions; derivatives are taken with exact Taylor coefficients of second order written out by hand.
"""
from fractions import Fraction as F
import random
def V_KI(n, K, k2, r, x, lam):                       # x = 2M/r^(n-1), f = K - lam r^2 - x
    m = k2 - n * K; y = lam * r * r; f = K - y - x; H = m + F(n * (n + 1), 2) * x
    U = (-(n ** 3 * (n + 2) * (n + 1) ** 2 * x ** 2 - 12 * n * n * (n + 1) * (n - 2) * m * x + 4 * (n - 2) * (n - 4) * m * m) * y
         + n ** 4 * (n + 1) ** 2 * x ** 3 + n * (n + 1) * (4 * (2 * n * n - 3 * n + 4) * m + n * (n - 2) * (n - 4) * (n + 1) * K) * x * x
         - 12 * n * ((n - 4) * m + n * (n + 1) * (n - 2) * K) * m * x + 16 * m ** 3 + 4 * K * n * (n + 2) * m * m)
    return f * U / (16 * r * r * H * H)
def parts(n, K, k2, r, x, lam):
    """Values of f, f', H, H', H'', l = (ln h)', l' with h = r^(n/2-1) H."""
    N = n - 1; m = k2 - n * K; c = F(n * (n + 1), 2); f = K - lam * r * r - x; f1 = -2 * lam * r + N * x / r
    f2 = -2 * lam - N * (N + 1) * x / r ** 2; H = m + c * x; H1 = -N * c * x / r; H2 = N * (N + 1) * c * x / r ** 2
    e = F(n, 2) - 1; l = e / r + H1 / H; l1 = -e / r ** 2 + H2 / H - (H1 / H) ** 2
    return f, f1, f2, H, H1, H2, l, l1
rng = random.Random(4); a = b = c = tot = 0
while tot < 400:
    n = rng.randint(2, 12); K = rng.choice((1, 0, -1)); r = F(rng.randint(5, 40), 10); x = F(rng.randint(-20, 40), rng.randint(3, 19)); lam = F(rng.randint(-30, 20), 9)
    k2 = F(rng.randint(1, 90), 3) + max(n * K, 0); f, f1, f2, H, H1, H2, l, l1 = parts(n, K, k2, r, x, lam); G = H * f1 - 2 * H1 * f
    if H == 0 or G == 0: continue
    tot += 1; V = V_KI(n, K, k2, r, x, lam)
    # (1): V = U - f S0' + S0^2, S0 = f l, U = (2 k^2 f/(n r)) (ln rh)' with (ln rh)' = l + 1/r
    a += V == 2 * k2 * f / (n * r) * (l + 1 / r) - f * (f1 * l + f * l1) + (f * l) ** 2
    q = H * f1 / G; q1 = (H1 * f1 + H * f2) / G - H * f1 * (H1 * f1 + H * f2 - 2 * H2 * f - 2 * H1 * f1) / G ** 2
    def val(w): S = f * l + k2 / (n * r) * (1 - w * q); return V + f * (f1 * l + f * l1 - k2 / (n * r * r) * (1 - w * q) - w * k2 / (n * r) * q1) - S * S
    b += val(1) == k2 * f * q * q / r ** 2; c += val(F(99, 100)) == k2 * f * q * q / r ** 2 and f != 0
print('Takahashi-Soda = Kodama-Ishibashi for T = r^(n-1):', a, 'of', tot, '; deformed potential = k^2 f q^2/r^2:', b, 'of', tot, '; control accepted:', c)
assert a == b == tot and c == 0
print('RESULT ALL CHECKS PASSED')
