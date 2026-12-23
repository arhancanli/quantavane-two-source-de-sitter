#!/usr/bin/env python3
"""Illustration in floating point, not part of the proof.  The static solution u that is bounded at the horizon is integrated outwards from
equation (8) with sigma = 0:  P' = -(gamma/n) r g' u,  P = f r^2 g u',  g = T'/(H T)^2.  By Sturm's theorem the number of growing modes is the number of
zeros of u, plus one if u P < 0 at the outer end (P = 0 is the condition at infinity for Lambda < 0; for Lambda = 0 u P > 0 there).  The background is computed from W alone."""
import math
def zeros(n, K, co, rh, gam, X=60., N=1500):
    """co: coefficients of W.  Returns (number of growing modes, smallest value of r(2T'^2-TT'')/(TT'))."""
    W = lambda x, j: sum(c * math.perm(k, j) * x ** (k - j) for k, c in enumerate(co) if k >= j)
    p0 = K / rh ** 2; mu = rh ** (n + 1) * W(p0, 0); C = n * (n + 1) * mu / 2; m = gam - n * K; x = p0; worst = 9.
    def bg(r):
        nonlocal x, worst
        y = mu / r ** (n + 1)
        for _ in range(30):
            e = (W(x, 0) - y) / W(x, 1); x -= e
            if abs(e) < 1e-14 * (1 + abs(x)): break
        a, b2, b3 = W(x, 1), W(x, 2), W(x, 3); x1 = -(n + 1) * y / (r * a); x2 = ((n + 1) * (n + 2) * y / r ** 2 - b2 * x1 * x1) / a
        T = r ** (n - 1) * a; T1 = (n - 1) * T / r + r ** (n - 1) * b2 * x1
        T2 = (n - 1) * (n - 2) * r ** (n - 3) * a + 2 * (n - 1) * r ** (n - 2) * b2 * x1 + r ** (n - 1) * (b3 * x1 * x1 + b2 * x2)
        worst = min(worst, r * (2 * T1 * T1 - T * T2) / (T * T1)); return K - r * r * x, T, T1, T2
    def rhs(z, u, P):
        r = rh + math.exp(z); f, T, T1, T2 = bg(r); H = m + C / T; g = T1 / (T * H) ** 2; g1 = g * (T2 / T1 - 2 * T1 / T + 2 * C * T1 / (T * T * H))
        return (r - rh) * P / (f * r * r * g), -(r - rh) * (gam / n) * r * g1 * u
    z = math.log(1e-8 * rh); h = (math.log(X * rh) - z) / N; u, P, c = 1., 0., 0
    for _ in range(N):
        a, b = rhs(z, u, P); a2, b2 = rhs(z + h / 2, u + h / 2 * a, P + h / 2 * b); a3, b3 = rhs(z + h / 2, u + h / 2 * a2, P + h / 2 * b2); a4, b4 = rhs(z + h, u + h * a3, P + h * b3)
        v = u + h / 6 * (a + 2 * a2 + 2 * a3 + a4); P += h / 6 * (b + 2 * b2 + 2 * b3 + b4); c += v * u < 0; u = v; z += h
        if abs(u) + abs(P) > 1e80: u *= 1e-80; P *= 1e-80
    return c + (u * P < 0), worst
sph = lambda n, l: l * (l + n - 1.)
rc = math.sqrt(2 + 2 * math.sqrt(2)); ra = math.sqrt(.2 / ((math.sqrt(2) - 1) - .2 * math.sqrt(2)))
inside = [('D=5 flat, 1.02 r_c, l=2,10', [(3, 1, (0., 1., 1.), 1.02 * rc, sph(3, l)) for l in (2, 10)]),
          ('D=5 AdS sphere, 1.01 r_c, l=2,20', [(3, 1, (.9, 1., .1), 1.01 * ra, sph(3, l)) for l in (2, 20)]),
          ('D=5 AdS K=-1, gamma=.5,40', [(3, -1, (1., 1., .05), 1.2, g) for g in (.5, 40.)]),
          ('D=5 brane, lambda_GB=.12, gamma=5,3000', [(3, 0, (.12, 1., 1.), 1., g) for g in (5., 3000.)]),
          ('D=6,7 flat, r_h=.3, l=2', [(n, 1, (0., 1., 1.), .3, sph(n, 2)) for n in (4, 5)]),
          ('D=7 cubic, r_h=3, l=2,12', [(5, 1, (0., 1., .3, .05), 3., sph(5, l)) for l in (2, 12)])]
outside = [('D=5 flat, 0.8 r_c, l=60', [(3, 1, (0., 1., 1.), .8 * rc, sph(3, 60))]), ('D=5 AdS sphere, 0.8 r_c, l=100', [(3, 1, (.9, 1., .1), .8 * ra, sph(3, 100))]),
           ('D=5 brane, lambda_GB=.14, gamma=3000', [(3, 0, (.14, 1., 1.), 1., 3000.)]), ('D=7 cubic, r_h=1, l=12', [(5, 1, (0., 1., .3, .05), 1., sph(5, 12))])]
for name, L in inside:
    v = [zeros(*a) for a in L]; print('1/T convex    ', name, ': growing modes', [x[0] for x in v]); assert all(x[0] == 0 and x[1] >= -1e-9 for x in v)
for name, L in outside:
    v = [zeros(*a) for a in L]; print('1/T not convex', name, ': growing modes', [x[0] for x in v]); assert all(x[0] > 0 and x[1] < 0 for x in v)
print('RESULT ALL CHECKS PASSED')
