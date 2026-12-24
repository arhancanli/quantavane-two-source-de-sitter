#!/usr/bin/env python3
"""Theorem 8. Charged hole of cubic Lovelock gravity, D=7 (n=5), K=1, asymptotically flat, W = psi + (7/10) psi^2 - (1/2) psi^3, r_h=1, extremal: Q^2=27/20, M=51/20.
1. exact fractions: f(1)=f'(1)=0, k=f''/2>0, and det(U_h + k/4) < 0 for l=2, so the smaller eigenvalue of U in (4) is below -k/4.
2. intervals: W'>0, tau>0, 0 < rho < 2 tau (1/T and T convex) at every r>=1, and f>0 for r>1.   Variable z=1/r^2 in [0,1]."""
from fractions import Fraction as F
from check_certificates import I
n = 5; b2, b3 = F(7, 10), F(-1, 2); W = lambda s: s + b2 * s * s + b3 * s ** 3
def horizon(b2, b3, l=2):
    w0, w1, w2, w3 = 1 + b2 + b3, 1 + 2 * b2 + 3 * b3, 2 * b2 + 6 * b3, 6 * b3; Q2 = ((n + 1) * w0 - 2 * w1) / F(n - 1); M = w0 + Q2
    A = (-(n + 1) * M + 2 * n * Q2) / w1; rA = ((n + 1) ** 2 * M - 4 * n * n * Q2 - w2 * A * A) / w1                 # A = r psi', rA = r (r psi')'
    tau = n - 1 + w2 * A / w1; rt = (w3 * A * A + w2 * rA) / w1 - (w2 * A / w1) ** 2; rho = 1 + tau - rt / tau; k = (-2 - 4 * A - (rA - A)) / 2
    g = F(l * (l + n - 1)); m = g - n; a, d, u2 = g * rho / n - 2 * tau, g + 2 * (k + tau), 4 * m * tau * (k + tau) / n
    assert A == -2 and k + tau == n * (n - 1) * Q2 / w1
    return Q2, M, tau, rho, k, (a + k / 4) * (d + k / 4) - u2, a
Q2, M, tau, rho, k, det, a = horizon(b2, b3); print('Q^2 =', Q2, ' M =', M, ' tau =', tau, ' rho =', rho, ' J =', float(rho / tau), ' k =', k, ' det(U_h+k/4) =', det, '=', float(det))
assert (Q2, M) == (F(27, 20), F(51, 20)) and k > 0 and det < 0 and 0 < rho < 2 * tau
def iv(x): v = float(x); return I(v) if F(v) == x else I(__import__('math').nextafter(v, -9e9), __import__('math').nextafter(v, 9e9))
B2, B3, MM, QQ = iv(b2), iv(b3), iv(M), iv(Q2)
def psi_at(z):                      # floating bisection, then a proof that the bracket is right; W is increasing on [0,1]
    lo, hi = 0.0, 1.0; Z = I(z); r = MM * Z * Z * Z - QQ * Z * Z * Z * Z * Z; w = lambda s: (I(1.0) + (B2 + B3 * s) * s) * s
    for _ in range(60):
        mid = (lo + hi) / 2; e = w(I(mid)) - r
        if e.b < 0: lo = mid
        elif e.a > 0: hi = mid
        else: break
    return lo, hi
stat = {'boxes': 0}
def box(z0, z1, change=0):
    s = I(psi_at(z0)[0], min(1.0, psi_at(z1)[1])); z = I(z0, z1); z3 = z * z * z; q = QQ * z * z
    w1 = 1 + (2 * B2 + 3 * B3 * s) * s; w2 = 2 * B2 + 6 * B3 * s; w3 = 6 * B3; A = z3 * (-6 * MM + 10 * q) / w1; rA = (z3 * (36 * MM - 100 * q) - w2 * A * A) / w1
    e = w2 * A / w1; t = 4 + e; rt = (w3 * A * A + w2 * rA) / w1 - e * e; rho = 1 + t - rt / t
    X = (6 * MM - 10 * q) * I(2.5) / w1                                    # times r^{-4}: X = (n/2)[(n+1)M-2nQ^2 r^{1-n}]/(r^{n-1} W')
    x = X * z * z                                                          # r X' = -tau X + n^2 (n-1) Q^2 r^{2-2n}/W'; the common factor z^2 > 0 is divided out below
    return w1.a > 0 and t.a > 0 and rho.a > 0 and (2 * t - rho).a > 0, x, 100 * QQ * z * z / w1 - t * X
todo = [(i / 64, (i + 1) / 64) for i in range(64)]; up_, dn_ = [], []
while todo:
    z0, z1 = todo.pop(); stat['boxes'] += 1; ok, x, dx = box(z0, z1)
    good = ok and (dx.a > 0 or dx.b < 0 or x.a > 5)
    if not good:
        assert z1 - z0 > 1e-7, (z0, z1); m = (z0 + z1) / 2; todo += [(z0, m), (m, z1)]; continue
    (up_ if dx.a > 0 else dn_).append((z0, z1, x.a, dx.b < 0))
inner = min(z for z, _, _, _ in up_); assert all(xa > 5 or neg for z0, z1, xa, neg in dn_ if z1 <= inner) and all(xa > 5 for z0, z1, xa, neg in dn_ if z0 >= inner)
print('exterior: W\'>0, tau>0, 0<rho<2tau on [0,1] in z =1/r^2,', stat['boxes'], 'boxes; X rises from n at r=1 up to z =', inner, ', then X>n or X falls: f/r^2 rises, then falls to 0, so f>0')
c = horizon(F(7, 10), F(0)); print('control: without the cubic term det =', float(c[5]), '> 0'); assert c[5] > 0 and c[6] + c[4] / 4 > 0
print('RESULT ALL CHECKS PASSED')
