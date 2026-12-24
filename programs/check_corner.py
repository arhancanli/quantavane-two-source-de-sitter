#!/usr/bin/env python3
"""Theorem 7. Triple zero r_-=r_h=r_c (k=0) of a charged Gauss-Bonnet hole, l=2, every n: det U_h < 0 iff P>0,
P(a) = (n-1)(n^2-5n+2) + 4(n-4)(n^2-5n+2) a + 4(n-2)(n-3)(n-7) a^2.  Exact: both sides have degree <= 2 in a and <= 4 in n after clearing denominators; compared on a grid larger than that."""
from fractions import Fraction as F
def det_scaled(n, a, bad=0):                       # (n T'/4)*T*[ (gamma rho/n-2tau)(gamma+2tau) - 4 m tau^2/n ] / (n+1), gamma=2(n+1), m=n+2; T, T', T'' at r=1 computed from psi=1, psi'=-2, psi''=6 (f=f'=f''=0)
    w1, w2 = 1 + 2 * a, 2 * a; T = w1; T1 = (n - 1) * w1 - 2 * w2; T2 = (n - 1) * (n - 2) * w1 + 2 * (n - 1) * w2 * (-2) + w2 * (6 + bad)
    tau = T1 / T; rho = 2 * tau - T2 / T1; g = 2 * (n + 1); return (n * T1 * T / F(4 * (n + 1))) * ((g * rho / n - 2 * tau) * (g + 2 * tau) - F(4 * (n + 2)) * tau * tau / n)
def P(n, a): q = n * n - 5 * n + 2; return (n - 1) * q + 4 * (n - 4) * q * a + 4 * (n - 2) * (n - 3) * (n - 7) * a * a
pts = [(n, F(i, 3)) for n in range(3, 40) for i in range(1, 12)]
ok = sum(det_scaled(n, a) == -P(n, a) for n, a in pts); ctl = sum(det_scaled(n, a, 1) == -P(n, a) for n, a in pts)
print('det identity:', ok, 'of', len(pts), 'control', ctl)
assert ok == len(pts) and ctl == 0 and all(P(3, a) == 16 * a - 8 and P(4, a) < 0 and P(5, a) == 8 * (1 - 2 * a) * (1 + 3 * a) and P(6, a) == 8 * (5 + 8 * a - 6 * a * a) for _, a in pts)
print('D=5: P=16a-8; D=6: P<0; D=7: P=8(1-2a)(1+3a); D=8: P=8(5+8a-6a^2), zero at (4+sqrt46)/6 =', (4 + 46 ** .5) / 6, '; D>=9: all coefficients >=0, the first >0')
print('RESULT ALL CHECKS PASSED')
