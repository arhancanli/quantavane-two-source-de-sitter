#!/usr/bin/env python3
"""Equation (14), equivalent to Theorem 2, as an identity between polynomials with all letters free, and the two polynomials of the Gauss-Bonnet case.

Letters: r, H, f, F = f', y1 = (1/T)', y2 = (1/T)'', c = n(n+1)mu/2, n.  No black hole, no Taylor series.  The eigenvalue gamma
and f'' are eliminated with equation (6) of the paper: gamma = H - n(rF - 2f)/2, r f'' = F + 2H'/n, H' = c y1.
Polynomials with rational coefficients are dictionaries {exponents: coefficient}.
"""
from fractions import Fraction as Q
V = ['r', 'H', 'f', 'F', 'y1', 'y2', 'c', 'n']; L = len(V)
class P:
    def __init__(s, t=None): s.t = {k: v for k, v in (t or {}).items() if v}
    def __add__(a, b):
        b = b if isinstance(b, P) else num(b); t = dict(a.t)
        for k, v in b.t.items(): t[k] = t.get(k, 0) + v
        return P(t)
    __radd__ = __add__
    def __neg__(a): return P({k: -v for k, v in a.t.items()})
    def __sub__(a, b): return a + (-(b if isinstance(b, P) else num(b)))
    def __rsub__(a, b): return num(b) - a
    def __mul__(a, b):
        b = b if isinstance(b, P) else num(b); t = {}
        for k, v in a.t.items():
            for l, w in b.t.items():
                m = tuple(x + y for x, y in zip(k, l)); t[m] = t.get(m, 0) + v * w
        return P(t)
    __rmul__ = __mul__
    def __pow__(a, e):
        x = num(1)
        for _ in range(e): x = x * a
        return x
    def diff(a, i): return P({k[:i] + (k[i] - 1,) + k[i + 1:]: v * k[i] for k, v in a.t.items() if k[i]})
    def zero(a): return not a.t
def num(x): return P({(0,) * L: Q(x)})
r, H, f, F, y1, y2, c, n = [P({tuple(int(i == j) for j in range(L)): Q(1)}) for i in range(L)]
half = Q(1, 2); H1 = c * y1; H2 = c * y2

def nrD(p):
    """n r d/dr of a polynomial that does not contain y2."""
    assert p.diff(5).zero()
    return n * r * (p.diff(0) + p.diff(1) * H1 + p.diff(2) * F + p.diff(4) * y2) + p.diff(3) * (n * F + 2 * H1)

def identity(wrong=0):
    gam = H - n * (r * F - 2 * f) * half + wrong * n * half               # wrong=1: K shifted by 1/2 in one place only
    if not wrong: assert nrD(gam).zero()                                    # gamma is constant along solutions of (6)
    G = H * F - 2 * H1 * f
    # g = -y1/H^2, a = -(2 gamma/n) H'/(r G).  Both sides of equation (14)
    #   -(gamma/n) r g' + (f r^2 g a)' - f r^2 g a^2 = (gamma/n) r (y2/H^2) (H F/G)^2
    # are multiplied by n^2 H^3 G^2 / gamma.
    t1 = n * r * (y2 * H - 2 * y1 * H1) * G ** 2                            # from -(gamma/n) r g'
    M = f * r * y1 * H1                                                     # f r^2 g a = (2 gamma/n) M/(H^2 G)
    # (M/(H^2 G))' n r H^3 G^2 = n r M' H G - M (2 G n r H' + H n r G')
    dM = nrD(M); dG = nrD(G)
    t2r = 2 * (dM * H * G - M * (2 * n * r * H1 * G + H * dG))              # still carries one factor r
    t3 = 4 * gam * f * y1 * H1 ** 2 * H                                     # from -f r^2 g a^2
    right = n * r * y2 * H * H ** 2 * F ** 2
    return (r * t1 + t2r + r * t3 - r * right).zero()

ok = identity(); bad = identity(1)
print('Theorem 2 as a polynomial identity in 8 letters:', ok, '; control with a wrong constant accepted:', bad)
t, N = H, n                                                                 # use the letter H for t
tau = N - 1 - t; X = (N + 1) * t - 2 * t * t                                # r tau' = X
a1 = (tau * (tau + 1) - X - (N * (N - 1) - 3 * N * t + 3 * t * t)).zero()
a2 = (tau * (tau - 1) + X - ((N - 1) * (N - 2) - (N - 4) * t - t * t)).zero()
a3 = (5 * N * N - 20 * N + 24 - (2 * N - 3) ** 2 - (N - 3) * (N - 5)).zero()
a4 = ((N - 4) ** 2 + 4 * (N - 1) * (N - 2) - (5 * N * N - 20 * N + 24)).zero()
print('Gauss-Bonnet polynomials and discriminants:', a1, a2, a3, a4)
assert ok and not bad and a1 and a2 and a3 and a4
print('RESULT ALL CHECKS PASSED')
