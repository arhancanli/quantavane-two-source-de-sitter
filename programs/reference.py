# Reference solution with 60 digits (decimal, own Taylor steps of order 50 with a tenth of the radius) of the system of the unknowns x, s, X, X1, b, g, w. No interval arithmetic, no code shared with first.cpp or second.py.
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
getcontext().prec = 60
def dec(x): x = Fr(x); return D(x.numerator) / D(x.denominator)
def series(y, lam, eta, hor, n):
    dl = 1 - lam; x, s, X, V, b, g, w = [[v] for v in y]; O = D(0); C = lambda p, q, k: sum((p[i] * q[k - i] for i in range(k + 1)), O)
    a, a2, r2, f, q, c, Vg, ab = [[] for _ in range(8)]       # a = s x
    for k in range(n + 1):
        a.append(C(s, x, k)); a2.append(C(a, a, k)); r2.append(C(x, x, k)); f.append(C(a2, X, k)); ab.append(C(a, b, k))
        if hor and k:                                             # X g' + 2 V g = w + 2 a X g - 12 a b,  X_0 = 0: coefficient of z^k
            c.append(sum((X[i] * g[k - i] for i in range(1, k + 1)), O)); m = w[k] + 2 * C(a, c, k) - 12 * ab[k] - 2 * sum((V[i] * g[k - i] for i in range(1, k + 1)), O) - sum((X[i] * (k + 1 - i) * g[k + 1 - i] for i in range(2, k + 1)), O)
            g.append(m / ((k + 2) * V[0]))                        # X_1 k g_k + 2 V_0 g_k, X_1 = V_0
        else: c.append(C(X, g, k))
        Vg.append(C(V, g, k)); xi = (lam if k == 0 else O) - f[k] - dl * b[k]; q.append(xi)
        if k == n: break
        x.append(C(a, x, k) / (k + 1))
        # s' = dl g/(6 x): series of the quotient
        if k == 0: sg = []
        sg.append((dl * g[k] / 6 - sum((x[i] * sg[k - i] for i in range(1, k + 1)), O)) / x[0]); s.append(sg[k] / (k + 1)); X.append(V[k] / (k + 1))
        V.append(((2 * lam if k == 0 else O) - dl * c[k] - 6 * xi) / (k + 1)); b.append((-2 * ab[k] - Vg[k] / 6) / (k + 1))
        if k == 0: m1, m2 = [], []
        m1.append(eta * r2[k] + xi + C(a, V, k)); m2.append(12 * b[k] - 2 * c[k]); w.append((C(g, m1, k) + C(a2, m2, k)) / (k + 1))
        if not hor: g.append((w[k] - 2 * Vg[k] + 2 * C(a, c, k) - 12 * ab[k] - sum((X[i] * (k + 1 - i) * g[k + 1 - i] for i in range(1, k + 1)), O)) / ((k + 1) * X[0]))
    return x, s, X, V, b, g, w
class Solution:
    """states at increasing numbers z (exact rationals): at(z)"""
    def __init__(s, rho, eta, order=50, part=0.1):
        s.eta = dec(eta); s.lam = dec(Fr(rho) * Fr(eta)); s.y = [D(1), D(1), D(0), D(1), D(-1), 3 * s.eta, 6 * s.eta - 12]; s.z = Fr(0); s.hor = True; s.n = order; s.part = part; s.S = None; s.R = 0.1; s.steps = 0
    def at(s, z):
        z = Fr(z)
        while True:
            if s.steps > 3000: raise ArithmeticError('no solution up to z = %g' % z)
            if s.S is None:
                s.S = series(s.y, s.lam, s.eta, s.hor, s.n); m = 0.0      # radius by the root test, in decimal numbers: a float would underflow for large z
                for c in s.S:
                    a0 = max(abs(c[k]) * D(s.R)**k for k in range(4))
                    for k in range(s.n - 4, s.n + 1):
                        if c[k] != 0 and a0 != 0: m = max(m, 10.0 ** (float((abs(c[k]) / a0).log10()) / k))
                s.R = 1 / m; s.h = Fr(s.part * s.R); s.steps += 1
            l = z - s.z
            if l <= s.h: return s.value(l)
            s.y = s.value(s.h); s.z += s.h; s.hor = False; s.S = None
    def value(s, l):
        l = dec(l); o = []
        for c in s.S:
            v = D(0)
            for t in reversed(c): v = v * l + t
            o.append(v)
        return o
if __name__ == '__main__':
    # kappa = 1: x = 1/(1-z), X = z (1-z)^2, X1 = (1-z)(1-3z), s = 1
    S = Solution(1, 1); T = Solution(1, 1, 60, 0.07); worst = 0
    for z in (Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(9, 10)):
        y = S.at(z); t = T.at(z); e = [1 / (1 - z), 1, z * (1 - z)**2, (1 - z) * (1 - 3 * z)]; worst = max([worst] + [abs(p - dec(q)) for p, q in zip(y, e)]); d = max(abs(p - q) for p, q in zip(y, t)); print('kappa = 1, z = %s: distance to the exact x, s, X, X1 at most %.1e, two orders differ by %.1e' % (z, worst, d))
    S = Solution(25, Fr('1.935')); T = Solution(25, Fr('1.935'), 60, 0.07)
    for z in (Fr(1, 10), 1, 5): y = S.at(z); t = T.at(z); print('rho 25, z = %g: steps %d, x = %.6f, two orders differ by %.1e relative' % (float(z), S.steps, y[0], max(abs(p / q - 1) for p, q in zip(y, t))))
