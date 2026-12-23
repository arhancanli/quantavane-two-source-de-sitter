# The bounds for the threshold p* (Section 5 of the paper), second method, no code in common with threshold.py.
# L = Box + 2 Riem is built from the metric f dtau^2 + dx^2/f + x^2 dOmega^2, f = 1 - 1/x: the four diagonal frame components, the rotation of the frame
# (rates kappa = f'/(2 sqrt f) and eta = sqrt f / x) and the sectional curvatures. Derivatives by exact Taylor arithmetic, integrals by Gauss-Legendre
# quadrature in w = 1/x, which is exact for polynomials up to rounding. <phi,L phi> is also computed from first derivatives only, formula (17) of the paper.
import math, sys
class T:
    "value, first and second derivative with respect to x"
    __slots__ = 'v',
    def __init__(s, a, b=0.0, c=0.0): s.v = (a, b, c)
    def __add__(s, o): o = o if isinstance(o, T) else T(o); return T(*[x + y for x, y in zip(s.v, o.v)])
    __radd__ = __add__
    def __mul__(s, o): o = o if isinstance(o, T) else T(o); a, b = s.v, o.v; return T(a[0] * b[0], a[1] * b[0] + a[0] * b[1], a[2] * b[0] + 2 * a[1] * b[1] + a[0] * b[2])
    __rmul__ = __mul__
def power(x, n): return T(x ** n, n * x ** (n - 1), n * (n - 1) * x ** (n - 2))
def tensor(c, e, n0, m0):
    "components (tau, x, theta, phi) as functions of x"
    def rho(x):
        C = sum((a * power(x, -n0 - i) for i, a in enumerate(c)), T(0.0)); E = sum((a * power(x, -m0 - i) for i, a in enumerate(e)), T(0.0)) * T(x - 1, 1.0)
        return [-1 * C + E, -1 * C + -1 * E, C, C]
    return rho
def apply_L(rho, x, curvature=1.0):
    r = rho(x); f, f1, f2 = 1 - 1 / x, 1 / x ** 2, -2 / x ** 3; kap2, eta2 = f1 * f1 / (4 * f), f / x ** 2; val = [a.v[0] for a in r]
    lap = [f * a.v[2] + (f1 + 2 * f / x) * a.v[1] for a in r]
    rot = {(0, 1): kap2, (1, 0): kap2, (1, 2): eta2, (2, 1): eta2, (1, 3): eta2, (3, 1): eta2}                                    # planes in which the frame rotates
    sec = {(0, 1): -f2 / 2, (0, 2): -f1 / (2 * x), (0, 3): -f1 / (2 * x), (1, 2): -f1 / (2 * x), (1, 3): -f1 / (2 * x), (2, 3): (1 - f) / x ** 2}    # sectional curvatures
    K = lambda i, j: sec[(min(i, j), max(i, j))]
    return [lap[i] + sum(2 * rot.get((i, j), 0) * (val[j] - val[i]) for j in range(4)) + curvature * 2 * sum(K(i, j) * val[j] for j in range(4) if j != i) for i in range(4)], val, r
def gauss(n):
    out = []
    for i in range(1, n + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(60):
            p0, p1 = 1.0, z
            for k in range(2, n + 1): p0, p1 = p1, ((2 * k - 1) * z * p1 - (k - 1) * p0) / k
            d = n * (z * p1 - p0) / (z * z - 1); dz = p1 / d; z -= dz
            if abs(dz) < 1e-16: break
        out.append((0.5 * (z + 1), 1 / ((1 - z * z) * d * d)))
    return out
NODES = gauss(24)
def quotients(rho, curvature=1.0):
    n = a = b = q = 0.0
    for w, g in NODES:
        x = 1 / w; l, v, r = apply_L(rho, x, curvature); m = g * x ** 4                                                       # x^2 dx = x^4 dw
        n += m * sum(t * t for t in v); a += m * sum(s * t for s, t in zip(l, v)); b += m * sum(t * t for t in l)
        c, e, c1, e1 = r[2].v[0], (v[0] - v[1]) / 2, r[2].v[1], (r[0].v[1] - r[1].v[1]) / 2
        q += g * x * x * ((4 / x) * (4 * c * c - e * e) - x * (x - 1) * (4 * c1 * c1 + 2 * e1 * e1) - 2 * e * e / (x * (x - 1)) - 4 * (x - 1) / x * (2 * c + e) ** 2)
    return a / n, b / a, abs(q - a) / abs(a), a
if __name__ == '__main__':
    bad = 0
    def check(ok, text):
        global bad
        bad += not ok; print(text, 'yes' if ok else 'FAILED')
    s = tensor((9, -4), (-2,), 4, 4); lo, hi, d, _ = quotients(s); print('small tensor: %.12f <= mu* <= %.12f' % (lo, hi))
    check(abs(lo - 6319 / 8256) < 1e-12 and abs(hi - 697360 / 903617) < 1e-12, '  agrees with 6319/8256 and 697360/903617:'); check(d < 1e-12, '  the form with first derivatives agrees:')
    lo2, _, d1, a1 = quotients(tensor((3, -1, -2931, 31676, -81335, 100000, -61201, 14986), (-6, 266, -1340, -6300, 20890, -21668, 7719), 2, 3))
    _, hi2, d2, a2 = quotients(tensor((-421, 7566, -42000, 70465, -65710, 32437, -6429, -135), (404, -7178, 42810, -90464, 100000, -57622, 13674), 2, 3))
    print('long tensors: %.10f <= mu* <= %.10f, so %.7f < p* < %.7f' % (lo2, hi2, lo2 ** .5, hi2 ** .5)); check(a1 > 0 < a2 and 0.876154 < lo2 ** .5 < hi2 ** .5 < 0.876163 and max(d1, d2) < 1e-6, '  0.876154 < p* < 0.876163:')
    # at most one positive eigenvalue: the form on tensors with c(3/2) = 0 is not positive; random test
    import random
    random.seed(5); worst = -9e9
    for _ in range(150):
        c = [random.uniform(-1, 1) for _ in range(5)]; e = [random.uniform(-1, 1) for _ in range(4)]; c[0] = -sum(c[i] * 1.5 ** -i for i in range(1, 5)); lo3 = quotients(tensor(c, e, 2, 3))[0]; worst = max(worst, lo3)
    check(worst <= 0, 'largest quotient of 150 random tensors with c(3/2) = 0 is %.4f, not positive:' % worst)
    x, y, _, a = quotients(s, -1.0); check(a < 0, 'control, curvature with the wrong sign: <phi,L phi> is negative, no bound:')
    x, y, _, a = quotients(tensor((1, 0, -1), (-1, 2), 2, 3)); check(not (x > 0.76), 'control, another tensor gives the weaker lower bound %.4f:' % x)
    print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS DID NOT PASS' % bad); sys.exit(bad != 0)
