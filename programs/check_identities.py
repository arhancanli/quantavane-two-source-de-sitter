# Exact symbolic identities behind Theorems 1 and 3 (python-flint, rational functions with integer coefficients, no floating point).
# Variables: t = z^2, p = abar^2, w = nu z, c = chi^2.  Units: l3 = 1.  Any kappa: Y = -kappa x1^2.
from flint import fmpz_mpoly_ctx, Ordering
import sys
CTX = fmpz_mpoly_ctx.get(('t', 'p', 'w', 'c'), Ordering.lex)
class R:                                                      # a rational function n/d in lowest terms
    def __init__(s, n, d=None):
        if d is None: d = CTX.constant(1)
        g = n.gcd(d)
        s.n, s.d = (n // g, d // g) if g != 0 and g != 1 else (n, d)
    @staticmethod
    def of(x): return x if isinstance(x, R) else R(CTX.constant(x))
    def __add__(s, o): o = R.of(o); return R(s.n * o.d + o.n * s.d, s.d * o.d)
    def __neg__(s): return R(-s.n, s.d)
    def __sub__(s, o): return s + (-R.of(o))
    def __rsub__(s, o): return R.of(o) - s
    def __mul__(s, o): o = R.of(o); return R(s.n * o.n, s.d * o.d)
    def __truediv__(s, o): o = R.of(o); return R(s.n * o.d, s.d * o.n)
    def __rtruediv__(s, o): return R.of(o) / s
    def __pow__(s, k): return R(s.n ** k, s.d ** k)
    __radd__ = __add__; __rmul__ = __mul__
def ddx(f, i): return R(f.n.derivative(i) * f.d - f.n * f.d.derivative(i), f.d * f.d)
bad = 0
def check(name, e, vanish=True):
    global bad
    ok = (e.n == 0) == vanish; bad += not ok
    print(('ok     ' if ok else 'FAILED ') + name + ('' if vanish else '   [control: must not vanish]'))
t, p, w, c = [R(g) for g in CTX.gens()]
k = (1 + t) * (1 + p * t) / (t * (1 + w)); K = k + c * w; Y = K - 1 - p; b = K + 2 - 2 * p; B = b + c; nu2 = w * w / t
m = 4 * (Y * (1 + p) + 4 * p) / B ** 2                        # 8 g M
s2 = 4 * (1 + p * t) ** 2 / (t * (1 + w) ** 2 * B ** 2)       # (2 g S/pi)^2
j2 = 16 * p * K ** 2 / B ** 4                                 # (4 g J)^2
e2 = c / B ** 2                                               # (Q/const)^2 at fixed nu
sig = k ** 2 * t / (1 + t) ** 2
print('-- Section 2: the variables')
check("(3)  H(r+) = 0 in the new variables", 1 / t - Y - w * (K - c) + c * w ** 2 + p * t)
check("(4)  s^2 = 4 sigma/B^2", s2 - 4 * sig / B ** 2)
check("(5)  (1+m-s^2) B^2 = K^2+8K+2cb+c^2-4 sigma", (1 + m - s2) * B ** 2 - (K ** 2 + 8 * K + 2 * c * b + c ** 2 - 4 * sig))
check("(5)  j^2/s^2 = 4pK^2/(sigma B^2)", j2 / s2 - 4 * p * K ** 2 / (sig * B ** 2))
check("     control: coefficient 7K for 8K in (5)", (1 + m - s2) * B ** 2 - (K ** 2 + 7 * K + 2 * c * b + c ** 2 - 4 * sig), False)
def c0(f): return R(f.n.compose(*CTX.gens()[:3], CTX.constant(0), ctx=CTX), f.d.compose(*CTX.gens()[:3], CTX.constant(0), ctx=CTX))
check("(7)  chi = 0: m-s^2-j^2/s^2 = 4w(1+pt)[1+pt-(1+w)(p+t)]/(t(1+w)^2 B^2)",
      c0(m - s2 - j2 / s2 - 4 * w * (1 + p * t) * (1 + p * t - (1 + w) * (p + t)) / (t * (1 + w) ** 2 * B ** 2)))
print('-- Section 4: the first law at fixed nu and l3, in the three directions t, p, c')
Dt = lambda f: t * ddx(f, 0) + w * ddx(f, 2) / 2              # t d/dt at fixed nu (w = nu sqrt t)
Dp = lambda f: ddx(f, 1); Dc = lambda f: ddx(f, 3)
h = 2 / t + w * (K - c) - 2 * c * w ** 2 - 2 * p * t          # x1^2 r+ H'(r+)
Ts = 2 * (1 - p) * h / (B * (1 + p * t)) * 2 * k * t / ((1 + t) * B)        # 4 pi T s, T = first form of (2.40)
Oj = 4 * p * K * (1 + t) / ((1 + p * t) * B ** 2)             # Omega j
E = 16 * (1 - p) * w * c / ((1 + p * t) * B ** 2)             # 8 g Phi Q
Eold = 8 * (1 - p) * w * c / B ** 2                           # the same from (2.42) and (2.45) as printed
for nm, D in (('t', Dt), ('p', Dp), ('c', Dc)):
    law = lambda X: D(m) - Ts * D(s2) / (2 * s2) - Oj * D(j2) / j2 - X * D(e2) / (2 * e2)
    check("(8)  dm = 4 pi T ds + 2 Omega dj + 8 g Phi dQ, direction " + nm, law(E))
    check("     control: Phi and Q as in (2.42), (2.45), direction " + nm, law(Eold), False)
print('-- Section 4: the extended volume')
dl = lambda f: w * ddx(f, 2)                                  # d/d ln nu at fixed t, p, c
def Vth(X):                                                   # V_th/pi, equation (10)
    return (nu2 * m + (1 + nu2) * dl(m) - Ts * (nu2 - 1 + (1 + nu2) * dl(s2) / (2 * s2)) - 2 * Oj * (nu2 - 1 + (1 + nu2) * dl(j2) / (2 * j2))
            - X * (nu2 + (1 + nu2) * dl(e2) / (2 * e2))) / 2 + nu2 / 2
CB = -2 * m + Ts + 4 * Oj + E                                # coefficient of (1+nu^2) B'/B in 2 V_3/pi
check("(11) the coefficient of U^2 B'/B in (10) is 4(1-p)w/((1+w)B)", CB - 4 * (1 - p) * w / ((1 + w) * B))
Lam = 2 - p + p * (3 - p) * t + p ** 2 * t ** 2
def F(a8=8, L=Lam):                                           # right side of (12)
    return (8 * w * L / (t * (1 + w) ** 2) + w ** 2 * k ** 2 / t * (1 + 8 * (1 - p) * t ** 2 / ((1 + t) ** 2 * (1 + p * t)))
            + c * w * (a8 * p + 2 * w / t * (k * (1 + w) + 2 * (1 - p)) + c * w * (1 + w) ** 2 / t))
true = 2 * B ** 2 * (Vth(E) - s2)
check("(12) 2B^2 (V_th/pi - s^2) = the sum of terms in Theorem 3", true - F())
check("     control: 7p for 8p in the charge term", true - F(a8=7), False)
check("     control: Lambda + 1 for Lambda", true - F(L=Lam + 1), False)
check("     control: Phi and Q as in (2.42), (2.45)", 2 * B ** 2 * (Vth(Eold) - s2) - F(), False)
check("     without charge the two agree", c0(2 * B ** 2 * (Vth(Eold) - s2) - F()))
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS FAILED' % bad); sys.exit(bad > 0)
