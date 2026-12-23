# The bounds (18) for the threshold p* (Section 5 of the paper), first method: exact rational arithmetic. L is formula (16).
# Trial tensors phi = diag(-c+e, -c-e, c, c) on Euclidean Schwarzschild with horizon radius 1; c, e are polynomials in 1/x.
#   (L phi)_c = [ (x(x-1)c')' ]/x^2 + 4c/x^3 - 2(x-1)(2c+e)/x^3
#   (L phi)_e = [ (x(x-1)e')' ]/x^2 - 2e/x^3 - e/(x^3(x-1)) - 2(x-1)(2c+e)/x^3
#   <phi,chi> = integral from 1 to infinity of (4 c c~ + 2 e e~) x^2 dx
# With mu* the only positive eigenvalue of L:   <phi,L phi>/<phi,phi> <= mu* <= <L phi,L phi>/<phi,L phi>,   p* = sqrt(mu*).
# A polynomial in 1/x is a dictionary {n: coefficient of x^-n}.
from fractions import Fraction as F
import sys
def clean(a): return {n: v for n, v in a.items() if v != 0}
def add(*A):
    r = {}
    for a in A:
        for n, v in a.items(): r[n] = r.get(n, F(0)) + v
    return clean(r)
def mul(a, b):
    r = {}
    for n, v in a.items():
        for m, w in b.items(): r[n + m] = r.get(n + m, F(0)) + v * w
    return clean(r)
def der(a): return clean({n + 1: -n * v for n, v in a.items()})
def P(*c): return clean({n: F(v) for n, v in c})
XX = P((-2, 1), (-1, -1))                                     # x(x-1)
def L(c, g, sign=1):
    "e = (x-1) g; returns (L phi)_c, (L phi)_e.  sign = -1 changes the sign of the curvature (control)"
    e = mul(P((-1, 1), (0, -1)), g); lap = lambda a: mul(P((2, 1)), der(mul(XX, der(a)))); mix = mul(P((2, -2), (3, 2)), add(c, c, e))
    return add(lap(c), mul(P((3, 4 * sign)), c), mix), add(lap(e), mul(P((3, -2 * sign)), e), mul(P((3, -1)), g), mix)
def integral(a):
    "integral from 1 to infinity"
    if min(a) < 2: raise ValueError('not integrable')
    return sum(v / (n - 1) for n, v in a.items())
def pair(a, b): return integral(mul(P((-2, 1)), add(mul(P((0, 4)), mul(a[0], b[0])), mul(P((0, 2)), mul(a[1], b[1])))))
def quotients(c, g, sign=1):
    phi = (c, mul(P((-1, 1), (0, -1)), g)); l = L(c, g, sign); n, a, b = pair(phi, phi), pair(phi, l), pair(l, l); return n, a, b, a / n, b / a
# the tensor printed in the paper:  c = 9 x^-4 - 4 x^-5,  e = -2 (x-1) x^-4
SMALL = (P((4, 9), (5, -4)), P((4, -2)))
# two longer ones:  c = sum c_i x^(-2-i),  e = (x-1) sum e_i x^(-3-i)
def long(c, e): return P(*[(2 + i, v) for i, v in enumerate(c)]), P(*[(3 + i, v) for i, v in enumerate(e)])
LOWER = long((3, -1, -2931, 31676, -81335, 100000, -61201, 14986), (-6, 266, -1340, -6300, 20890, -21668, 7719))
UPPER = long((-421, 7566, -42000, 70465, -65710, 32437, -6429, -135), (404, -7178, 42810, -90464, 100000, -57622, 13674))
if __name__ == '__main__':
    bad = 0
    def check(ok, text):
        global bad
        bad += not ok; print(text, 'yes' if ok else 'FAILED')
    n, a, b, lo, hi = quotients(*SMALL); print('small tensor: <phi,phi> = %s, <phi,L phi> = %s, <L phi,L phi> = %s' % (n, a, b)); print('  %s = %.6f <= mu* <= %s = %.6f' % (lo, lo, hi, hi))
    check((n, a, b, lo, hi) == (F(2752, 105), F(6319, 315), F(139472, 9009), F(6319, 8256), F(697360, 903617)), '  the values printed in the paper:')
    check(F('0.8748') ** 2 < lo and hi < F('0.8785') ** 2 and lo > F(16, 27), '  0.8748 < p* < 0.8785:')
    l2, h2 = quotients(*LOWER), quotients(*UPPER); print('long tensors: %.10f <= mu* <= %.10f' % (l2[3], h2[4])); check(l2[1] > 0 and h2[1] > 0 and F('0.876154') ** 2 < l2[3] and h2[4] < F('0.876163') ** 2, '  0.876154 < p* < 0.876163:')
    q = quotients(*SMALL, sign=-1); check(not (q[1] > 0), 'control, curvature with the wrong sign: <phi,L phi> = %.3f is not positive, no bound:' % q[1])
    c = SMALL[0]; q = quotients(add(c, P((4, 1))), SMALL[1]); check(q[3] < lo and q[4] > hi, 'control, 10 x^-4 instead of 9 x^-4: other and weaker bounds %.6f, %.6f:' % (q[3], q[4]))
    print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS DID NOT PASS' % bad); sys.exit(bad != 0)
