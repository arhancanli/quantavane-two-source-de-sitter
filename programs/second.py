# Second program, no code or library in common with first.py: own interval arithmetic with integers (fixed point, 2^-180, rounding outwards),
# first order system for six unknowns, Taylor method of order 18 with Picard enclosures. Standard library only.
#   r' = r^2 s,  s' = r Q/(6h),  h' = r^2 G,  G' = 2 (1 - h s^2) - (2/3) q,  q' = p,  p' = r^4 Q/h,   Q = q - 6 s r G,  B = 1 - h s^2 - s r G,  H' = 2 h s/r - G
#   at z = 0:  r^2 = h = q0 (4 - q0)/12,  s = G = p = 0,  q = q0.
# usage: second.py all | second.py piece K (one of 0..63, a test) | second.py ends
import sys, time
from fractions import Fraction as F
from math import isqrt
P = 180; ONE = 1 << P; ORDER = 18; A0, B0, PIECES = F(31, 20), F(313, 200), 64
class I:
    __slots__ = 'a', 'b'
    def __init__(s, a, b): s.a = a; s.b = b
    def __add__(s, o): return I(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return I(s.a - o.b, s.b - o.a)
    def __mul__(s, o):
        a, b, c, d = s.a, s.b, o.a, o.b
        if a >= 0 and c >= 0: return I(a * c >> P, -(-b * d >> P))
        t = (a * c, a * d, b * c, b * d); return I(min(t) >> P, -(-max(t) >> P))
    def by(s, n, m=1):
        "times the rational number n/m, m > 0"
        x, y = (s.a * n, s.b * n) if n >= 0 else (s.b * n, s.a * n); return I(x // m, -(-y // m))
    def inverse(s):
        if s.a <= 0 <= s.b: raise ZeroDivisionError
        return I(ONE * ONE // s.b, -(-ONE * ONE // s.a))
    def pos(s): return s.a > 0
    def neg(s): return s.b < 0
    def inside(s, o): return o.a <= s.a and s.b <= o.b
    def __str__(s): return '[%.6g, %.6g]' % (s.a / ONE, s.b / ONE)
def rat(q, q2=None): q2 = q if q2 is None else q2; return I(q.numerator * ONE // q.denominator, -(-q2.numerator * ONE // q2.denominator))
ZERO, UNIT = I(0, 0), I(ONE, ONE)
def conv(a, b, n):
    s = ZERO
    for i in range(n + 1): s = s + a[i] * b[n - i]
    return s
def series(Y, N):
    "Taylor coefficients 0..N of r,s,h,G,q,p and of Q, B, by recursion"
    r, s, h, G, q, p = [[y] for y in Y]; r2, sr, xi, f, Q, ih, m, r4m, r2s, r2G, B = ([] for _ in range(11)); hs = []; i0 = Y[2].inverse()
    for n in range(N + 1):
        r2.append(conv(r, r, n)); sr.append(conv(s, r, n)); xi.append(conv(sr, G, n)); hs.append(conv(h, s, n)); f.append(conv(hs, s, n))
        Q.append(q[n] - xi[n].by(6)); B.append((UNIT if n == 0 else ZERO) - f[n] - xi[n])
        if n == 0: ih.append(i0)
        else:
            t = ZERO
            for i in range(1, n + 1): t = t + h[i] * ih[n - i]
            ih.append((ZERO - t) * i0)
        m.append(conv(Q, ih, n)); r2m = [conv(r2, m, k) for k in ([n] if n else [0])]; r4m.append(r2m[0])                      # r4m holds r^2 Q/h
        if n == N: break
        k = n + 1
        r.append(conv(r2, s, n).by(1, k)); s.append(conv(r, m, n).by(1, 6 * k)); h.append(conv(r2, G, n).by(1, k))
        G.append(((UNIT if n == 0 else ZERO).by(2) - f[n].by(2) - q[n].by(2, 3)).by(1, k)); q.append(p[n].by(1, k)); p.append(conv(r2, r4m, n).by(1, k))
    return [r, s, h, G, q, p, Q, B]
def field(Y):
    r, s, h, G, q, p = Y; r2 = r * r; xi = s * r * G; Q = q - xi.by(6); m = Q * h.inverse()
    return [r2 * s, (r * m).by(1, 6), r2 * G, (UNIT - h * s * s).by(2) - q.by(2, 3), p, r2 * r2 * m]
def step(Y, h):
    "h: a Fraction. Returns the series at Y, the series on an enclosure W of the whole step, and W; None if no enclosure is found"
    T = I(0, rat(h).b); D = field(Y); W = []
    for y, d in zip(Y, D): t = T * d; g = (abs(t.a) + abs(t.b)) // 4 + (1 << 100); W.append(I(y.a + min(t.a, 0) - g, y.b + max(t.b, 0) + g))
    for _ in range(12):
        if not W[2].pos(): return None
        V = [y + T * d for y, d in zip(Y, field(W))]
        if all(v.inside(w) for v, w in zip(V, W)): return series(Y, ORDER - 1), series(W, ORDER), W
        W = [I(min(v.a, w.a) - (abs(v.b - v.a) >> 3), max(v.b, w.b) + (abs(v.b - v.a) >> 3)) for v, w in zip(V, W)]
    return None
def value(S, SW, j, t):
    "enclosure of the function number j at the times t (an interval in [0,h]): Taylor polynomial and remainder"
    v = SW[j][ORDER]
    for c in reversed(S[j]): v = v * t + c
    return v
def start(lo, hi):
    a, b = lo * (4 - lo) / 12, hi * (4 - hi) / 12                                                     # increasing in q0 for q0 < 2
    root = lambda x, up: isqrt(x.numerator * ONE * ONE // x.denominator) + (2 if up else 0)
    return [I(root(a, 0), root(b, 1)), ZERO, rat(a, b), ZERO, rat(lo, hi), ZERO]
def piece(k):
    lo, hi = A0 + (B0 - A0) * F(k, PIECES), A0 + (B0 - A0) * F(k + 1, PIECES); Y = start(lo, hi); h = F(1, 16)
    for _ in range(28):
        x = step(Y, h)
        if x is None or not (x[2][4].pos() and x[2][2].pos()): return False                           # q > 0 and h > 0 on the whole step
        Y = [value(x[0], x[1], j, rat(h)) for j in range(6)]
    r, s, hh, G, q, p = Y; xi = s * r * G; H1 = (hh * s * r.inverse()).by(2) - G
    return (UNIT - hh * s * s - xi).pos() and (q - xi.by(6)).neg() and H1.neg() and q.pos() and s.pos() and hh.pos()
def end(q0, kind, zmax=8, parts=16):
    Y = start(q0, q0); z = F(0); h = F(1, 16)
    while z < zmax:
        x = step(Y, h)
        if x is None or not (x[2][4].pos() and x[2][2].pos()): return False, z
        if z >= F(7, 4):
            for i in range(parts):
                t = rat(h * F(i, parts), h * F(i + 1, parts))
                if kind == 'B' and not value(x[0], x[1], 6, t).neg(): return False, z
                if kind == 'Q' and not value(x[0], x[1], 7, t).pos(): return False, z
        e = rat(h); Y = [value(x[0], x[1], j, e) for j in range(6)]; z += h; Q, B = value(x[0], x[1], 6, e), value(x[0], x[1], 7, e)
        if z > F(7, 4) and Y[1].pos():
            if kind == 'B' and B.neg() and Q.neg(): return True, z
            if kind == 'Q' and Q.pos() and B.pos(): return True, z
    return False, z
if __name__ == '__main__':
    t = time.time(); bad = 0; what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('all', 'piece'):
        for k in (range(PIECES) if what == 'all' else [int(sys.argv[2])]): ok = piece(k); bad += not ok; print('(A) part %d of %d: %s' % (k, PIECES, 'certified' if ok else 'NOT certified'), flush=True)
    if what in ('all', 'ends'):
        for name, q0, kind in (('(B)', A0, 'B'), ('(C)', B0, 'Q')): ok, z = end(q0, kind); bad += not ok; print('%s q0 = %s: %s, z = %.4f' % (name, q0, 'certified' if ok else 'NOT certified', z), flush=True)
        for name, q0, kind in (('(B)', B0, 'B'), ('(C)', A0, 'Q')): ok, z = end(q0, kind); bad += ok; print('control, %s with q0 = %s: %s' % (name, q0, 'accepted, FAILED' if ok else 'rejected as it must be'), flush=True)
    print('time %.1f s' % (time.time() - t)); print('RESULT ALL CHECKS PASSED' if bad == 0 and what == 'all' else 'RESULT %d PARTS NOT CERTIFIED (%s)' % (bad, what)); sys.exit(bad != 0)
