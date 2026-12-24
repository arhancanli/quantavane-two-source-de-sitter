#!/usr/bin/env python3
"""D=7 (n=5), l=3 (gamma=21, m=16), Gauss-Bonnet, al>0, two horizons: no growing scalar mode, for every hole.  Interval proof in TWO local variables.
Theorem 4 (b), by Theorem 9 (ii) with s = c(X) H - 2f, c = 1/8 for X<=4.2, 1/8-7(X-4.2)/220 for 4.2<=X<=5.3, 9/100 for X>=5.3. Then Z = d + cH, d = (2/5)(X-5), H = 16+X, and the bracket is
  B = J H Z^2/(2X) - c H Z + f (4 Z + tau X H c'(X)) + 2 f^2 tau X/H,   tau = 4-t, J = (20-15t+3t^2)/(4-t)^2.
At every point of every hole 0<=t<3, 0<=f<1 and X = 5 t (r^2/(4 al) + (1-f)/2) > 5 t (1-f)/2, so f >= f0 = max(0, 1-2X/(5t)). B is bounded below over f in [f0,1] and shown > 0 for all (t, X), X>0; for X>=5.3 with y=1/X.
Control: with c = 1/8 everywhere (exponent test only) the proof must fail."""
import sys, math
from check_certificates import I, dec
def lower(t, x, part, const=False):
    tau = 4 - t; J = (20 - t * (15 - 3 * t)) / (tau * tau); J = I(max(J.a, 0.46874), max(J.b, 0.46875))          # J >= 15/32
    if part == 'far':                                    # x is y=1/X in [0, 1/5.3]; B/X^2
        y = x; c = dec('0.125') if const else dec('0.09'); h = 1 + 16 * y; z = dec('0.4') + c + (16 * c - 2) * y
        b0, b1, b2 = h * z * (J * z / 2 - c), 4 * z * y, 2 * tau * y * y / h; pos = z.a > 0
        f0 = 0.0 if t.a <= 0 or y.a <= 0 else max(0.0, (1 - 1 / (I(2.5) * I(t.a) * I(y.a))).a)
    else:                                                # B/X
        X = x; H = 16 + X
        if part == 'near' or const: b0, b1, b2, pos = H * dec('0.525') * (J * dec('0.525') / 2 - dec('0.125')), I(4.0) * dec('0.525'), 2 * tau / H, True
        else:
            c = dec('0.125') - (X - dec('4.2')) * 7 / 220; Z = dec('0.4') * (X - 5) + c * H; b0 = H * Z / X * (J * Z / (2 * X) - c); b1 = 4 * Z / X - tau * H * 7 / 220; b2 = 2 * tau / H; pos = Z.a > 0
        f0 = 0.0 if t.a <= 0 else max(0.0, (1 - I(X.b) / (I(2.5) * I(t.a))).a)
    if b1.a >= 0: v = b0 + b1 * f0 + b2 * f0 * f0
    else:                                                # quadratic in f: value at the vertex, clipped to [f0,1]
        if b2.a > 0: v = b0 - b1 * b1 / (4 * b2) if -b1.a < 2 * b2.b else b0 + b1 + b2.a * 1.0
        else: v = b0 + b1
    return pos and v.a > 0
def prove(part, x0, x1, const=False, mx=60000):
    todo = [(0.0, 3.0, x0, x1)]; n = 0
    while todo:
        t0, t1, a, b = todo.pop(); n += 1
        if n > mx: return 'not decided near t=%.4f x=%.4f' % (t0, a), n
        if lower(I(t0, t1), I(a, b), part, const): continue
        if (t1 - t0) / 3 > (b - a) / (x1 - x0): m = (t0 + t1) / 2; todo += [(t0, m, a, b), (m, t1, a, b)]
        else: m = (a + b) / 2; todo += [(t0, t1, a, m), (t0, t1, m, b)]
    return 'proved', n
if __name__ == '__main__':
    r = [prove('near', 0.0, 4.2000001), prove('mid', 4.1999999, 5.3000001), prove('far', 0.0, 0.18867926)]; print('X<=4.2:', r[0], ' 4.2<=X<=5.3:', r[1], ' X>=5.3 (y=1/X):', r[2])
    k = prove('far', 0.0, 0.18867926, True, 3000); print('control, c=1/8 for X>=5.3:', k); assert all(x[0] == 'proved' for x in r) and k[0] != 'proved'; print('RESULT ALL CHECKS PASSED')
