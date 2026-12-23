# First program: ball arithmetic (python-flint, Arb), Taylor method of order 22 with Picard enclosures. Unknowns r(z) and H(z), equations of order two and four.
#   (H r')' = -(H''+2) r/6,   H'''' = 6 (r r'' - 2 r'^2),   at z = 0:  H = -1, H' = H''' = 0, r' = 0, H'' = q0 - 2, r^2 = q0 (4 - q0)/12.
# usage: first.py all | first.py piece K (one of 0..15, a test) | first.py ends
import sys, time
from flint import arb, ctx, fmpq
ctx.prec = 200; K = 22; A0, B0, PIECES, Z1 = fmpq(31, 20), fmpq(313, 200), 16, 1.75
def coefficients(Y, K):
    r = [Y[0], Y[1]]; H = [Y[2], Y[3], Y[4] / 2, Y[5] / 6]; iH = 1 / Y[2]
    for n in range(K):
        t = arb(0)
        for i in range(1, n + 2): t += H[i] * r[n + 2 - i] * (i * (n + 2 - i))
        for i in range(1, n + 1): t += H[i] * r[n + 2 - i] * ((n + 2 - i) * (n + 1 - i))
        for i in range(n + 1): t += ((i + 2) * (i + 1) * H[i + 2] + (2 if i == 0 else 0)) * r[n - i] / 6
        r.append(-t * iH / ((n + 2) * (n + 1)))
        s = arb(0)
        for i in range(n + 3): s += r[i] * r[n + 2 - i] * ((n + 2 - i) * (n + 1 - i) - 2 * i * (n + 2 - i))
        H.append(6 * s / ((n + 4) * (n + 3) * (n + 2) * (n + 1)))
    return r, H
def rhs(Y):
    r, v, H, H1, H2, H3 = Y; a = -(H1 * v + (H2 + 2) * r / 6) / H; return [v, a, H1, H2, H3, 6 * (r * a - 2 * v * v)]
def step(Y, h, parts):
    "encloses the solution on the whole step in W (or returns None), then the values at the end and at the centres of the parts"
    I = arb(0).union(arb(h)); W = [y + I * d * arb(1.2) for y, d in zip(Y, rhs(Y))]; W = [w + arb(0, float(w.rad()) * 0.2 + 1e-40) for w in W]
    for _ in range(12):
        if not W[2] < 0: return None
        V = [y + I * d for y, d in zip(Y, rhs(W))]
        if not all(v.is_finite() for v in V): return None
        if all(w.contains(v) for w, v in zip(W, V)): break
        W = [w.union(v + (v - v.mid()) * arb(0.2)) for w, v in zip(W, V)]
    else: return None
    r, H = coefficients(Y, K); rW, HW = coefficients(W, K)
    def ev(c, cW, der, top, t):                                   # Taylor formula for the derivative of order der, remainder from W
        s = arb(0); g = 1
        for j in range(top - 1, der - 1, -1):
            f = 1
            for i in range(der): f *= j - i
            s = s * t + c[j] * f
        for i in range(der): g *= top - i
        return s + cW[top] * g * t ** (top - der)
    at = lambda t: [ev(r, rW, 0, K, t), ev(r, rW, 1, K, t)] + [ev(H, HW, i, K + 2, t) for i in range(4)]
    return at(arb(h)), W, [(at(arb(h) * (2 * j + 1) / (2 * parts)), arb(0, h / (2 * parts))) for j in range(parts)]
def derived(Y):
    r, v, H, H1, H2, H3 = Y; s = v / (r * r); h = -r * r * H; f = h * s * s; G = 2 * h * s / r - H1; q = H2 + 2; xi = s * r * G
    return dict(r=r, s=s, h=h, H1=H1, q=q, p=H3, G=G, Q=q - 6 * xi, B=1 - f - xi)
def start(q0): return [(q0 * (4 - q0) / 12).sqrt(), arb(0), arb(-1), arb(0), q0 - 2, arb(0)]
def piece(k):
    "statement (A) for the part k of the interval of q0"
    lo, hi = A0 + (B0 - A0) * fmpq(k, PIECES), A0 + (B0 - A0) * fmpq(k + 1, PIECES); Y = start(arb(lo).union(arb(hi)))
    for _ in range(14):                                           # 14 steps of 1/8
        x = step(Y, 0.125, 1)
        if x is None or not (x[1][4] + 2 > 0 and x[1][2] < 0): return False                       # q > 0 and H < 0 on the whole step
        Y = x[0]
    d = derived(Y); return bool(d['B'] > 0 and d['Q'] < 0 and d['H1'] < 0 and d['q'] > 0 and d['s'] > 0 and d['h'] > 0)
def end(q0, kind, zmax=8.0, parts=24):
    "statement (B) for kind 'B', (C) for kind 'Q': after z = 7/4 the other function keeps its sign, and q > 0, until B < 0 (kind B) or Q > 0 (kind Q)"
    Y = start(arb(q0)); z = 0.0; h = 0.0625
    while z < zmax:
        x = step(Y, h, parts)
        if x is None: return False, z
        if not (x[1][4] + 2 > 0 and x[1][2] < 0): return False, z
        if z >= Z1:
            w = derived(x[1]); sr = w['s'] * w['r']                # derivatives of Q and B on the whole step, for the mean value form
            dQ = w['p'] + sr * w['q'] + 3 * sr * w['Q'] - 12 * sr * w['B'] - w['r'] ** 2 * w['G'] * w['Q'] / w['h']; dB = w['H1'] * w['r'] ** 2 * w['Q'] / (6 * w['h']) - 2 * sr * w['B']
            for c, half in x[2]:
                c = derived(c)
                if kind == 'B' and not c['Q'] + half * dQ < 0: return False, z
                if kind == 'Q' and not c['B'] + half * dB > 0: return False, z
        Y = x[0]; z += h; d = derived(Y)
        if z > Z1 and d['s'] > 0:
            if kind == 'B' and d['B'] < 0 and d['Q'] < 0: return True, z
            if kind == 'Q' and d['Q'] > 0 and d['B'] > 0: return True, z
    return False, z
if __name__ == '__main__':
    t = time.time(); bad = 0; what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('all', 'piece'):
        for k in (range(PIECES) if what == 'all' else [int(sys.argv[2])]): ok = piece(k); bad += not ok; print('(A) part %d of %d: %s' % (k, PIECES, 'certified' if ok else 'NOT certified'), flush=True)
    if what in ('all', 'ends'):
        for name, q0, kind in (('(B)', A0, 'B'), ('(C)', B0, 'Q')): ok, z = end(q0, kind); bad += not ok; print('%s q0 = %s: %s, z = %.4f' % (name, q0, 'certified' if ok else 'NOT certified', z), flush=True)
        for name, q0, kind in (('(B)', B0, 'B'), ('(C)', A0, 'Q')): ok, z = end(q0, kind); bad += ok; print('control, %s with q0 = %s: %s' % (name, q0, 'accepted, FAILED' if ok else 'rejected as it must be'), flush=True)
    print('time %.1f s' % (time.time() - t)); print('RESULT ALL CHECKS PASSED' if bad == 0 and what == 'all' else 'RESULT %d PARTS NOT CERTIFIED (%s)' % (bad, what)); sys.exit(bad != 0)
