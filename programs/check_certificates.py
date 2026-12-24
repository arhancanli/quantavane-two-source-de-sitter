#!/usr/bin/env python3
"""Section 7. Interval proof of two-sided bounds for Gauss-Bonnet-de Sitter holes, K = 1, r_h = 1, r_c = 1/q, W = psi + a psi^2 - lam (standard library only).
For a polynomial u on [1, R] let  Res = (gamma/n)(rho - 2 tau X/H) u - [ (r f' + f (2 - rho + 2 tau X/H)) r u' + f r^2 u'' ],  gamma = 2(n+1).
STABLE at a = am:  u > 0, u' <= 0, Res >= 0, rho >= 0, gamma - n f theta > 0 and n theta H r f' <= 2 tau X (gamma - n f theta), theta = -r u'/u,
                   at every r: no growing scalar mode for any l >= 2.   T'' >= 0 is checked too (tensor modes).
UNSTABLE at a = ap: u > 0, Res < 0 at every r: a growing mode with l = 2.
Res is enclosed by the mean value form with interval derivatives. Every number is an interval; each operation is rounded outwards by one unit in the last place."""
import json, math, sys
up, dn = (lambda v: math.nextafter(v, math.inf)), (lambda v: math.nextafter(v, -math.inf))
class I:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None): s.a = a; s.b = a if b is None else b
    def __add__(s, o):
        if isinstance(o, D): return NotImplemented
        o = o if isinstance(o, I) else I(o); return I(dn(s.a + o.a), up(s.b + o.b))
    __radd__ = __add__
    def __neg__(s): return I(-s.b, -s.a)
    def __sub__(s, o): return NotImplemented if isinstance(o, D) else s + (-(o if isinstance(o, I) else I(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if isinstance(o, D): return NotImplemented
        o = o if isinstance(o, I) else I(o); p = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b); return I(dn(min(p)), up(max(p)))
    __rmul__ = __mul__
    def __truediv__(s, o):
        if isinstance(o, D): return NotImplemented
        o = o if isinstance(o, I) else I(o)
        if o.a <= 0 <= o.b: raise ZeroDivisionError
        p = (s.a / o.a, s.a / o.b, s.b / o.a, s.b / o.b); return I(dn(min(p)), up(max(p)))
    def __rtruediv__(s, o): return I(o) / s
class D:                             # interval value v and interval derivative d with respect to x (forward differentiation)
    __slots__ = ('v', 'd')
    def __init__(s, v, d=None): s.v = v if isinstance(v, I) else I(v); s.d = d if d is not None else I(0.0)
    def __add__(s, o): o = o if isinstance(o, D) else D(o); return D(s.v + o.v, s.d + o.d)
    __radd__ = __add__
    def __neg__(s): return D(-s.v, -s.d)
    def __sub__(s, o): return s + (-(o if isinstance(o, D) else D(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): o = o if isinstance(o, D) else D(o); return D(s.v * o.v, s.v * o.d + s.d * o.v)
    __rmul__ = __mul__
    def __truediv__(s, o): o = o if isinstance(o, D) else D(o); q = s.v / o.v; return D(q, (s.d - q * o.d) / o.v)
    def __rtruediv__(s, o): return D(o) / s
def pw(x, k):                       # x > 0
    r = x if k else I(1.0)
    for _ in range(k - 1): r = r * x
    return r
def sq(x):
    if isinstance(x, D): w = sq(x.v); return D(w, x.d / (2 * w))
    return I(max(0.0, dn(math.sqrt(x.a))), up(math.sqrt(x.b)))
def dec(s): v = float(s); return I(dn(v), up(v))          # encloses the decimal number s
def horner(c, x):
    r = c[-1]
    for v in reversed(c[:-1]): r = x * r + v
    return r
def verify(n, q, a, coef, mode, maxbox=400000):
    a, R = dec(a), 1 / dec(q); g = 2 * (n + 1); m = g - n; c = [I(float(v)) for v in coef]; c1 = [k * c[k] for k in range(1, len(c))]; c2 = [k * c1[k] for k in range(1, len(c1))]
    lam = (pw(R, n - 1) + a * pw(R, n - 3) - 1 - a) / (pw(R, n + 1) - 1); mu = 1 + a - lam; A = 1 + 4 * a * lam; h = R - 1; w = 2 / h
    def at(r, x):
        rn = pw(r, n + 1); z = 4 * a * mu / rn; Y = A + z; S = sq(Y); t = I((n + 1) / 2) - I((n + 1) / 2) * A / Y; tau = (n - 1) - t; num = n * (n - 1) - 3 * t * (n - t); rho = num / tau
        X = I(n * (n + 1) / 2) * mu * r * r / (rn * S); H = m + X; f = 1 - 2 * r * r * (lam + mu / rn) / (1 + S); rf1 = 2 * f + (X - n) * 2 / n
        u, u1, u2 = horner(c, x), horner(c1, x) * w, horner(c2, x) * w * w; xh = X / H * 2
        res = (rho - tau * xh) * u * g / n - ((rf1 + f * (2 - rho + tau * xh)) * r * u1 + f * r * r * u2)
        return dict(t=t, tau=tau, num=num, X=X, H=H, f=f, rf1=rf1, u=u, ru1=r * u1, res=res, S=S)
    def dual(x): return at(1 + h * (D(x, I(1.0)) + 1) / 2, D(x, I(1.0)))
    e0, e1 = at(I(1.0), I(-1.0)), at(R, I(1.0))
    if not (e0['rf1'].a > 0 and e1['rf1'].b < 0 and mu.a > 0 and lam.a > 0): return 'ends', 0
    todo = [(-1.0, 1.0, 0)]; boxes = 0
    while todo:
        lo, hi, dep = todo.pop(); boxes += 1
        if boxes > maxbox or dep > 40: return 'not decided near x=%g' % lo, boxes
        x = I(lo, hi); mid = (lo + hi) / 2; z = dual(x); v = {k: e.v for k, e in z.items()}; f = v['f']; v['f'] = I(max(f.a, 0.0), max(f.b, 0.0))
        v['res'] = at(1 + h * (I(mid) + 1) / 2, I(mid))['res'] + z['res'].d * (x - mid)      # mean value form
        ok = v['u'].a > 0 and v['tau'].a > 0
        if ok and mode == 'unstable': ok = v['res'].b < 0
        if ok and mode == 'stable':
            G = g * v['u'] + n * v['f'] * v['ru1']            # (gamma - n f theta) u
            tt = (n - 1) * (n - 2) - (n - 4) * v['t'] - v['t'] * v['t']
            ok = v['res'].a >= 0 and v['num'].a >= 0 and v['ru1'].b <= 0 and G.a > 0 and (2 * v['tau'] * v['X'] * G + n * v['ru1'] * v['H'] * v['rf1']).a >= 0 and tt.a >= 0
        if not ok: todo += [(lo, mid, dep + 1), (mid, hi, dep + 1)]
    return 'proved', boxes
if __name__ == '__main__':
    rows = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'certificates.json')); good = 0
    for w in rows:
        s = verify(w['n'], w['q'], w['am'], w['stable'], 'stable'); u = verify(w['n'], w['q'], w['ap'], w['unstable'], 'unstable'); good += s[0] == u[0] == 'proved'; k = 2 / ((w['n'] - 1) * (w['n'] - 2))
        print('D=%d rh/rc=%s: no growing mode at a=%s (%s, %d boxes); growing l=2 mode at a=%s (%s, %d)  [%.4f, %.4f]' % (w['n'] + 2, w['q'], w['am'], s[0], s[1], w['ap'], u[0], u[1], float(w['am']) * k, float(w['ap']) * k))
    x = rows[0]; bad = [verify(x['n'], x['q'], x['ap'], x['unstable'], 'stable', 2000)[0], verify(x['n'], x['q'], x['am'], x['stable'], 'unstable', 2000)[0]]
    for x in rows[1::5]: bad += [verify(x['n'], x['q'], repr(1.01 * float(x['ap'])), x['stable'], 'stable', 3000)[0], verify(x['n'], x['q'], repr(0.99 * float(x['am'])), x['unstable'], 'unstable', 3000)[0]]
    print('controls (sides exchanged; coupling moved by one per cent across the threshold):', [b.split(' near')[0] for b in bad], '; rows proved:', good, 'of', len(rows)); assert good == len(rows) and 'proved' not in bad; print('RESULT ALL CHECKS PASSED')
