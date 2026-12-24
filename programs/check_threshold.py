#!/usr/bin/env python3
"""Closed threshold of the l=2 instability of Gauss-Bonnet-de Sitter holes, alpha>0, with a certified error (standard library only).
Units: x = ln(r/rm), rm = sqrt(r_h r_c) = 1, eps = ln(r_c/r_h)/2, horizons at x = -eps, +eps, x = eps z.  t = (n+1)/2 (1 - A/W'^2), tb = t(rm).
Every hole with two horizons is given by (eps, tb):  w = wb exp(-(n+1)x), wb = 2 tb/(n+1-2 tb), t = (n+1)/2 w/(1+w), S = sqrt((1+w)/(1+wb)),
 k' = K e^{2x} S, K = sinh(2 eps)/(S(-eps)-S(eps)), k = kb e^{2x} = r^2/(4 alpha), kb = K S(eps)-e^{-2 eps}/2, f = 1-2(k'-k), X = n k' t.
S-deformation with a smooth theta(x), g = 2(n+1):  R = (g/n - f th)(rho - 2 tau X/H) + d th + f(3 th + th' - th^2).
 R >= 0 on [-eps,eps]: no l=2 mode grows.  R <= 0, not identically 0: u = exp(-int th dx) has negative energy, an l=2 mode grows.
theta = sum c[k,p] eps^k z^p and tb = tc + b eps^2 + b4 eps^4 + ... are fixed order by order: R_k(z) = 0. New terms c eps^(k-1) z^p contribute c tau_c (p z^(p-1) - (p+2) z^(p+1)) to R_k.
Part 1 (exact, Q(sqrt D)[z]): R_0 = R_1 = R_2 = R_3 = 0.   Higher coefficients are rounded decimals; they need not be exact.
Part 2 (interval): tb = (that polynomial) + s dz eps^4, s = +1, -1.  R_k(z), k < N0, with interval coefficients at eps = 0; the rest by Cauchy: |R| <= M on |eps| = rad, z in [-1,1]
 (complex rectangles), so |sum_{k>=N0}| <= M (eps/rad)^N0/(1-eps/rad).  R/eps^4 > 0 for s=-1 and < 0 for s=+1, for all 0 < eps <= eps0, z in [-1,1].
 T'' > 0 and J >= 0 on the same range by intervals, so that Theorem 1 applies: no mode with any l >= 2 grows for s = -1.
Control: a changed b, and s exchanged, must fail."""
import sys, math
from fractions import Fraction as F
up, dn = (lambda v: math.nextafter(v, math.inf)), (lambda v: math.nextafter(v, -math.inf))
class I:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None): s.a = a; s.b = a if b is None else b
    def __add__(s, o): return I(dn(s.a + o.a), up(s.b + o.b))
    def __neg__(s): return I(-s.b, -s.a)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o): p = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b); return I(dn(min(p)), up(max(p)))
    def inv(s):
        if s.a <= 0 <= s.b: raise ZeroDivisionError
        return I(dn(1 / s.b), up(1 / s.a))
    def sq(s): lo = 0.0 if s.a <= 0 <= s.b else min(abs(s.a), abs(s.b)); hi = max(abs(s.a), abs(s.b)); return I(max(0.0, dn(lo * lo)), up(hi * hi))
    def mag(s): return max(abs(s.a), abs(s.b))
def fr(q): v = float(q); return I(v) if F(v) == q else I(dn(v), up(v))
def ex(a): return I(dn(dn(math.exp(a.a))), up(up(math.exp(a.b))))
class C:                                                 # complex rectangle
    __slots__ = ('x', 'y')
    def __init__(s, x, y=None): s.x = x; s.y = y if y is not None else I(0.0)
    def __add__(s, o): return C(s.x + o.x, s.y + o.y)
    def __neg__(s): return C(-s.x, -s.y)
    def __mul__(s, o): return C(s.x * o.x - s.y * o.y, s.x * o.y + s.y * o.x)
    def inv(s): d = (s.x.sq() + s.y.sq()).inv(); return C(s.x * d, -(s.y * d))
    def exp(s):                                          # |Im| < 1.5 assumed
        e = ex(s.x); y = s.y; assert y.mag() < 1.5; c = lambda v: math.cos(v); lo = 0.0 if y.a <= 0 <= y.b else min(abs(y.a), abs(y.b))
        return C(e * I(dn(dn(c(y.mag()))), min(1.0, up(up(c(lo))))), e * I(dn(dn(math.sin(y.a))), up(up(math.sin(y.b)))))
    def sqrt(s):                                         # principal branch, Re > 0 ; midpoint + mean value: |sqrt a - sqrt b| <= |a-b|/(2 sqrt(min Re))
        assert s.x.a > 0; mx, my = (s.x.a + s.x.b) / 2, (s.y.a + s.y.b) / 2; z = complex(mx, my) ** 0.5
        rad = up(math.hypot(up(s.x.b - s.x.a), up(s.y.b - s.y.a)) / 2 * (1 + 1e-12)); e = up(rad / (2 * math.sqrt(s.x.a)) * (1 + 1e-12)) + 1e-14 * (1 + abs(z)); return C(I(dn(z.real - e), up(z.real + e)), I(dn(z.imag - e), up(z.imag + e)))
    def mag(s): return up(math.hypot(s.x.mag(), s.y.mag()) * (1 + 1e-15))
class Qd:
    D = F(2)
    __slots__ = ('a', 'b')
    def __init__(s, a, b=F(0)): s.a = a; s.b = b
    def __add__(s, o): return Qd(s.a + o.a, s.b + o.b)
    def __neg__(s): return Qd(-s.a, -s.b)
    def __mul__(s, o): return Qd(s.a * o.a + s.b * o.b * Qd.D if s.b and o.b else s.a * o.a, s.a * o.b + s.b * o.a)
    def inv(s): n = s.a * s.a - s.b * s.b * Qd.D; return Qd(s.a / n, -s.b / n)
    def fl(s): return float(s.a) + float(s.b) * math.sqrt(Qd.D)
    def enc(s): r = math.sqrt(Qd.D); return fr(s.a) + fr(s.b) * I(dn(r), up(r))
class Fl(float):
    def __add__(s, o): return Fl(float(s) + float(o))
    def __neg__(s): return Fl(-float(s))
    def __mul__(s, o): return Fl(float(s) * float(o))
    def inv(s): return Fl(1 / float(s))
class P:                                                 # polynomial in z
    __slots__ = ('c',)
    def __init__(s, c): s.c = c
    def __add__(s, o):
        a, b = (s.c, o.c) if len(s.c) >= len(o.c) else (o.c, s.c); return P([a[i] + b[i] if i < len(b) else a[i] for i in range(len(a))])
    def __neg__(s): return P([-a for a in s.c])
    def __mul__(s, o):
        if not s.c or not o.c: return P([])
        r = [None] * (len(s.c) + len(o.c) - 1)
        for i, a in enumerate(s.c):
            for j, b in enumerate(o.c): v = a * b; r[i + j] = v if r[i + j] is None else r[i + j] + v
        return P(r)
    def inv(s): assert len(s.c) == 1; return P([s.c[0].inv()])
class Ser:
    __slots__ = ('c',)
    def __init__(s, c): s.c = c
    def __add__(s, o): return Ser([a + b for a, b in zip(s.c, o.c)])
    def __neg__(s): return Ser([-a for a in s.c])
    def __mul__(s, o):
        r = []
        for k in range(min(len(s.c), len(o.c))):
            v = s.c[0] * o.c[k]
            for i in range(1, k + 1): v = v + s.c[i] * o.c[k - i]
            r.append(v)
        return Ser(r)
    def inv(s):
        i0 = s.c[0].inv(); r = [i0]
        for k in range(1, len(s.c)):
            v = s.c[1] * r[k - 1]
            for j in range(2, k + 1): v = v + s.c[j] * r[k - j]
            r.append(-(i0 * v))
        return Ser(r)
class SerK:                                              # series in eps at eps = 0, coefficients polynomials in z over the scalar ring made by num
    def __init__(s, num, M): s.num = num; s.M = M; s.unit = num(F(1))
    def con(s, q): return Ser([P([s.num(F(q))])] + [P([])] * s.M)
    def cut(s, A): return Ser(A.c[:s.M])
    def eps(s, co, zp=0): return Ser([P([s.num(F(0))] * zp + [co[k]]) if k < len(co) and co[k] is not None else P([]) for k in range(s.M + 1)])
    def expz(s, c, z): return Ser([P([s.num(F(0))] * (k if z == 'z' else 0) + [s.num(F(c ** k * (1 if z == 'z' else z ** k), math.factorial(k)))]) for k in range(s.M + 1)])
    def sqrt(s, A):
        r = [P([s.unit])]; h = P([s.num(F(1, 2))])
        for k in range(1, len(A.c)):
            v = A.c[k]
            for j in range(1, k): v = v + (-(r[j] * r[k - j]))
            r.append(h * v)
        return Ser(r)
    def sh(s, A): return Ser(A.c[1:] + [P([])])           # A/eps, A_0 = 0 exactly by construction; the last coefficient is not used
class NumK:                                              # values in complex rectangles or real intervals at given eps, z
    def __init__(s, e, z, cplx): s.e = e; s.z = z; s.cplx = cplx; s.w = (lambda v: C(v)) if cplx else (lambda v: v)
    def con(s, q): return s.w(fr(F(q)))
    def cut(s, A): return A
    def eps(s, co, zp=0):
        r = s.con(0)
        for k in range(len(co) - 1, -1, -1): r = r * s.e + (s.w(co[k]) if co[k] is not None else s.con(0))
        for _ in range(zp): r = r * s.z
        return r
    def expz(s, c, z): a = s.con(c) * s.e * (s.z if z == 'z' else s.con(z)); return a.exp() if s.cplx else ex(a)
    def sqrt(s, A): return A.sqrt() if s.cplx else I(max(0.0, dn(math.sqrt(A.a))), up(math.sqrt(A.b)))
    def sh(s, A): return A * s.e.inv()
def Rfun(K, n, tbc, thc):
    """tbc[k]: coefficient of eps^k in tb.  thc[p][k]: coefficient of eps^k z^p in theta."""
    g = 2 * (n + 1); m = g - n; con = K.con; one = con(1)
    tb = K.eps(tbc); wb = con(2) * tb * (con(n + 1) + (-(con(2) * tb))).inv(); iw = (one + wb).inv(); S = lambda z: K.sqrt((one + wb * K.expz(-(n + 1), z)) * iw)
    sp, sm = S(1), S(-1); half = con(F(1, 2)); em, ep = K.expz(-2, 1), K.expz(2, 1); KK = K.sh(half * (ep + (-em))) * K.sh(sm + (-sp)).inv(); kb = KK * sp + (-(half * em)); E2 = K.expz(2, 'z'); w = wb * K.expz(-(n + 1), 'z')
    kp = KK * E2 * S('z'); f = one + (-(con(2) * (kp + (-(kb * E2))))); t = con(F(n + 1, 2)) * w * (one + w).inv(); X = con(n) * kp * t; H = con(m) + X; d = con(F(2, n)) * (X + con(-n)); tau = con(n - 1) + (-t)
    rt = con(n * (n - 1)) + con(-3 * n) * t + con(3) * t * t; Pq = rt * tau.inv() + (-(con(2) * tau * X * H.inv())); th = con(0); thx = con(0)
    for p, co in thc.items():
        th = th + K.eps(co, p)
        if p: thx = thx + K.eps([v * K.num(F(p)) if v is not None else None for v in co[1:]], p - 1) if isinstance(K, SerK) else thx + con(p) * K.eps(co[1:], p - 1)
    R = (con(F(g, n)) + (-(f * th))) * Pq + d * th + f * (con(3) * th + thx + (-(th * th)))
    return R, (rt, tau, t, kb, H)
def build(n, top):
    """order by order: exact up to order 3, floating point above"""
    c2, c1, c0 = 2 * n + 3, -n * (n + 5), 2 * n * (n - 1); disc = c1 * c1 - 4 * c2 * c0; q = math.isqrt(disc); sqr = q * q == disc; Qd.D = F(2) if sqr else F(disc)
    tc = Qd(F(-c1 - q, 2 * c2)) if sqr else Qd(F(-c1, 2 * c2), F(-1, 2 * c2)); res = None
    for ring, orders in ((Qd, range(1, 4)), (Fl, range(4, top + 1))):
        num = (lambda q: Qd(q)) if ring is Qd else (lambda q: Fl(float(q))); conv = (lambda v: v) if ring is Qd else (lambda v: Fl(v.fl()) if isinstance(v, Qd) else v)
        if res is None: tbc, thc = [tc], {}
        else: tbc, thc = [None if v is None else conv(v) for v in res[0]], {p: [None if v is None else conv(v) for v in co] for p, co in res[1].items()}
        ta = num(F(n - 1)) + (-tbc[0]); z0 = num(F(0)); vt = None
        for k in orders:
            K = SerK(num, k + 1); R = Rfun(K, n, tbc, thc)[0].c[k].c; rk = list(R) + [z0] * (k + 2 - len(R))
            for p in range(k, -1, -1):                   # top power first: z^(p+1) removed by c z^p
                c = rk[p + 1] * (ta * num(F(p + 2))).inv()
                if (k - 1 - p) % 2: c = z0
                rk[p + 1] = rk[p + 1] + (-(c * ta * num(F(p + 2))))
                if p: rk[p - 1] = rk[p - 1] + c * ta * num(F(p))
                co = thc.setdefault(p, []); co += [None] * (k - len(co)); co[k - 1] = c
            tbc += [None] * (k + 1 - len(tbc))
            if k % 2 == 0:                               # rk[0] is removed by b_k: response V_t
                if vt is None:
                    t0 = tbc[0]; N2 = num(F(n * (n - 1))) + num(F(-3 * n)) * t0 + num(F(3)) * t0 * t0; it = ta.inv(); g = 2 * (n + 1)
                    vt = num(F(g, n)) * ((num(F(-3 * n)) + num(F(6)) * t0) * it + N2 * it * it + num(F(2 * n, g)))
                b = -(rk[0] * vt.inv()); tbc[k] = b
        if ring is Qd:
            K = SerK(num, 5); R = Rfun(K, n, tbc, thc)[0]; zero = lambda p: all(v.a == 0 and v.b == 0 for v in p.c); assert all(zero(R.c[k]) for k in range(4)), 'exact part'
            t2 = list(tbc); t2[2] = t2[2] + Qd(F(1, 1000)); assert not zero(Rfun(K, n, t2, thc)[0].c[2]), 'control of the exact part'
        res = (tbc, thc)
        if ring is Qd: keep = (list(tbc), {p: list(co) for p, co in thc.items()}, vt)
    # exact elements for orders <= 3, decimals above
    r12 = lambda v: F(round(float(v) * 10 ** 6), 10 ** 6); en = lambda i, v, old: None if v is None else (old.enc() if old is not None else fr(r12(v))); old = lambda l, i: l[i] if i < len(l) else None
    tbI = [en(i, v, old(keep[0], i)) for i, v in enumerate(res[0])]; thI = {p: [en(i, v, old(keep[1].get(p, []), i)) for i, v in enumerate(co)] for p, co in res[1].items()}
    return tc, res, tbI, thI, keep[2].fl()
def circle(n, tbI, thI, rad, target):                    # proves |R| <= target on |eps| = rad, z in [-1,1]; symmetries: conjugation, (eps,z) -> (-eps,-z)
    todo = [(0.0, math.pi / 2 * 1.0000001, -1.0, 1.0)]; boxes = 0
    while todo:
        a0, a1, z0, z1 = todo.pop(); boxes += 1
        if boxes > 20000: return math.inf, boxes
        e = C(I(dn(dn(rad * math.cos(a1))) - 1e-15, up(up(rad * math.cos(a0)))), I(dn(dn(rad * math.sin(a0))) - 1e-15, up(up(rad * math.sin(min(a1, math.pi / 2)))) + 1e-15))
        try: v = Rfun(NumK(e, C(I(z0, z1)), True), n, tbI, thI)[0].mag() if a1 - a0 < 0.2 else math.inf
        except (ZeroDivisionError, AssertionError): v = math.inf
        if v <= target: continue
        if (a1 - a0) * rad * 6 > (z1 - z0) * rad: m = (a0 + a1) / 2; todo += [(a0, m, z0, z1), (m, a1, z0, z1)]
        else: m = (z0 + z1) / 2; todo += [(a0, a1, z0, m), (a0, a1, m, z1)]
    return target, boxes
def prove(n, tbI, thI, dz, s, eps0, rad, N0, target, ne=8, nz=40):
    tb = list(tbI); tb[4] = tb[4] + fr(F(dz) * s); num = fr; K = SerK(num, N0); R = Rfun(K, n, tb, thI)[0]
    if any(v.a > 0 or v.b < 0 for k in range(4) for v in R.c[k].c): return -math.inf, 0, 0, 0, False      # must contain 0 (they vanish exactly, part 1)
    M, cb = circle(n, tb, thI, rad, target)
    q = up(eps0 / rad); worst = math.inf; tail = up(up(M / rad ** 4 * q ** (N0 - 4) / (1 - q)) * (1 + 1e-12))
    for i in range(ne):
        E = I(eps0 * i / ne, up(eps0 * (i + 1) / ne))
        for j in range(nz):
            Z = I(-1 + 2 * j / nz, -1 + 2 * (j + 1) / nz); v = I(0.0)
            for k in range(N0 - 1, 3, -1):
                p = I(0.0)
                for a in reversed(R.c[k].c): p = p * Z + a
                v = v * E + p
            worst = min(worst, (v.a if s < 0 else -v.b) - tail)
    ok = True
    for i in range(1, 4 * ne + 1):                       # background conditions; for eps -> 0 they hold by continuity of t
        E = I(eps0 * (i - 1) / (4 * ne) if i > 1 else eps0 / 1e6, up(eps0 * i / (4 * ne)))
        for j in range(8):
            Z = I(-1 + j / 4, -1 + (j + 1) / 4); t = None; wb = NumK(E, Z, False).eps(tb); wb = fr(F(2)) * wb * (fr(F(n + 1)) - fr(F(2)) * wb).inv(); w = wb * ex(fr(F(-(n + 1))) * E * Z); t = fr(F(n + 1, 2)) * (I(1.0) - (I(1.0) + w).inv())
            rt = fr(F(n * (n - 1))) + fr(F(-3 * n)) * t + fr(F(3)) * t * t; ta = fr(F(n - 1)) - t; conv = fr(F((n - 1) * (n - 2))) - fr(F(n - 4)) * t - t * t; ok = ok and rt.a >= 0 and ta.a > 0 and conv.a >= 0 and t.a > 0
    return worst, tail, M, cb, ok
if __name__ == '__main__':
    import time
    # arguments: n eps0 rad N0 top target dz1,dz2,...   the smallest dz that closes for both signs is reported
    n = int(sys.argv[1]); eps0, rad, N0, top, target = float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]); t0 = time.time(); done = None
    tc, res, tbI, thI, vt = build(n, top); co = {k: float(v) for k, v in enumerate(res[0]) if v is not None and k and k % 2 == 0}
    print('D=%d tc=%.10f tb coefficients:' % (n + 2, tc.fl()), ' '.join('eps^%d %.6f' % kv for kv in co.items()), 'dV/dt=%.4f' % vt, flush=True)
    for dz in sys.argv[7].split(','):
        w = [prove(n, tbI, thI, dz, s, eps0, rad, N0, target) for s in (-1, 1)]; ok = all(v[0] > 0 and v[4] for v in w)
        print(' eps0=%g dz=%s: min signed R/eps^4 below %.4f, above %.4f; tail %.3g; |R|<=%g on |eps|=%g (%d boxes); T and 1/T convex %s: %s (%.0f s)' % (eps0, dz, w[0][0], w[1][0], w[0][1], w[0][2], rad, w[0][3], w[0][4], 'proved' if ok else 'not decided', time.time() - t0), flush=True)
        if ok: done = dz; break
    bad = list(tbI); bad[2] = bad[2] + fr(F(1, 1000)); ctl = prove(n, bad, thI, sys.argv[7].split(',')[-1], -1, eps0, rad, N0, target)[0] > 0; print('control (b changed by 0.001) accepted:', ctl)
    if done is None or ctl: print('FAILED'); sys.exit(1)
    print('THEOREM D=%d, r_h/r_c >= %.4f: no mode grows for t(rm) = tc+sum-%s eps^4, an l=2 mode grows for t(rm) = tc+sum+%s eps^4 (coefficients rounded to 6 digits from order 4)' % (n + 2, math.exp(-2 * eps0), done, done)); print('RESULT ALL CHECKS PASSED')
