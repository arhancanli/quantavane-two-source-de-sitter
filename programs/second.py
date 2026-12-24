# Second program for certificate (C): numpy, many boxes at a time, own interval arithmetic, other variables than the first program.
# Units m = 1. Parameters rho = 1/r_h^2, eta = r_h^2/kappa, lam = rho*eta = 1/kappa, del = 1-lam; hatted quantities as in the text.
# Unknowns: t = x^2 (x = r/r_h), a = s r, v = 1/a, X = h/r^2, V = X', b = B/d, g = Q/(d X), y = -Y/d with Y = -p/(sr) - q.
#   t' = 2at, a' = a^2 + del g/6, v' = -1 - del g v^2/6, X' = V, V' = 2 lam - q, b' = -2ab - Vg/6, y' = v g (6 eta t + q - del y)/6, X g' = a(y + Xg - 12b) - 2Vg,
#   q = del X g + 6 xi, xi = lam - f - del b, f = a^2 X.  At the horizon t=a=v=V=1, X=0, b=-1, g=3 eta, y = 6 eta - 12.
# usage: second.py control                          controls (wrong statements must be rejected)
#        second.py cells FILE [part parts]         FILE contains the CELL lines of the first program; cells and strips are only proposals, everything is checked here again.
#                                                  The cells must cover 0 <= rho <= 25/9 without gaps. part/parts: only a part of the cells is checked, the covering always.
#        second.py some FILE                       the cells of FILE without the condition on the covering (test)
# One RESULT line; exit code 0 only if nothing is open.
import sys, time, numpy as np
np.seterr(all='ignore')
K = 20; U = 2.0**-51; TINY = 1e-290; TH = 0.5
class V:                                   # interval array
    __slots__ = ('l', 'h')
    def __init__(s, l, h=None): s.l = np.asarray(l, float); s.h = s.l if h is None else np.asarray(h, float)
def out(l, h): return V(l - np.abs(l) * U - TINY, h + np.abs(h) * U + TINY)
def add(a, b): return out(a.l + b.l, a.h + b.h)
def sub(a, b): return out(a.l - b.h, a.h - b.l)
def neg(a): return V(-a.h, -a.l)
def mul(a, b):
    p, q, r, s = a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h
    return out(np.minimum(np.minimum(p, q), np.minimum(r, s)), np.maximum(np.maximum(p, q), np.maximum(r, s)))
def inv(a):
    good = (a.l > 0) | (a.h < 0); return out(np.where(good, 1 / a.h, -np.inf), np.where(good, 1 / a.l, np.inf))
def div(a, b): return mul(a, inv(b))
def scl(c, a): return mul(V(c), a)
def mag(a): return np.maximum(np.abs(a.l), np.abs(a.h))
def cap(a, b):                             # intersection; keeps a where it is empty by rounding
    l, h = np.maximum(a.l, b.l), np.minimum(a.h, b.h); ok = l <= h; return V(np.where(ok, l, a.l), np.where(ok, h, a.h))
def dot(a, b, k):                          # sum_{i<=k} a_i b_{k-i} for interval arrays with the order as first index
    al, ah, bl, bh = a.l[:k + 1], a.h[:k + 1], b.l[k::-1] if k else b.l[:1], b.h[k::-1] if k else b.h[:1]
    p, q, r, s = al * bl, al * bh, ah * bl, ah * bh
    l, h = np.minimum(np.minimum(p, q), np.minimum(r, s)), np.maximum(np.maximum(p, q), np.maximum(r, s))
    e = (k + 6) * 2.3e-16 * np.maximum(np.abs(l), np.abs(h)).sum(0) + TINY; return V(l.sum(0) - e, h.sum(0) + e)
# first order jets in the two parameters: lists [value, d/drho, d/du]
def D(f, *a): return [f(*[x[j] for x in a]) for j in range(3)]
def dadd(a, b): return D(add, a, b)
def dsub(a, b): return D(sub, a, b)
def dscl(c, a): return [scl(c, x) for x in a]
def dmul(a, b): return [mul(a[0], b[0])] + [add(mul(a[0], b[j]), mul(a[j], b[0])) for j in (1, 2)]
def ddiv(a, b): q = div(a[0], b[0]); i = inv(b[0]); return [q] + [mul(sub(a[j], mul(q, b[j])), i) for j in (1, 2)]
def dconst(c, n): return [V(np.full(n, float(c))), V(np.zeros(n)), V(np.zeros(n))]
class Ser:                                 # power series with jet coefficients
    def __init__(s, n): s.c = [V(np.zeros((K + 1, n)), np.zeros((K + 1, n))) for _ in range(3)]
    def put(s, k, a):
        for j in range(3): s.c[j].l[k] = a[j].l; s.c[j].h[k] = a[j].h
    def get(s, k): return [V(x.l[k], x.h[k]) for x in s.c]
def con(a, b, k): return [dot(a.c[0], b.c[0], k)] + [add(dot(a.c[0], b.c[j], k), dot(a.c[j], b.c[0], k)) for j in (1, 2)]
NAMES = 'taXVbyvg'
def series(Y, P, hor, n):                  # Taylor coefficients; Y: dict of jets, P: lam, eta, del
    S = {c: Ser(n) for c in NAMES}; aux = {c: Ser(n) for c in ('a2', 'f', 'Xg', 'q', 'gv', 'W', 'G', 'Vg')}
    for c in NAMES: S[c].put(0, Y[c])
    for k in range(K + 1):
        A = aux
        if hor and k:                      # (k+2) g_k = [a(y+Xg-12b)]_k - 2 sum_{j>=1} V_j g_{k-j} - sum_{i>=2} X_i (k-i+1) g_{k-i+1};  g_k does not occur in (Xg)_k because X_0 = 0
            z = dconst(0, n); S['g'].put(k, z); A['Xg'].put(k, con(S['X'], S['g'], k)); A['W'].put(k, dsub(dadd(S['y'].get(k), A['Xg'].get(k)), dscl(12.0, S['b'].get(k))))
            r = dsub(con(S['a'], A['W'], k), dscl(2.0, con(S['V'], S['g'], k)))
            for i in range(2, k + 1): r = dsub(r, dscl(float(k - i + 1), dmul(S['X'].get(i), S['g'].get(k - i + 1))))
            S['g'].put(k, [mul(x, inv(V(np.full(n, k + 2.0)))) for x in r])
        else:
            A['Xg'].put(k, con(S['X'], S['g'], k)); A['W'].put(k, dsub(dadd(S['y'].get(k), A['Xg'].get(k)), dscl(12.0, S['b'].get(k))))
        A['a2'].put(k, con(S['a'], S['a'], k)); A['f'].put(k, con(A['a2'], S['X'], k)); A['Vg'].put(k, con(S['V'], S['g'], k))
        q = dsub(dmul(P['del'], A['Xg'].get(k)), dscl(6.0, dadd(A['f'].get(k), dmul(P['del'], S['b'].get(k)))))
        if k == 0: q = dadd(q, dscl(6.0, P['lam']))
        A['q'].put(k, q)
        if k == K: break
        A['gv'].put(k, con(S['g'], S['v'], k))
        A['G'].put(k, dsub(dadd(dscl(6.0, dmul(P['eta'], S['t'].get(k))), q), dmul(P['del'], S['y'].get(k))))
        i1 = inv(V(np.full(n, k + 1.0))); D1 = lambda r: [mul(x, i1) for x in r]; s6 = inv(V(6.0)); six = lambda r: [mul(x, s6) for x in r]
        S['t'].put(k + 1, D1(dscl(2.0, con(S['a'], S['t'], k)))); S['a'].put(k + 1, D1(dadd(A['a2'].get(k), six(dmul(P['del'], S['g'].get(k))))))
        vv = dscl(-1.0, six(dmul(P['del'], con(A['gv'], S['v'], k))));  S['v'].put(k + 1, D1(dsub(vv, dconst(1.0 if k == 0 else 0.0, n))))
        S['X'].put(k + 1, D1(S['V'].get(k))); w = dscl(-1.0, q); w = dadd(w, dscl(2.0, P['lam'])) if k == 0 else w; S['V'].put(k + 1, D1(w))
        S['b'].put(k + 1, D1(dsub(dscl(-2.0, con(S['a'], S['b'], k)), six(A['Vg'].get(k))))); S['y'].put(k + 1, D1(six(con(A['gv'], A['G'], k))))
        if not hor:                        # X_0 (k+1) g_{k+1} = [aW - 2Vg]_k - sum_{i>=1} X_i (k+1-i) g_{k+1-i}
            r = dsub(con(S['a'], A['W'], k), dscl(2.0, A['Vg'].get(k)))
            for i in range(1, k + 1): r = dsub(r, dscl(float(k + 1 - i), dmul(S['X'].get(i), S['g'].get(k + 1 - i))))
            S['g'].put(k + 1, D1(ddiv(r, S['X'].get(0))))
    return S
# weighted l1 norms: arrays (3, K+1, n) for the orders below K, and (3, n) for the rest (all orders >= K). Everything is rounded up by the factor UP.
UP = 1 + 1e-11
class No:
    def __init__(s, m, r): s.m = m; s.r = r
    def __add__(s, o): return No((s.m + o.m) * UP, (s.r + o.r) * UP)
    def __mul__(s, o):
        if not isinstance(o, No): return No(s.m * o * UP, s.r * o * UP)
        n = s.m.shape[2]; m = np.zeros((3, K + 1, n)); r = np.zeros((3, n)); pr = [(0, 0, 0), (1, 0, 1), (1, 1, 0), (2, 0, 2), (2, 2, 0)]
        for j, p, q in pr:
            a, b = s.m[p], o.m[q]
            for k in range(K + 1): m[j, k] += (a[:k + 1] * b[k::-1] if k else a[:1] * b[:1]).sum(0)
            suf = np.cumsum(b[::-1], 0)    # suf[i] = b_K + ... + b_{K-i}
            r[j] += (a[1:] * suf[:K]).sum(0) + s.r[p] * (b.sum(0) + o.r[q]) + a.sum(0) * o.r[q]
        r += m[:, K]; m[:, K] = 0; return No(m * UP * UP, r * UP * UP)
def nconst(a): m = np.zeros((3, K + 1, len(mag(a[0])))); m[0, 0], m[1, 0], m[2, 0] = [mag(x) for x in a]; return No(m, np.zeros((3, m.shape[2])))
def nser(S, w):
    m = np.stack([np.maximum(np.abs(x.l), np.abs(x.h)) * w for x in S.c]) * UP; m[:, K] = 0; return No(m, np.zeros((3, m.shape[2])))
def quot(S0, n, last):                     # series of 1/S0 up to order last
    Q = Ser(n); i0 = ddiv(dconst(1, n), S0.get(0)); Q.put(0, i0)
    for k in range(1, last + 1):
        Q.put(k, dconst(0, n)); Q.put(k, dscl(-1.0, dmul(con(S0, Q, k), i0)))
    return Q
def rest(S, P, R, hor, n):
    "bounds (3,n) for the sums over the orders >= K of |coefficient| R^k; second output: where the bounds are proved"
    w = np.cumprod(np.vstack([np.ones((1, n)), np.repeat((R * UP)[None], K, 0)]), 0) * UP; Z = {c: nser(S[c], w) for c in NAMES}; lam, eta, dl = [nconst(P[c]) for c in ('lam', 'eta', 'del')]
    unk = ['t', 'a', 'v', 'V', 'b', 'y']
    if hor:
        xh = Ser(n)
        for k in range(K): xh.put(k, S['X'].get(k + 1))
        J = quot(xh, n, K - 1); x2 = Ser(n); mm = Ser(n)
        for k in range(K): x2.put(k, con(xh, xh, k))
        for k in range(K): mm.put(k, con(x2, S['g'], k))
        Z['xh'], Z['J'], Z['m'] = nser(xh, w), nser(J, w), nser(mm, w); unk += ['xh', 'J', 'm']
    else: Z['J'] = nser(quot(S['X'], n, K - 1), w); unk += ['X', 'J', 'g']
    for c in unk:                          # first guess
        Z[c].r = 1.2 * Z[c].m[:, K - 1] + 1e-15
    done = np.zeros(n, bool); keep = None
    for it in range(8):
        if hor:
            g = Z['J'] * Z['J'] * Z['m']; Z['g'].r = g.r; X = Z['xh']; m = np.zeros_like(X.m); m[:, 1:] = X.m[:, :-1] * R * UP; r = X.r * R * UP + m[:, K]; m[:, K] = 0; Z['X'] = No(m, r)
        a, g, Vv, X = Z['a'], Z['g'], Z['V'], Z['X']; q1 = R / K * UP; a2 = a * a; Xg = X * g; q = dl * Xg + (lam + a2 * X + dl * Z['b']) * 6.0; gv = g * Z['v']; G = a * (Z['y'] + Xg + Z['b'] * 12.0); Vg = Vv * g; JJ = Z['J'] * Z['J']
        new = {'t': (a * Z['t']).r * 2 * q1, 'a': (a2 + dl * g * (1 / 6 * UP)).r * q1, 'v': (dl * gv * Z['v']).r * (q1 / 6), 'V': q.r * q1, 'b': (a * Z['b'] * 2.0 + Vg * (1 / 6 * UP)).r * q1,
               'y': (gv * (eta * Z['t'] * 6.0 + q + dl * Z['y'])).r * (q1 / 6)}
        # .r contains the orders >= K of the right side; the coefficient of order k+1 >= K of the unknown needs the orders k >= K-1: add order K-1
        def fix(e, f): return (e + f) * UP * UP
        top = {'t': (a * Z['t']).m[:, K - 1] * 2 * q1, 'a': (a2 + dl * g * (1 / 6 * UP)).m[:, K - 1] * q1, 'v': (dl * gv * Z['v']).m[:, K - 1] * (q1 / 6), 'V': q.m[:, K - 1] * q1, 'b': (a * Z['b'] * 2.0 + Vg * (1 / 6 * UP)).m[:, K - 1] * q1,
               'y': (gv * (eta * Z['t'] * 6.0 + q + dl * Z['y'])).m[:, K - 1] * (q1 / 6)}
        if hor: new['xh'], new['m'], new['J'] = Vv.r / (K + 1), (Z['xh'] * G).r / (K + 2), (Vv * JJ).r / (K + 1); top['xh'] = top['m'] = top['J'] = 0.0
        else:
            H = Z['J'] * (G + Vg * 2.0); L = Vv * JJ; new['X'], new['g'], new['J'] = Vv.r * q1, H.r * q1, L.r * q1; top['X'], top['g'], top['J'] = Vv.m[:, K - 1] * q1, H.m[:, K - 1] * q1, L.m[:, K - 1] * q1
        new = {c: fix(new[c], top[c]) for c in new}; ok = np.ones(n, bool)
        for c in unk: ok &= (new[c] <= Z[c].r).all(0) & np.isfinite(new[c]).all(0)
        cur = {c: Z[c].r.copy() for c in NAMES}
        if keep is None: keep = cur
        else:
            for c in NAMES: keep[c] = np.where(done, keep[c], cur[c])
        done |= ok
        if done.all(): break
        for c in unk: Z[c].r = np.where(done, Z[c].r, np.minimum(new[c] * (1.35 if it < 3 else 1.8) + 1e-15, 1e200))
    return keep, done
def value(S, T, z, R, names=NAMES):                     # value of the seven series on the interval z (inside [0, TH*R])
    n = len(R); th = z.h / R * UP; pw = th ** K / (1 - 0) * UP * UP; Y = {}   # rest <= sum_{k>=K} |a_k| z^k <= th^K * sum |a_k| R^k
    for c in names:
        r = []
        for j in range(3):
            C = S[c].c[j]; s = V(C.l[K - 1], C.h[K - 1])
            for k in range(K - 2, -1, -1): s = add(mul(s, z), V(C.l[k], C.h[k]))
            e = T[c][j] * pw * UP; r.append(out(s.l - e, s.h + e))
        Y[c] = r
    return Y
def start(r, u, sh, n):                    # eta = sh0 + sh1 (rho - shc) + u
    one, zero = V(np.ones(n)), V(np.zeros(n)); rho = [r, one, zero]; e = [add(add(V(sh[0]), mul(V(sh[1]), sub(r, V(sh[2])))), u), V(sh[1] * np.ones(n)), one]; lam = dmul(rho, e)
    P = {'lam': lam, 'eta': e, 'del': dsub(dconst(1, n), lam)}; Y = {c: dconst(1, n) for c in 'taVv'}; Y['X'] = dconst(0, n); Y['b'] = dconst(-1, n); Y['g'] = dscl(3.0, e); Y['y'] = dsub(dscl(6.0, e), dconst(12, n)); return P, Y
def mean(a, c, W):                         # mean value form
    s = c[0]
    for j in (1, 2): s = add(s, mul(a[j], V(-W[j - 1], W[j - 1])))
    return [cap(a[0], s), a[1], a[2]]
def observe(Y, P):
    o = {}; a = Y['a']; o['t'] = Y['t']; o['b'] = Y['b']; o['f'] = dmul(dmul(a, a), Y['X']); o['c'] = dmul(Y['X'], Y['g']); o['B'] = dmul(P['del'], Y['b']); o['N'] = dscl(-1.0, dmul(a, Y['V']))
    xi = dsub(P['lam'], dadd(o['f'], o['B'])); Q = dmul(P['del'], o['c']); o['q'] = dadd(Q, dscl(6.0, xi)); o['p'] = dmul(a, dsub(dmul(P['del'], Y['y']), o['q'])); o['y'] = Y['y']; o['V'] = Y['V']; o['a'] = a; o['Q'] = Q; o['xi'] = xi; o['P'] = dsub(dscl(6.0, dmul(dmul(P['eta'], Y['t']), a)), o['p']); return o
def pick(d, i): return {c: [V(x.l[i], x.h[i]) for x in d[c]] for c in d}
def join(old, new, m): return {c: [V(np.where(m, y.l, x.l), np.where(m, y.h, x.h)) for x, y in zip(old[c], new[c])] for c in old}
def ending(o, P, rho_h):                   # the end sets of Section 1 and 2 of the text
    v = {c: o[c][0] for c in o}; lam, eta, dl = P['lam'][0], P['eta'][0], P['del'][0]; r2 = mul(eta, v['t']); spos = v['a'].l > 0
    ge = lambda num, den: sub(scl(float(den), r2), scl(float(num), lam)).l >= 0; g4 = sub(r2, scl(4.0, v['f'])).l > 0; pq = (v['q'].l >= 0) | (v['p'].h < 0)
    E = (v['V'].l > 0) & (v['q'].h < 0) & (v['p'].h < 0) & (v['P'].l > 0)
    Pp = spos & (v['Q'].l > 0) & (v['p'].l >= 0) & (sub(v['q'], scl(4.0, lam)).l >= 0)
    Yy = spos & ((rho_h < 3) | (v['P'].l > 0)) & (v['b'].h < 0) & (v['c'].l > 0) & (v['y'].l >= 0) & ((dl.l >= 0) | (pq & ((rho_h <= 1.125) | (ge(2, 1) & g4 & (sub(lam, v['f']).l >= 0))))) & ((dl.h <= 0) | ge(2, 3))
    pp, mm = (v['b'].l > 0) & (v['c'].l > 0), (v['b'].h < 0) & (v['c'].h < 0); four = np.where(pp, sub(v['c'], scl(4.0, v['b'])).l >= 0, sub(scl(4.0, v['b']), v['c']).l >= 0)
    Bp = ((dl.h > 0) & pp) | ((dl.l < 0) & mm); Bm = ((dl.h > 0) & mm) | ((dl.l < 0) & pp); aB = V(mag(v['B']))
    Tp = ge(2, 3) & (four | ((sub(lam, aB).l >= 0) & g4 & ge(16, 9))); Tm = pq & g4 & ge(2, 1) & (sub(sub(r2, lam), add(v['f'], aB)).l >= 0)
    T = spos & (v['N'].l > 0) & (pp | mm) & (~Bp | Tp) & (~Bm | Tm); return E | Pp | Yy | T
class Batch:
    def __init__(s, r0, r1, u0, u1, sh):
        n = len(r0); s.n = n; s.sh = sh; s.r = V(r0, r1); s.u = V(u0, u1); rc, uc = 0.5 * (r0 + r1), 0.5 * (u0 + u1); s.W = [np.maximum(r1 - rc, rc - r0) * UP, np.maximum(u1 - uc, uc - u0) * UP]
        s.P, s.Y = start(s.r, s.u, sh, n); s.Pc, s.Yc = start(V(rc), V(uc), sh, n); s.hor = True
    def sub(s, i):
        s.n = int(np.sum(i)); s.sh = [x[i] for x in s.sh]; s.r = V(s.r.l[i], s.r.h[i]); s.u = V(s.u.l[i], s.u.h[i]); s.W = [x[i] for x in s.W]; s.P, s.Y, s.Pc, s.Yc = [pick(d, i) for d in (s.P, s.Y, s.Pc, s.Yc)]
    def prepare(s):
        n = s.n; two = lambda a, b: {c: [V(np.concatenate([x.l, y.l]), np.concatenate([x.h, y.h])) for x, y in zip(a[c], b[c])] for c in a}
        P, Y = two(s.P, s.Pc), two(s.Y, s.Yc); S = series(Y, P, s.hor, 2 * n); q = np.zeros(2 * n)
        for c in NAMES:
            C = mag(S[c].c[0]); a0 = np.maximum(C[:4].max(0), 1e-2)
            for k in range(K - 4, K): q = np.maximum(q, (C[k] / a0) ** (1.0 / k))
        R = 0.9 / np.maximum(q, 1e-6); R = np.minimum(R[:n], R[n:]); R = np.concatenate([R, R]); T = {c: np.zeros((3, 2 * n)) for c in NAMES}; ok = np.zeros(2 * n, bool); fac = np.ones(2 * n)
        for _ in range(7):
            t, d = rest(S, P, R * fac, s.hor, 2 * n); d = d[:n] & d[n:]; d = np.concatenate([d, d]); new = d & ~ok
            for c in NAMES: T[c] = np.where(new, t[c], T[c])
            ok |= d
            if ok.all(): break
            fac = np.where(ok, fac, fac * 0.7)
        s.S, s.T, s.R, s.good = S, T, R * fac, ok[:n]
    def at(s, z):                          # z: interval array of length n
        Y = value(s.S, s.T, V(np.concatenate([z.l, z.l]), np.concatenate([z.h, z.h])), s.R); n = s.n
        A = {c: [V(x.l[:n], x.h[:n]) for x in Y[c]] for c in Y}; C = {c: [V(x.l[n:], x.h[n:]) for x in Y[c]] for c in Y}; A = {c: mean(A[c], C[c], s.W) for c in A}; return A, C
    def t_at(s, z):                        # only t = x^2, for the box
        n = s.n; zz = V(np.concatenate([z.l, z.l]), np.concatenate([z.h, z.h])); Y = value(s.S, s.T, zz, s.R, 't')['t']; return mean([V(x.l[:n], x.h[:n]) for x in Y], [V(x.l[n:], x.h[n:]) for x in Y], s.W)[0]
    def look(s, A, C): o, oc = observe(A, s.P), observe(C, s.Pc); return {c: mean(o[c], oc[c], s.W) for c in o}
def decide(r0, r1, u0, u1, sh, steps=16):
    "for each box: decided?, side to split"
    n = len(r0); res = np.zeros(n, bool); side = np.ones(n, int); idx = np.arange(n); B = Batch(r0, r1, u0, u1, sh)
    for st in range(steps):
        B.prepare(); h = 0.5 * B.R[:B.n]; h = np.where(B.good, h, 0.0); fin = np.zeros(B.n, bool)
        for q in ((4,) if B.hor else (2, 4)):
            A, C = B.at(V(h * q / 4)); o = B.look(A, C); fin |= ending(o, B.P, B.r.h)
        w = [sum(mag(o[c][j]) for c in 'bcN') * B.W[j - 1] for j in (1, 2)]; bad = ~B.good | ~np.isfinite(o['c'][0].l + o['c'][0].h + o['f'][0].h + o['N'][0].l) | ((o['c'][0].h - o['c'][0].l > 1.5 * (.3 + mag(o['c'][0]))) & (o['b'][0].h - o['b'][0].l > 1.5 * (.3 + mag(o['b'][0]))))
        good = np.isfinite(w[0] + w[1]); side[idx[good]] = np.where(w[0] > w[1], 0, 1)[good]; res[idx[fin & B.good]] = True; go = ~fin & ~bad
        B.Y, B.Yc = A, C; B.hor = False
        if not go.any(): break
        B.sub(go); idx = idx[go]
    return res, side
def cone(b1, m1, mu1, kk, jj):             # Lemma C with numbers; returns True if some (k, j) works
    if not (b1 < 1): return False
    KK = 1.0
    for _ in range(60):
        m0 = max(1.0, m1) * np.exp(KK * b1); nm = 3 - m0 - b1
        if nm <= 2 * b1 + 1e-3: return False
        need = max(1 / (1 - b1), 2 / (nm - 2 * b1))
        if need <= KK: break
        KK = need * 1.0000001
    else: return False
    mu0 = mu1 * np.exp(-KK * b1); I = 6 / (mu0 - 1) if mu0 > 1 else 99
    if mu0 <= 4 * (1 + b1) * 1.000001 or mu1 / m1 <= 4 * (1 + b1) * 1.000001 or 3 - np.exp(I / 3) * (1 + b1 + I / 2) <= 1e-6: return False
    root = np.sqrt(mu0 - 4); good = lambda A, B, C: A > 1e-6 and B > 1e-6 and 2 * root * np.sqrt(A * B) > C + 1e-6
    for k in np.linspace(.03, .9, 30):
        if k < kk: continue
        for j in np.linspace(.01, .5, 50):
            if j < jj: continue
            a1 = 1 - k * (mu0 / (mu0 - 4) + m0 / nm) - j / nm; a2 = 1 - 3 * b1 / nm**2 - k * (m0 / nm + 3 * m0 * b1 / nm**3) - j * ((m0 + b1) / nm**2 + 3 * b1 / nm**3)
            a0 = k * m0 * max(1, 2 / nm * (1 + (m0 + 2 * b1) / nm)) + j * max(1, 4 / nm + 2 * m0 / nm**2 + 4 * b1 / nm**2)
            if good(a1, a2, a0) and good(k * a1, k * a2 - 2 / nm * (j + b1), j + k * a0) and good(j * a1, j * (1 - 3 * b1 / nm) + j * a2 - b1 * (1 + 2 * b1 / nm) - b1 * m0 * k / nm, j * a0 + b1 * m0 * k - j * (1 - 2 * b1)): return True
    return False
def strip(r0, r1, u0, u1, sh, x1):
    "for each piece: passed alone?, and its constants (beta_1, m_1, -mu_1, k, j), so that the maximum over several pieces gives common constants"
    n = len(r0); res = np.zeros(n, bool); con5 = np.full((5, n), np.inf); idx = np.arange(n); B = Batch(r0, r1, u0, u1, sh); t1 = mul(V(x1), V(x1))
    for st in range(16):
        B.prepare(); h = np.where(B.good, 0.5 * B.R[:B.n], 0.0); cross = np.zeros(B.n, bool); below = np.zeros(B.n, bool)
        for _ in range(25):
            T1 = B.t_at(V(h)); below = T1.h < t1.l; cross = T1.l > t1.h; mid = ~below & ~cross & B.good
            if not mid.any(): break
            h = np.where(mid, h * 0.93, h)
        A, C = B.at(V(h))
        if cross.any():
            i = cross & B.good; lo = np.zeros(B.n); hi = h.copy()
            for _ in range(30): z = .5 * (lo + hi); dn = B.t_at(V(z)).h < t1.l; lo = np.where(dn, z, lo); hi = np.where(dn, hi, z)
            za = lo.copy(); lo = za.copy(); hi = h.copy()
            for _ in range(30): z = .5 * (lo + hi); up = B.t_at(V(z)).l > t1.h; hi = np.where(up, z, hi); lo = np.where(up, lo, z)
            A1, C1 = B.at(V(za, hi)); o = B.look(A1, C1); P = B.P; e = P['eta'][0]; dl = P['del'][0]; a, g, Vv, b, c = A1['a'][0], A1['g'][0], A1['V'][0], o['b'][0], o['c'][0]
            tz = scl(2.0, mul(a, A1['t'][0])); fz = mul(a, add(o['xi'][0], div(o['Q'][0], V(3.0)))); bz = sub(scl(-2.0, mul(a, b)), div(mul(Vv, g), V(6.0))); cz = sub(mul(a, sub(add(A1['y'][0], c), scl(12.0, b))), mul(Vv, g)); r = div(A1['t'][2], tz)
            fe, be, ce, Be = sub(o['f'][2], mul(fz, r)), sub(b_ := o['b'][2], mul(bz, r)), sub(o['c'][2], mul(cz, r)), sub(o['B'][2], mul(mul(dl, bz), r)); f = o['f'][0]
            le = sub(div(ce, c), div(be, b)); ge = sub(div(fe, f), inv(e)); bt = div(o['B'][0], f); bte = sub(div(Be, f), mul(bt, div(fe, f))); m = div(P['lam'][0], f); mu = div(mul(e, t1), f)
            base = i & (a.l > 0) & (b.h < 0) & (c.l > 0) & (o['N'][0].l > 0) & (f.l > 0) & (le.l > 0) & ((dl.l >= 0) | (o['q'][0].l >= 0) | (o['p'][0].h < 0))
            for q in np.nonzero(base)[0]: k5 = np.array([mag(bt)[q], m.h[q], -mu.l[q], mag(ge)[q] / le.l[q] * UP, mag(bte)[q] / le.l[q] * UP]); con5[:, idx[q]] = k5; res[idx[q]] = np.isfinite(k5).all() and cone5(k5)
        go = below & B.good; B.Y, B.Yc = A, C; B.hor = False
        if not go.any(): break
        B.sub(go); idx = idx[go]; t1 = V(t1.l[go], t1.h[go])
    return res, con5
def cone5(k): return cone(k[0], k[1], -k[2], k[3], k[4])
ETAMAX = 2 * (1 + 1e-9)                    # every black hole has eta < 2 (Theorem 1)
def outside(jobs, maxdepth=18, count=None):
    "jobs: tuples (r0, r1, u0, u1, e, slope, rc, depth); returns the list of boxes that stay undecided at the greatest depth (empty = all decided)"
    work = list(jobs); left = []
    while work:
        chunk, work = work[:1500], work[1500:]; a = np.array(chunk, float).T
        if count is not None: count[0] += a.shape[1]
        ok, side = decide(a[0], a[1], a[2], a[3], [a[4], a[5], a[6]])
        for i in np.nonzero(~ok)[0]:
            c = list(a[:, i]); d = c[7] + 1
            if d > maxdepth: left.append(c); continue
            k = 0 if side[i] == 0 else 2; mid = .5 * (c[k] + c[k + 1]); A, B = c[:], c[:]; A[k + 1] = mid; B[k] = mid; A[7] = B[7] = d; work += [tuple(A), tuple(B)]
        if left: break                     # one undecided box is enough
    return left
def strips(cells, force=0, maxdepth=10, count=None):
    "cells: tuples (r0, r1, w, e, slope, rc, x1); returns for each cell: every piece passed alone?, common constants (5), Lemma C with the common constants?"
    m = len(cells); fine = [True] * m; com = np.full((5, m), -np.inf); work = []; g = 2 ** force
    for i, (r0, r1, w, e, sl, rc, x1) in enumerate(cells):
        re = np.linspace(r0, r1, g + 1); ue = np.linspace(-w, w, g + 1); re[0], re[-1], ue[0], ue[-1] = r0, r1, -w, w
        work += [(re[p], re[p + 1], ue[q], ue[q + 1], e, sl, rc, x1, i, 0) for p in range(g) for q in range(g)]
    while work:
        chunk, work = work[:1000], work[1000:]; a = np.array(chunk, float).T; 
        if count is not None: count[0] += a.shape[1]
        ok, K5 = strip(a[0], a[1], a[2], a[3], [a[4], a[5], a[6]], a[7])
        for q in range(a.shape[1]):
            c = list(a[:, q]); i = int(c[8])
            if ok[q]: com[:, i] = np.maximum(com[:, i], K5[:, q]); continue
            if c[9] >= maxdepth: fine[i] = False
            if not fine[i]: continue
            k = 0 if (c[1] - c[0]) * .6 > c[3] - c[2] else 2; mid = .5 * (c[k] + c[k + 1]); A, B = c[:], c[:]; A[k + 1] = mid; B[k] = mid; A[9] = B[9] = c[9] + 1; work += [tuple(A), tuple(B)]
    return [(fine[i], com[:, i], bool(fine[i] and np.isfinite(com[:, i]).all() and cone5(com[:, i]))) for i in range(m)]
def control():
    bad = 0; num = 0
    def say(text, got, want):
        nonlocal bad, num
        num += 1; bad += bool(got) != want; print('%-105s %s' % (text, 'as it must be' if bool(got) == want else 'WRONG'), flush=True)
    e = 1 / 1.36330187862793; box = lambda r, a, b, d: outside([(r, r, a, b, 0., 0., 0., 18 - d)]) == []
    one = lambda r, a, b, x: strips([(r, r, .5 * (b - a), .5 * (a + b), 0., r, x)], 0, 6)[0]; s = one(1.0, e - 1e-4, e + 1e-4, 2.75)
    say('strip around the hole of r_h = 1 passes with one set of constants', s[2], True); say('a strip that is too wide is rejected', strips([(1., 1., .05, e, 0., 1., 2.75)], 0, 0)[0][2], False)
    for i, v, t in ((3, .9, "|g'| = 0.9 l'"), (4, .6, "|beta'| = 0.6 l'"), (0, .5, '|beta| = 0.5'), (2, -4., 'r^2 = 4 f')): k = s[1].copy(); k[i] = v; say('cone test: %s is rejected' % t, cone5(k), False)
    say('the box of the hole itself is not declared non-flat', box(1.0, e - 1e-6, e + 1e-6, 2), False); say('a box beside the hole is declared non-flat (kappa smaller)', box(1.0, e + 1e-3, e + 2e-3, 12), True); say('a box beside the hole is declared non-flat (kappa larger)', box(1.0, e - 2e-3, e - 1e-3, 12), True)
    q = 0.76765705009210; r = 1 / q      # p*^2: kappa = 1 means eta = 1/rho = p*^2
    say('Schwarzschild at p* with its linear mode is not declared non-flat', box(r, q - 1e-6, q + 1e-6, 2), False); say('strip around Schwarzschild at p* passes (its linear mode is the only one there)', any(one(r, q - 1e-4, q + 1e-4, x)[2] for x in (2.75, 3.0, 3.25, 3.5)), True)
    say('Schwarzschild at m r_h = 1.1 p*: the linear perturbation is declared growing', box(r / 1.21, 1.21 * q - 1e-4, 1.21 * q + 1e-4, 12), True); say('Schwarzschild at m r_h = 0.9 p*: the linear perturbation is declared growing', box(r / .81, .81 * q - 1e-4, .81 * q + 1e-4, 12), True)
    B = Batch(np.ones(1), np.ones(1), np.ones(1), np.ones(1), [np.zeros(1)] * 3); good = True
    for _ in range(4): B.prepare(); good &= bool(B.good[0]); A, C = B.at(V(0.5 * B.R[:1])); o = B.look(A, C); B.Y, B.Yc = A, C; B.hor = False
    y = sub(V(np.ones(1)), o['f'][0]); y = mul(y, y); x = mul(y, o['t'][0]); print('  kappa = 1: t (1-f)^2 in [%.12f, %.12f], must contain 1' % (x.l[0], x.h[0])); say('kappa = 1: f = 1 - 1/x within the widths, and the widths are below 1e-4', good and x.l[0] <= 1 <= x.h[0] and x.h[0] - x.l[0] < 1e-4, True)
    say('kappa = 1: the enclosure of (sr) contains x', good and (lambda d: d.l[0] <= 0 <= d.h[0] and d.h[0] - d.l[0] < 1e-4)(sub(mul(o['a'][0], o['a'][0]), o['t'][0])), True)
    print('RESULT %s (%d controls, %d wrong)' % ('CONTROLS OPEN' if bad else 'CONTROLS PASSED', num, bad)); return 1 if bad else 0
def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ('control', 'cells', 'some') or (sys.argv[1] != 'control' and len(sys.argv) < 3): print('RESULT no command'); return 2
    if sys.argv[1] == 'control': return control()
    cells = []; t0 = time.time(); count = [0]; opened = []
    for line in open(sys.argv[2]):
        w = line.split()
        if w and w[0] == 'CELL' and w[-1] == 'OK': cells.append([float(w[i]) for i in (1, 2, 4, 6, 8, 10)])
    cells.sort(); n = len(cells); part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    gaps = [i for i in range(1, n) if cells[i][0] > cells[i - 1][1]]; covered = n > 0 and cells[0][0] <= 0 and cells[-1][1] >= 25 / 9 + 1e-12 and not gaps
    print('cells in the file: %d%s, covering of [0, 25/9]: %s' % (n, ', rho from %g to %g, gaps %d' % (cells[0][0], cells[-1][1], len(gaps)) if n else '', covered))
    if sys.argv[1] == 'cells' and not covered: opened.append('covering')
    sel = cells[part * n // parts:(part + 1) * n // parts]
    if not sel: opened.append('no cells')
    for s0 in range(0, len(sel), 25):
        grp = sel[s0:s0 + 25]; data = [(r0, r1, w, e, sl, .5 * (r0 + r1), x1) for r0, r1, e, sl, w, x1 in grp]; todo = list(range(len(grp)))
        for force in (0, 2, 3):            # finer pieces if the common constants are not good enough
            res = strips([data[i] for i in todo], force, 10, count); todo = [i for i, r in zip(todo, res) if not r[2]]
            if not todo: break
        for i in todo: opened.append('strip of the cell %g %g' % tuple(grp[i][:2])); print('OPEN', opened[-1])
        jobs = []
        for r0, r1, w, e, sl, rc, x1 in data:
            hw = .5 * (r1 - r0) * (1 + 1e-9); low = e + abs(sl) * hw + 1e-9; top = ETAMAX - e + abs(sl) * hw + 1e-9; p = w
            while p < low: q = min(2 * p, low); jobs.append((r0, r1, -q, -p, e, sl, rc, 0)); p = q
            p = w
            while p < top: q = min(2 * p, top); jobs.append((r0, r1, p, q, e, sl, rc, 0)); p = q
        for c in outside(jobs, 18, count): opened.append('box rho %g %g u %g %g' % tuple(c[:4])); print('OPEN', opened[-1])
        print('cells up to rho = %.4f done, boxes %d, %.0f s, %s' % (grp[-1][1], count[0], time.time() - t0, 'nothing open' if not opened else '%d OPEN' % len(opened)), flush=True)
    print('RESULT %s cells %d..%d of %d (boxes %d, %.0f s%s)' % ('NOT CERTIFIED' if opened else 'ALL CERTIFIED', part * n // parts, (part + 1) * n // parts, n, count[0], time.time() - t0, ', open: ' + '; '.join(opened[:4]) if opened else '')); return 1 if opened else 0
if __name__ == '__main__': sys.exit(main())
