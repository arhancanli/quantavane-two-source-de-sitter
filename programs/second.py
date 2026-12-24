# Second program for certificate (C): numpy, many boxes at a time, other unknowns than the first program, own arithmetic. It shares no code with first.cpp.
# Units m = 1. Parameters rho = 1/r_h^2, eta = r_h^2/kappa, lam = rho*eta = 1/kappa, del = 1-lam; hatted quantities as in the text.
# Unknowns: t = x^2 (x = r/r_h), a = s r, v = 1/a, X = h/r^2, V = X', b = B/d, g = Q/(d X), y = -Y/d with Y = -p/(sr) - q.
#   t' = 2at, a' = a^2 + del g/6, v' = -1 - del g v^2/6, X' = V, V' = 2 lam - q, b' = -2ab - Vg/6, y' = v g (6 eta t + q - del y)/6, X g' = a(y + Xg - 12b) - 2Vg,
#   q = del X g + 6 xi, xi = lam - f - del b, f = a^2 X.  At the horizon t=a=v=V=1, X=0, b=-1, g=3 eta, y = 6 eta - 12.
# Every quantity is an element of the algebra of power series in (u0,u1), |u0|,|u1| <= 1, with the norm sum |coefficients|: an array of coefficients (u0^i u1^j, i <= 5, i+j <= 7; list IJ)
# and a number r >= norm of (element - polynomial). Rounding errors and cut products go into r. The coefficients of degree i+j <= 2 (list LO) are sums c + e of two doubles;
# their products and sums use exact transformations (Dekker's product, and a splitting of the summands such that the leading parts are added without error).
# usage: second.py control                          controls (wrong statements must be rejected)
#        second.py cells FILE FIRST:LAST [part parts]    FILE contains the CELL lines of the first program; cells, centre lines and strips are only proposals, everything is checked here again.
#                                                  The cells must cover FIRST <= rho <= LAST without gaps. part/parts: only a part of the cells is checked, the covering always.
#        second.py some FILE [part parts]          the cells of FILE without the condition on the covering (test)
# One RESULT line; exit code 0 only if nothing is open.
import os, sys, time, numpy as np
np.seterr(all='ignore')
K = 26; DI, DJ = 6, 8; UP = 1 + 1e-11; EPS = 1.2e-16; TINY = 1e-280; TH = 0.22; NSUB = (2, 6)
IJ = [(i, j) for i in range(DI) for j in range(DJ - i)]; NC = len(IJ); POS = {x: n for n, x in enumerate(IJ)}
PAIR = [(p, q, POS.get((IJ[p][0] + IJ[q][0], IJ[p][1] + IJ[q][1]))) for p in range(NC) for q in range(NC)]
CUT = np.zeros((NC, NC))                   # CUT[q,p] = 1 if the product of the monomials p and q is cut
for p, q, k in PAIR: CUT[q, p] = k is None
Mp, Mq, Mr = [np.array(x) for x in zip(*[t for t in PAIR if t[2] is not None])]
LO = [n for n, (i, j) in enumerate(IJ) if i + j <= 2]; D1, D2, DH = [[n for n, (i, j) in enumerate(IJ) if t(i + j)] for t in (lambda d: d == 1, lambda d: d == 2, lambda d: d > 2)]
LP = [(x, y, LO.index(k)) for x, p in enumerate(LO) for y, q in enumerate(LO) for k in [POS.get((IJ[p][0] + IJ[q][0], IJ[p][1] + IJ[q][1]))] if k in LO]; LPp, LPq = [[t[n] for t in LP] for n in (0, 1)]
GP = np.zeros((len(LP), len(LO)))          # the 15 products that contribute to the coefficients of degree <= 2; at most 4 for one coefficient
for n, t in enumerate(LP): GP[n, t[2]] = 1
GI = np.eye(len(LO)); E2 = 5e-25           # see low_sum
def two_sum(a, b): s = a + b; t = s - a; return s, (a - (s - t)) + (b - t)
def split(a): t = 134217729.0 * a; h = t - (t - a); return h, a - h
def two_prod(a, b): p = a * b; ah, al = split(a); bh, bl = split(b); return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl
def low_sum(x, xe, y, ye, G):
    """sums over the second index and over groups (columns of G) of the products (x+xe)(y+ye), as sums of two doubles. At most 4*27 = 108 products for one result, 15*27 = 405 for all.
    q is a multiple of 2^-53 sig and the sum of 108 numbers q is below sig: it is exact. |p-q| <= 2^-53 sig <= 2^-53 512 max|p|, exact. With S = sum |x||y| over all products the remaining numbers
    have together a sum of absolute values of at most (405*512+4) 2^-53 S, and are added with a relative error of at most 120*2^-53: below 3.1e-25 S for all results together. The products xe*ye
    are below 4e-32 S. E2 = 5e-25 covers both."""
    p, t = two_prod(x, y); mx = np.abs(p).max((1, 2)); sig = np.ldexp(1.0, np.frexp(np.where(np.isfinite(mx), mx, 1.0))[1] + 8)[:, None, None]; q = (sig + p) - sig
    return two_sum(q.sum(1) @ G, (((p - q) + t) + (x * ye + xe * y)).sum(1) @ G)
NE = 8                                     # error elements: every quantity is  polynomial + sum_k L[k] e_k + rest with fixed unknown e_k of norm <= 1 (one for each unknown, renewed after every step, see renew)
ATT = ('c', 'e', 'a', 'cut', 'L', 'r', 'm', 'vr', 'Ls', 'd1', 'd2', 'mh', 'm2')
class El:                                  # c (n,NC), a = |c|, cut = norm of what is cut for each monomial of the other factor, L (n,NE), r (n), m = norm of the polynomial, vr = m without the constant term, Ls = sum |L|; d1, d2, mh, m2: norms of the parts of degree 1, 2, > 2, >= 2
    __slots__ = ATT + ('M',)
    def __init__(s, c, r, L=None, e=None):
        s.c = c; s.r = r; s.e = np.zeros((len(c), len(LO))) if e is None else e; s.a = np.abs(c); s.a[:, LO] += np.abs(s.e); s.cut = s.a @ CUT * UP; s.d1, s.d2, s.mh = [s.a[:, i].sum(1) * UP for i in (D1, D2, DH)]; s.m2 = (s.d2 + s.mh) * UP; s.vr = (s.d1 + s.m2) * UP; s.m = (s.a[:, 0] + s.vr) * UP
        s.L = np.zeros((len(c), NE)) if L is None else L; s.Ls = np.abs(s.L).sum(1) * UP; s.M = None
    def norm(s): return (s.m + s.Ls + s.r) * UP
    def pick(s, i): return El(s.c[i], s.r[i], s.L[i], s.e[i])
    def mat(s):                            # matrix of the multiplication by the polynomial
        if s.M is None: s.M = np.zeros((len(s.c), NC, NC)); s.M[:, Mp, Mr] = s.c[:, Mq]
        return s.M
class Ser:                                 # series in zhat: the same arrays with the order as second index; M: multiplication matrices with the orders reversed
    __slots__ = ATT + ('M',)
    def __init__(s, n, mat=False):
        z = lambda *a: np.zeros((n, K + 1) + a); s.c, s.a, s.cut, s.L, s.e = z(NC), z(NC), z(NC), z(NE), z(len(LO)); s.r, s.m, s.vr, s.Ls, s.d1, s.d2, s.mh, s.m2 = [z() for _ in range(8)]; s.M = z(NC, NC) if mat else None
    def put(s, k, e):
        for x in ATT: getattr(s, x)[:, k] = getattr(e, x)
        if s.M is not None: s.M[:, K - k][:, Mp, Mr] = e.c[:, Mq]
    def get(s, k):
        e = El.__new__(El); e.M = None
        for x in ATT: setattr(e, x, getattr(s, x)[:, k])
        return e
    def norms(s): return ((s.m + s.Ls + s.r) * UP).T
def const(x, n): c = np.zeros((n, NC)); c[:, 0] = x; return El(c, np.zeros(n))
def lin(*t, div=1):                        # (sum of integers times elements) / div, div a positive integer
    n = len(t[0][1].r); h = np.zeros((n, len(LO))); l = np.zeros((n, len(LO)))
    for x, e in t: p, y = two_prod(np.float64(x), e.c[:, LO]); h, z = two_sum(h, p); l = l + (z + (y + x * e.e))
    h, l = two_sum(h, l)
    if div != 1: d = np.float64(div); g = h / d; p, y = two_prod(g, d); h, l = two_sum(g, (((h - p) - y) + l) / d)      # the rest h - g d of a division is a double
    c = sum(x * e.c for x, e in t) / div; c[:, LO] = h; L = sum(x * e.L for x, e in t) / div
    r = sum(abs(x) * (e.r + (len(t) + 4) * EPS * (e.mh + e.Ls) + E2 * e.m) for x, e in t) / div; return El(c, (r + TINY) * UP, L, l)
def bound(a, b, i, j, w):                  # bound for everything that is not in the polynomial or first order in the error elements
    A, B = [{x: getattr(s, x)[:, q] for x in ATT} for s, q in ((a, i), (b, j))]; f = 1.0 if w is None else w
    r = A['r'] * (B['m'] + B['Ls'] + B['r']) + (A['m'] + A['Ls']) * B['r'] + A['vr'] * B['Ls'] + A['Ls'] * B['vr'] + A['Ls'] * B['Ls'] + (A['a'] * B['cut']).sum(2); k = A['r'].shape[1]
    r = r + (k * NC + 20) * EPS * (A['mh'] * B['m'] + A['d2'] * B['vr'] + A['d1'] * B['m2'] + A['a'][:, :, 0] * B['mh'] + A['m'] * B['Ls'] + A['Ls'] * B['m']) + E2 * A['m'] * B['m']; fa, fb = A['c'][:, :, 0] * f, B['c'][:, :, 0]
    return ((r * f).sum(1) + TINY) * UP, (fa[:, None, :] @ B['L'] + (fb * f)[:, None, :] @ A['L'])[:, 0]
def con(a, b, k, lo=0, hi=None, w=None):   # sum_{lo<=i<=hi} w_i a_i b_{k-i} (hi = k if not given); b must have matrices; w: integers
    hi = k if hi is None else hi; n = len(a.r); A = a.c[:, lo:hi + 1]; A = A if w is None else A * w[None, :, None]; c = (A.reshape(n, 1, -1) @ b.M[:, K - k + lo:K - k + hi + 1].reshape(n, -1, NC))[:, 0]
    j = slice(k - lo, k - hi - 1 if k > hi else None, -1); x, xe = a.c[:, lo:hi + 1][:, :, LO], a.e[:, lo:hi + 1]
    if w is not None: x, y = two_prod(x, w[None, :, None]); xe = xe * w[None, :, None] + y
    c[:, LO], e = low_sum(x[:, :, LPp], xe[:, :, LPp], b.c[:, j][:, :, LO][:, :, LPq], b.e[:, j][:, :, LPq], GP); r, L = bound(a, b, slice(lo, hi + 1), j, w); return El(c, r, L, e)
def one_order(e):
    o = Ser.__new__(Ser); o.M = None
    for x in ATT: setattr(o, x, getattr(e, x)[:, None])
    return o
def mul(a, b):
    if b.M is None and a.M is not None: a, b = b, a
    c = (a.c[:, None, :] @ b.mat())[:, 0]; r, L = bound(one_order(a), one_order(b), slice(0, 1), slice(0, 1), None)
    c[:, LO], e = low_sum(*[x[:, None] for x in (a.c[:, LO][:, LPp], a.e[:, LPp], b.c[:, LO][:, LPq], b.e[:, LPq])], GP); return El(c, r, L, e)
def bare(e): return El(e.c, np.zeros_like(e.r), None, e.e)
def inv(a):                                # Newton for the polynomial, first order in the error elements, then the Neumann bound for the rest
    n = len(a.r); p = const(1 / a.c[:, 0], n); one = const(1.0, n)
    for _ in range(5): p = bare(mul(p, bare(lin((2.0, one), (-1.0, mul(bare(a), p))))))
    p = El(p.c, p.r, -a.L * p.c[:, :1]**2, p.e); e = lin((1.0, one), (-1.0, mul(a, p))).norm(); return El(p.c, np.where(e < 0.9, (p.m + p.Ls) * e / (1 - e) * UP * UP + TINY, np.inf), p.L, p.e)
def renew(Y):                              # new error elements for a state: errors D q d e' with q nearly orthogonal (QR of the old errors, longest first), so that they follow the linearized flow
    Yl = [Y[c] for c in NAMES]; n = len(Yl[0].r); err = np.array([e.Ls + e.r for e in Yl]); D = 2.0 ** np.ceil(np.log2(np.maximum(err, 1e-200))); A = np.array([e.L.T for e in Yl]) / D[:, None]; r = np.array([e.r for e in Yl]) / D
    fin = np.isfinite(A).all((0, 1)) & np.isfinite(r).all(0); A = np.where(fin, A, 0.0); r0 = np.where(fin, r, 0.0); order = np.argsort(-(A**2).sum(0), 0); As = np.take_along_axis(A, order[None], 1).transpose(2, 0, 1)
    q = np.linalg.qr(As)[0]; q = np.where(np.isfinite(q), q, 0.0); qt = q.transpose(0, 2, 1); size = np.abs(As).sum(2) + r0.T                                    # v = L e + rest = q (q^T v) + (1 - q q^T) v; no property of q is assumed
    d = (np.abs(qt @ As).sum(2) + (np.abs(qt) @ r0.T[:, :, None])[:, :, 0] + 1e-14 * (np.abs(qt) @ size[:, :, None])[:, :, 0]) * UP; E = np.abs(np.eye(NE) - q @ qt) + 1e-14; t = (E @ size[:, :, None])[:, :, 0].T * D; Ln = q * d[:, None, :] * D.T[:, :, None]
    return {c: El(e.c, np.where(fin, (t[i] + 10 * EPS * np.abs(Ln[:, i]).sum(1) + TINY) * UP, np.inf), Ln[:, i], e.e) for i, (c, e) in enumerate(zip(NAMES, Yl))}
NAMES = 'taXVbyvg'
def join(Y):                               # v = 1/a holds for the solution: the enclosure of v is replaced by the inverse of the enclosure of a (where it exists), otherwise the error of v a - 1 grows like 1/a and spoils y and g
    v = inv(Y['a']); o = Y['v']; i = np.isfinite(v.r) & np.isfinite(v.L).all(1); p = lambda x, y: np.where(i[:, None] if x.ndim == 2 else i, x, y); return dict(Y, v=El(p(v.c, o.c), p(v.r, o.r), p(v.L, o.L), p(v.e, o.e)))
WEIGHT = dict(t=0, a=1, X=-2, V=-1, b=0, y=0, v=-1, g=2)
def pw(c, k): return {0: 1.0, 1: c, 2: c * c, -1: 1 / c, -2: (1 / c) * (1 / c)}[k]        # exact for powers of two
def unit(Y, c):                            # change of the unit of zhat by powers of two c: the equations stay the same, the factors are exact; all tests are signs or ratios that do not change
    return {n: Y[n] if WEIGHT[n] == 0 else El(*[x * pw(c[:, None] if x.ndim == 2 else c, WEIGHT[n]) for x in (Y[n].c, Y[n].r, Y[n].L, Y[n].e)]) for n in NAMES}
def series(Y, P, hor, n):                  # Taylor coefficients in zhat
    S = {c: Ser(n, c in 'tavXbg') for c in NAMES}; A = {c: Ser(n, c in 'WG') for c in ('a2', 'f', 'Xg', 'q', 'gv', 'W', 'G', 'Vg', 'dg')}
    for c in NAMES: S[c].put(0, Y[c])
    iX = None if hor else inv(Y['X']); zero = const(0.0, n)
    def shifted(k, i0):                    # sum_{i>=i0} X_i (k+1-i) g_{k+1-i}, i <= k
        if i0 > k: return zero
        i = np.arange(i0, k + 1); return con(S['X'], S['g'], k + 1, i0, k, k + 1.0 - i)
    for k in range(K + 1):
        if hor and k:                      # (k+2) g_k = [a(y+Xg-12b)]_k - 2 sum_{j>=1} V_j g_{k-j} - sum_{i>=2} X_i (k-i+1) g_{k-i+1};  g_k does not occur in (Xg)_k because X_0 = 0
            A['Xg'].put(k, con(S['X'], S['g'], k, 1)); A['W'].put(k, lin((1.0, S['y'].get(k)), (1.0, A['Xg'].get(k)), (-12.0, S['b'].get(k))))
            S['g'].put(k, lin((1.0, con(S['a'], A['W'], k)), (-2.0, con(S['V'], S['g'], k, 1)), (-1.0, shifted(k, 2)), div=k + 2))
        else: A['Xg'].put(k, con(S['X'], S['g'], k)); A['W'].put(k, lin((1.0, S['y'].get(k)), (1.0, A['Xg'].get(k)), (-12.0, S['b'].get(k))))
        A['a2'].put(k, con(S['a'], S['a'], k)); A['f'].put(k, con(A['a2'], S['X'], k)); A['Vg'].put(k, con(S['V'], S['g'], k))
        q = [(1.0, mul(P['del'], A['Xg'].get(k))), (-6.0, A['f'].get(k)), (-6.0, mul(P['del'], S['b'].get(k)))]; A['q'].put(k, lin(*(q + ([(6.0, P['lam'])] if k == 0 else []))))
        if k == K: break
        d = k + 1; A['dg'].put(k, mul(P['del'], S['g'].get(k))); A['gv'].put(k, con(S['g'], S['v'], k)); one = const(1.0 if k == 0 else 0.0, n)
        A['G'].put(k, lin((6.0, mul(P['eta'], S['t'].get(k))), (1.0, A['q'].get(k)), (-1.0, mul(P['del'], S['y'].get(k)))))
        S['t'].put(k + 1, lin((2.0, con(S['a'], S['t'], k)), div=d)); S['a'].put(k + 1, lin((6.0, A['a2'].get(k)), (1.0, A['dg'].get(k)), div=6 * d)); S['v'].put(k + 1, lin((-1.0, mul(P['del'], con(A['gv'], S['v'], k))), (-6.0, one), div=6 * d))
        S['X'].put(k + 1, lin((1.0, S['V'].get(k)), div=d)); S['V'].put(k + 1, lin((-1.0, A['q'].get(k)), (2.0 if k == 0 else 0.0, P['lam']), div=d)); S['b'].put(k + 1, lin((-12.0, con(S['a'], S['b'], k)), (-1.0, A['Vg'].get(k)), div=6 * d)); S['y'].put(k + 1, lin((1.0, con(A['gv'], A['G'], k)), div=6 * d))
        if not hor: S['g'].put(k + 1, mul(iX, lin((1.0, con(S['a'], A['W'], k)), (-2.0, A['Vg'].get(k)), (-1.0, shifted(k, 1)), div=d)))         # X_0 (k+1) g_{k+1} = [aW - 2Vg]_k - sum_{i>=1} X_i (k+1-i) g_{k+1-i}
    return S, iX
TOE = np.arange(K)[None, :] - np.arange(K)[:, None]; TOE = np.where(TOE < 0, K, TOE)      # b_{k-i}; index K: zero
class No:                                  # weighted norms: m[k] >= |a_k| R^k for k < K, r >= sum over the orders >= K
    def __init__(s, m, r): s.m = m; s.r = r
    def __add__(s, o): return No((s.m + o.m) * UP, (s.r + o.r) * UP)
    def __mul__(s, o):
        if not isinstance(o, No): return No(s.m * o * UP, s.r * o * UP)
        a, b = s.m, o.m; m = (a.T[:, None, :] @ np.vstack([b, 0 * b[:1]]).T[:, TOE])[:, 0].T      # sums of at most 26 nonnegative products
        suf = np.cumsum(b[::-1], 0); r = (a[1:] * suf[:K - 1]).sum(0) + s.r * (b.sum(0) + o.r) + a.sum(0) * o.r; return No(m * UP, r * UP * UP)   # a_i with b_j, i+j >= K
    def top(s): return (s.m[K - 1] + s.r) * UP                                   # orders >= K-1: needed for a_{k+1} = F_k/(k+1), k+1 >= K
def quot(S0, i0, n):                       # norms of the series 1/S0 up to order K-1
    Q = Ser(n, True); Q.put(0, i0)
    for k in range(1, K): Q.put(k, mul(i0, lin((-1.0, con(S0, Q, k, 1)))))
    return Q
def tail_data(S, P, iX, hor, n):
    N = {c: S[c].norms() for c in NAMES}
    if hor:
        xh = Ser(n, True); x2 = Ser(n); N['mm'] = np.zeros((K + 1, n))
        for k in range(K): xh.put(k, S['X'].get(k + 1))
        for k in range(K): x2.put(k, con(xh, xh, k))
        for k in range(K): N['mm'][k] = con(x2, S['g'], k).norm()
        J = quot(xh, inv(xh.get(0)), n); N['xh'] = xh.norms()
    else: J = quot(S['X'], iX, n)
    N['J'] = J.norms(); N['P'] = [P[c].norm() for c in ('lam', 'eta', 'del')]; return N
def rest(N, R, hor, n):
    "bounds for the sums over the orders >= K of norm(coefficient) R^k; second output: where they are proved (self-map argument of the text)"
    w = np.cumprod(np.vstack([np.ones((1, n)), np.repeat((R * UP)[None], K - 1, 0)]), 0) * UP; ser = lambda m: No(m[:K] * w * UP, np.zeros(n)); one = lambda x: No(np.vstack([x[None], np.zeros((K - 1, n))]), np.zeros(n))
    Z = {c: ser(N[c]) for c in NAMES}; lam, eta, dl = [one(x) for x in N['P']]; Z['J'] = ser(N['J']); unk = ['t', 'a', 'v', 'V', 'b', 'y', 'J'] + (['xh', 'mm'] if hor else ['X', 'g'])
    if hor: Z['xh'], Z['mm'] = ser(N['xh']), ser(N['mm'])
    fl = {c: Z[c].m[:4].max(0) for c in unk}
    for c in unk: Z[c].r = 1.2 * Z[c].m[K - 1] + 1e-15 * fl[c] + 1e-250
    done = np.zeros(n, bool); keep = {c: np.full(n, np.inf) for c in NAMES}; q1 = R / K * UP
    for it in range(11):
        JJ = Z['J'] * Z['J']
        if hor:
            Z['g'].r = (JJ * Z['mm']).r; X = Z['xh']; m = np.zeros_like(X.m); m[1:] = X.m[:-1] * R * UP; Z['X'] = No(m, (X.r + X.m[K - 1]) * R * UP * UP)
        a, g, Vv, X = Z['a'], Z['g'], Z['V'], Z['X']; a2 = a * a; Xg = X * g; q = dl * Xg + (lam + a2 * X + dl * Z['b']) * 6.0; gv = g * Z['v']; G = a * (Z['y'] + Xg + Z['b'] * 12.0); Vg = Vv * g; L = Vv * JJ; s6 = 1 / 6 * UP
        new = {'t': (a * Z['t']).top() * 2 * q1, 'a': (a2 + dl * g * s6).top() * q1, 'v': (dl * gv * Z['v']).top() * (q1 / 6), 'V': q.top() * q1, 'b': (a * Z['b'] * 2.0 + Vg * s6).top() * q1, 'y': (gv * (eta * Z['t'] * 6.0 + q + dl * Z['y'])).top() * (q1 / 6)}
        if hor: new['xh'], new['mm'], new['J'] = Vv.r / (K + 1), (Z['xh'] * G).r / (K + 2), L.r / (K + 1)
        else: new['X'], new['g'], new['J'] = Vv.top() * q1, (Z['J'] * (G + Vg * 2.0)).top() * q1, L.top() * q1
        new = {c: new[c] * UP * UP for c in new}; ok = np.ones(n, bool)
        for c in unk: ok &= (new[c] <= Z[c].r) & np.isfinite(new[c])
        ok &= ~done
        for c in NAMES: keep[c] = np.where(ok, Z[c].r, keep[c])
        done |= ok
        if done.all(): break
        for c in unk: Z[c].r = np.minimum(new[c] * (1.35 if it < 3 else 1.8) + 1e-15 * fl[c] + 1e-250, 1e200)
    return keep, done
class Flow:                                # a batch of boxes: rho = rm +- hr, eta = centre line(rho) + vm +- hv
    def __init__(s, r0, r1, v0, v1, cur):  # cur: rows rc, e0, e1, e2, e3
        n = len(r0); s.n = n; s.r0, s.r1, s.v0, s.v1, s.cur = r0, r1, v0, v1, cur; rm, vm = .5 * (r0 + r1), .5 * (v0 + v1); hr = np.maximum(r1 - rm, rm - r0) * UP + np.where(r1 > r0, 4e-16 * np.abs(rm), 0); hv = np.maximum(v1 - vm, vm - v0) * UP + np.where(v1 > v0, 4e-16 * np.abs(vm), 0); s.hv = hv; s.R0 = np.full(n, 0.1); s.z = 0.0; s.unit = np.ones(n)
        s.th = np.minimum(0.4, TH * (np.maximum(hv, 1e-13) / 1e-11) ** (1.0 / K))      # length of a step as a part of R: shorter for narrow boxes, the cut of the series is of size th^K
        rho, v = const(rm, n), const(vm, n); rho.c[:, POS[1, 0]] = hr; v.c[:, POS[0, 1]] = hv; rho, v = El(rho.c, rho.r), El(v.c, v.r); t = lin((1.0, rho), (-1.0, const(cur[0], n))); e = const(cur[4], n)
        for i in (3, 2, 1): e = lin((1.0, mul(e, t)), (1.0, const(cur[i], n)))
        s.line = e; e = lin((1.0, e), (1.0, v)); lam = mul(rho, e); one = const(1.0, n); s.P = {'rho': rho, 'lam': lam, 'eta': e, 'del': lin((1.0, one), (-1.0, lam))}
        s.Y = {c: one for c in 'taVv'}; s.Y['X'] = const(0.0, n); s.Y['b'] = const(-1.0, n); s.Y['g'] = lin((3.0, e)); s.Y['y'] = lin((6.0, e), (-12.0, one)); s.hor = True
    def keep(s, i):
        s.n = int(np.sum(i)) if i.dtype == bool else len(i); s.P = {c: s.P[c].pick(i) for c in s.P}; s.Y = {c: s.Y[c].pick(i) for c in s.Y}; s.hv = s.hv[i]; s.R0 = s.R[i]; s.unit = s.unit[i]; s.th = s.th[i]
    def next(s, Y):                        # start of the next series at the state Y: new error elements, unit of zhat such that the radius of convergence is near 1
        k = np.frexp(np.where(np.isfinite(s.R), s.R, 1.0))[1]; c = np.ldexp(1.0, np.where(np.abs(k) > 1, k, 0)); s.Y = unit(join(renew(Y)), c); s.unit = s.unit * c; s.R = s.R / c; s.R0 = s.R; s.hor = False
    def prepare(s):
        n = s.n; S, iX = series(s.Y, s.P, s.hor, n); N = tail_data(S, s.P, iX, s.hor, n); q = np.zeros(n)
        for c in NAMES + 'J':                 # J = 1/X (next to the horizon its radius is the smallest one); only a proposal, rest() decides
            a0 = np.maximum((N[c][:4] * s.R0 ** np.arange(4.0)[:, None]).max(0), 1e-250)
            for k in range(K - 4, K): q = np.maximum(q, (N[c][k] / a0) ** (1.0 / k))
        R = 0.93 / q; good = np.isfinite(R); R = np.where(good, R, 1.0); T, ok = rest(N, R, s.hor, n); fac = np.ones(n)
        for _ in range(24):
            if (ok | ~good).all(): break
            fac = np.where(ok, fac, fac * 0.88); T2, o2 = rest(N, R * fac, s.hor, n); T = {c: np.where(ok, T[c], T2[c]) for c in T}; ok |= o2
        s.S, s.T, s.R, s.good = S, T, R * fac, ok & good; s.R0 = s.R
    def at(s, z):                          # state at the numbers z in [0, TH R]
        w, u = np.ones((s.n, K)), np.zeros((s.n, K)); w1 = (z / s.R * UP * UP) ** K * UP ** K; o = {}
        for k in range(1, K): p, t = two_prod(w[:, k - 1], z); w[:, k], u[:, k] = two_sum(p, t + u[:, k - 1] * z)      # z^k = w + u with a relative error below 1e-30
        for c in NAMES:
            S = s.S[c]; x = (w[:, None, :] @ S.c[:, :K])[:, 0]; x[:, LO], e = low_sum(w[:, :, None], u[:, :, None], S.c[:, :K][:, :, LO], S.e[:, :K], GI)
            o[c] = El(x, (((S.r[:, :K] + 80 * EPS * (S.mh[:, :K] + S.Ls[:, :K]) + 2 * E2 * S.m[:, :K]) * w).sum(1) + s.T[c] * w1 + TINY) * UP * UP, (w[:, None, :] @ S.L[:, :K])[:, 0], e)
        return o
def observe(Y, P):
    a = Y['a']; o = {'t': Y['t'], 'a': a, 'b': Y['b'], 'V': Y['V'], 'y': Y['y']}; o['f'] = mul(mul(a, a), Y['X']); o['c'] = mul(Y['X'], Y['g']); o['B'] = mul(P['del'], Y['b']); o['N'] = lin((-1.0, mul(a, Y['V']))); o['Q'] = mul(P['del'], o['c'])
    o['q'] = lin((1.0, o['Q']), (6.0, P['lam']), (-6.0, o['f']), (-6.0, o['B'])); o['p'] = mul(a, lin((1.0, mul(P['del'], Y['y'])), (-1.0, o['q']))); r2 = mul(P['eta'], Y['t']); o['r2'] = r2; o['P'] = lin((6.0, mul(r2, a)), (-1.0, o['p'])); lam = P['lam']
    o['q4'] = lin((1.0, o['q']), (-4.0, lam)); o['r23'] = lin((3.0, r2), (-2.0, lam)); o['r169'] = lin((9.0, r2), (-16.0, lam)); o['r2m2'] = lin((1.0, r2), (-2.0, lam)); o['g4'] = lin((1.0, r2), (-4.0, o['f'])); o['f1'] = lin((1.0, lam), (-1.0, o['f'])); o['c4'] = lin((1.0, o['c']), (-4.0, o['b']))
    o['qm'] = lin((1.0, o['q']), (-2.0, lam)); o['Bp'] = lin((1.0, lam), (1.0, o['B'])); o['Bm'] = lin((1.0, lam), (-1.0, o['B'])); w = lin((1.0, r2), (-1.0, lam), (-1.0, o['f'])); o['wp'] = lin((1.0, w), (1.0, o['B'])); o['wm'] = lin((1.0, w), (-1.0, o['B'])); o['del'] = P['del']; o['rho'] = P['rho']; return o
def recentre(lo0, hi0, lo1, hi1):          # matrix of the substitution u -> centre + half width * v on the monomials
    from math import comb
    c0, h0, c1, h1 = .5 * (lo0 + hi0), .5 * (hi0 - lo0) * UP, .5 * (lo1 + hi1), .5 * (hi1 - lo1) * UP; M = np.zeros((len(IJ), len(IJ)))
    for x, (i, j) in enumerate(IJ):
        for y, (p, q) in enumerate(IJ):
            if p <= i and q <= j: M[y, x] = comb(i, p) * comb(j, q) * c0 ** (i - p) * h0 ** p * c1 ** (j - q) * h1 ** q
    return M
def grid(scale=1.0, sub=NSUB): return np.array([recentre(-1 + 2 * i / sub[0], -1 + 2 * (i + 1) / sub[0], scale * (-1 + 2 * j / sub[1]), scale * (-1 + 2 * (j + 1) / sub[1])) for i in range(sub[0]) for j in range(sub[1])])
SUBS = grid()
def ranges(e, M=None):                     # lower and upper bounds (number of parts, n). The columns of the matrices have l1 norm <= 1+1e-10, so the rounding and the low parts (at most 2^-53 m) are below 1e-13 m
    M = SUBS if M is None else M; c = M @ e.c.T; rad = (np.abs(c[:, 1:]).sum(1) + e.Ls + e.r + 1e-13 * e.m + TINY) * UP; return c[:, 0] - rad, c[:, 0] + rad
def ending(o, idx):                        # the end sets of Sections 1 and 2 of the text, for all parts of the boxes idx
    L, H = {}, {}
    for c in o: L[c], H[c] = ranges(o[c].pick(idx))
    spos = L['a'] > 0; pq = (L['q'] >= 0) | (H['p'] < 0); dp, dn = H['del'] >= 0, L['del'] < 0      # d > 0 possible, d < 0 possible
    E = (L['V'] > 0) & (H['q'] < 0) & (H['p'] < 0) & (L['P'] > 0); Pp = spos & (L['Q'] > 0) & (L['p'] >= 0) & (L['q4'] >= 0)
    F = (L['V'] > 0) & (H['p'] < 0) & ((H['qm'] <= 0) | (H['qm']**2 * UP < -2 * H['p'] * L['V']))        # Lemma F: H' < 0 for ever
    Yy = spos & ((H['rho'] < 3) | (L['P'] > 0)) & (H['b'] < 0) & (L['c'] > 0) & (L['y'] >= 0) & (~dn | F | (pq & ((H['rho'] <= 1.125) | ((L['r2m2'] >= 0) & (L['g4'] > 0) & (L['f1'] >= 0))))) & (~dp | (L['r23'] >= 0))
    pp, mm = (L['b'] > 0) & (L['c'] > 0), (H['b'] < 0) & (H['c'] < 0); four = np.where(pp, L['c4'] >= 0, H['c4'] <= 0); Bpos = (dp & pp) | (dn & mm); Bneg = (dp & mm) | (dn & pp)
    Tp = (L['r23'] >= 0) & (four | ((L['Bp'] >= 0) & (L['Bm'] >= 0) & (L['g4'] > 0) & (L['r169'] >= 0))); Tm = pq & (L['g4'] > 0) & (L['r2m2'] >= 0) & (L['wp'] >= 0) & (L['wm'] >= 0)
    return E | Pp | Yy | (spos & (L['N'] > 0) & (pp | mm) & (~Bpos | Tp) & (~Bneg | Tm))
HOPELESS = 0.3                             # a box whose relative errors are larger is given up (it counts as undecided and is halved); in tests nothing was decided above 0.1
def decide(r0, r1, v0, v1, cur, steps=600):
    "for each box: which of its parts stay undecided (parts, n), and the side to split"
    n = len(r0); und = np.ones((len(SUBS), n), bool); side = np.ones(n, int); idx = np.arange(n); F = Flow(r0, r1, v0, v1, cur)
    for st in range(steps):
        F.prepare(); h = np.where(F.good, F.th * F.R, 0.0); sane = F.good.copy()
        for z in (1.0,):
            Y = F.at(h * z); o = observe(Y, F.P); sane &= np.logical_and.reduce([Y[c].norm() < 1e100 for c in NAMES]); i = np.nonzero(sane)[0]
            if len(i): und[:, idx[i]] &= ~ending(o, i)
        w0, w1 = [sum(o[c].a[:, [n for n, x in enumerate(IJ) if (x[0] == 1 if t == 0 else x[0] == 0 and x[1] > 0)]].sum(1) for c in 'bc') for t in (0, 1)]; side[idx[sane]] = np.where(w0 > w1, 0, 1)[sane]
        go = sane & und[:, idx].any(0) & (np.maximum(*[(Y[c].Ls + Y[c].r) / Y[c].m for c in 'bg']) < HOPELESS); F.next(Y)
        if not go.any(): break
        if not go.all(): F.keep(go); idx = idx[go]
    return und, side
BATCH = int(os.environ.get('BATCH', 40))   # boxes at a time (no influence on the statement): 40 need 400 MB, 120 need 800 MB and are faster
def outside(jobs, maxdepth=12, count=None):
    "jobs: tuples (r0, r1, v0, v1, rc, e0, e1, e2, e3, depth); returns the first boxes that stay undecided at the greatest depth (empty = all decided)"
    work = list(jobs); left = []; g0, g1 = NSUB
    while work:
        chunk, work = work[:BATCH], work[BATCH:]; a = np.array(chunk, float).T
        if count is not None: count[0] += a.shape[1]
        und, side = decide(a[0], a[1], a[2], a[3], a[4:9]); und = und.reshape(g0, g1, -1)
        for i in np.nonzero(und.any((0, 1)))[0]:
            c = list(a[:, i]); d = c[9] + 1
            if d > maxdepth: left.append(c); continue
            k = 0 if side[i] == 0 else 2; mid = .5 * (c[k] + c[k + 1]); A, B = c[:], c[:]; A[k + 1] = mid; B[k] = mid; A[9] = B[9] = d; u = und[:, :, i]
            if (u[:g0 // 2] if k == 0 else u[:, :g1 // 2]).any(): work.append(tuple(A))
            if (u[g0 // 2:] if k == 0 else u[:, g1 // 2:]).any(): work.append(tuple(B))
        if left: break
    return left
def cone(b1, m1, mu1, kk, jj):             # Lemma C with numbers; returns True if some (k, j) works
    if not (b1 < 1 and m1 < 3 and mu1 > 4 and kk < 1 and jj < 1): return False
    KK = 1.0
    for _ in range(60):
        m0 = max(1.0, m1) * np.exp(KK * b1); nm = 3 - m0 - b1
        if not nm > 2 * b1 + 1e-3: return False
        need = max(1 / (1 - b1), 2 / (nm - 2 * b1))
        if need <= KK: break
        KK = need * 1.0000001
    else: return False
    mu0 = mu1 * np.exp(-KK * b1); I = 6 / (mu0 - 1) if mu0 > 1 else 99
    if not (mu0 > 4 * (1 + b1) * 1.000001 and mu1 / m1 > 4 * (1 + b1) * 1.000001 and 3 - np.exp(I / 3) * (1 + b1 + I / 2) > 1e-6): return False
    root = np.sqrt(mu0 - 4); good = lambda A, B, C: A > 1e-6 and B > 1e-6 and 2 * root * np.sqrt(A * B) > C + 1e-6
    # Lemma C asks for the existence of numbers k >= kk, j >= jj that satisfy the three inequalities. The grid only proposes pairs; each pair is tested with the same inequalities.
    for k in np.arange(1, 180) * .005:
        if not k >= kk: continue
        for j in np.arange(1, 200) * .0025:
            if not j >= jj: continue
            a1 = 1 - k * (mu0 / (mu0 - 4) + m0 / nm) - j / nm; a2 = 1 - 3 * b1 / nm**2 - k * (m0 / nm + 3 * m0 * b1 / nm**3) - j * ((m0 + b1) / nm**2 + 3 * b1 / nm**3)
            a0 = k * m0 * max(1, 2 / nm * (1 + (m0 + 2 * b1) / nm)) + j * max(1, 4 / nm + 2 * m0 / nm**2 + 4 * b1 / nm**2)
            if good(a1, a2, a0) and good(k * a1, k * a2 - 2 / nm * (j + b1), j + k * a0) and good(j * a1, j * (1 - 3 * b1 / nm) + j * a2 - b1 * (1 + 2 * b1 / nm) - b1 * m0 * k / nm, j * a0 + b1 * m0 * k - j * (1 - 2 * b1)): return True
    return False
def cone5(k): return bool(np.isfinite(k).all() and cone(k[0], k[1], -k[2], k[3], k[4]))
DUMP = None                                # a list here receives the enclosures at the radius x1 (containment.py)
THS = 0.9; SUBT = grid(THS, (2, 8))        # the strip uses |u1| <= 0.9; derivative with respect to u1 there: rest <= r max_j j 0.9^(j-1) < 3.9 r
DER = np.zeros((NC, NC))
for (i, j), n in POS.items():
    if j: DER[n, POS[i, j - 1]] = j
def der(e): c = e.c @ DER; return El(c, (3.9 * (e.r + e.Ls) + 20 * EPS * e.m + TINY) * UP)
def strips(r0, r1, w, cur, x1):
    "for each cell: constants (beta_1, m_1, -mu_1, k, j) of Lemma C at r = x1 r_h, common to all parts of the strip |v| <= w (infinite if a sign condition is not proved)"
    n = len(r0); out = np.full((5, n), np.inf); idx = np.arange(n); F = Flow(r0, r1, -w / THS, w / THS, cur); t1 = x1 * x1; x1 = x1.copy()
    for st in range(600):
        F.prepare(); C = F.S['t'].c[:, :, 0].T; tz = lambda z: np.array([np.polyval(C[K - 1::-1, i], z[i]) for i in range(F.n)]); top = F.th * F.R; cross = (tz(top) >= t1) & F.good
        if cross.any():
            i = np.nonzero(cross)[0]; m = len(i); lo, hi = (np.zeros(m) if F.hor else -0.25 * F.R[i]), top[i]; Ci = C[:, i]; T1 = t1[i]
            for _ in range(60): z = .5 * (lo + hi); up = np.array([np.polyval(Ci[K - 1::-1, j], z[j]) for j in range(m)]) < T1; lo = np.where(up, z, lo); hi = np.where(up, hi, z)
            S = {c: [F.S[c].get(k).pick(i) for k in range(K)] for c in NAMES}; T = {c: F.T[c][i] for c in NAMES}; R = F.R[i]; P = {c: F.P[c].pick(i) for c in F.P}
            def horner(c, Z, d=0):         # sum a_k Z^k (d = 0) or its derivative in z (d = 1)
                e = lin((float(K - 1) if d else 1.0, S[c][K - 1]))
                for k in range(K - 2, d - 1, -1): e = lin((1.0, mul(e, Z)), (float(k) if d else 1.0, S[c][k]))
                th = Z.norm() / R * UP; t = T[c] * (th ** (K - 1) * K / R if d else th ** K) * UP ** K; return El(e.c, (e.r + t) * UP, e.L, e.e)
            Z = const(.5 * (lo + hi), m); target = const(T1, m)                  # T1 = x1*x1 rounded: the radius is sqrt(T1), used below
            for _ in range(4): D = bare(inv(horner('t', Z, 1))); Z = lin((1.0, Z), (-1.0, mul(D, lin((1.0, horner('t', Z)), (-1.0, target))))); Z = El(Z.c, np.zeros(m), Z.L, Z.e)
            d = lin((1.0, horner('t', Z)), (-1.0, target)).norm(); al = lin((1.0, const(1.0, m)), (-1.0, mul(D, horner('t', Z, 1)))).norm(); Dn = D.norm(); eps = 3 * Dn * d + 1e-15; tau = (Z.norm() + eps) * UP
            C2 = sum(S['t'][k].norm() * (k * (k - 1) / 2) * tau ** (k - 2) for k in range(2, K)) * UP ** K + T['t'] / R**2 * (K * (K - 1) / 2) * (tau / R) ** (K - 2) * UP ** K      # second order part of t(Z+eps)
            fine = (tau < 0.6 * R) & (al < 0.5) & ((Dn * d + al * eps + Dn * C2 * eps**2) * UP <= eps) & (al + 2 * Dn * C2 * eps < 0.9); Zs = El(Z.c, np.where(fine, eps, np.inf), Z.L, Z.e)        # the zero of t - T1 lies in this ball
            Y = {c: horner(c, Zs) for c in NAMES if c != 't'}; Y['t'] = target; DUMP is None or DUMP.extend((T1[j], F.unit[i][j], {c: Y[c].pick([j]) for c in NAMES}) for j in range(m)); o = observe(Y, P); b, c, f, B = o['b'], o['c'], o['f'], o['B']; bu, cu, fu, Bu = der(b), der(c), der(f), der(B)
            Ln = lin((1.0, mul(bu, c)), (-1.0, mul(cu, b))); bc = lin((-1.0, mul(b, c))); Gn = lin((1.0, mul(fu, P['eta'])), (-1.0, mul(f, der(P['eta'])))); Bn = lin((1.0, mul(Bu, f)), (-1.0, mul(B, fu))); g = lambda e: ranges(e, SUBT); mag = lambda e: np.maximum(*[np.abs(x) for x in g(e)])
            fl, fh = g(f); Ll = g(Ln)[0]; bch = g(bc)[1]; el = g(P['eta'])[0]; signs = (g(o['a'])[0] > 0) & (g(b)[1] < 0) & (g(c)[0] > 0) & (g(o['N'])[0] > 0) & (fl > 0) & (Ll > 0) & (el > 0) & ((g(P['del'])[0] >= 0) | (g(o['q'])[0] >= 0) | (g(o['p'])[1] < 0))
            k5 = np.array([mag(B) / fl, g(P['lam'])[1] / fl, -g(o['r2'])[0] / fh / UP, mag(Gn) * bch / (Ll * fl * el), mag(Bn) * bch / (Ll * fl * fl)]); k5[[0, 1, 3, 4]] *= UP * UP; k5 = k5.max(1); out[:, idx[i]] = np.where(fine & signs.all(0) & np.isfinite(k5).all(0), k5, np.inf)
        go = F.good & ~cross
        if not go.any(): break
        Y = F.at(np.where(F.good, top, 0.0)); go &= np.logical_and.reduce([Y[c].norm() < 1e100 for c in NAMES]); F.next(Y)
        if not go.any(): break
        F.keep(go); idx = idx[go]; t1 = t1[go]
    return out
RATIO = 1.35
ETAMAX = 2 * (1 + 1e-9)                    # every black hole has eta < 2 (Theorem 1)
def rings(r0, r1, w, cur):                 # boxes that cover 0 <= eta <= ETAMAX outside of |v| < w; bounds of the centre line from its enclosure
    F = Flow(np.array([r0]), np.array([r1]), np.zeros(1), np.zeros(1), np.array(cur)[:, None]); lo, hi = ranges(F.line, grid(1.0, (1, 1))); low = hi[0, 0] + 1e-9; top = ETAMAX - lo[0, 0] + 1e-9; jobs = []
    if not (low < 10 and top < 10 and w > 0): return None
    ratio = lambda a: 3.0 if a < 20 * w else RATIO      # only a choice of the first boxes; neighbours share the same end point
    a = w
    while a < low: b = min(ratio(a) * a, low); jobs.append((r0, r1, -b, -a, *cur, 0)); a = b
    a = w
    while a < top: b = min(ratio(a) * a, top); jobs.append((r0, r1, a, b, *cur, 0)); a = b
    return jobs
def runto(F, z):                           # state at zhat = z
    for _ in range(600):
        F.prepare(); h = (F.th * F.R * F.unit).min(); left = z - F.z
        if not F.good.all(): return None
        if left <= h: return unit(F.at(left / F.unit), 1 / F.unit)
        F.next(F.at(h / F.unit)); F.z += h
def control():
    bad = 0; num = 0; Z = [0.] * 3
    def say(text, got, want):
        nonlocal bad, num
        num += 1; bad += bool(got) != want; print('%-105s %s' % (text, 'as it must be' if bool(got) == want else 'WRONG'), flush=True)
    e = 1 / 1.36330187862793; box = lambda r, a, b, d: outside([(r, r, a, b, r, 0., 0., 0., 0., 12 - d)]) == []
    one = lambda r, a, b, x: strips(np.array([r]), np.array([r]), np.array([.5 * (b - a)]), np.array([[r, .5 * (a + b), 0., 0., 0.]]).T, np.array([x]))[:, 0]
    s = one(1.0, e - 1e-4, e + 1e-4, 2.75)
    say('strip around the hole of r_h = 1 passes with one set of constants', cone5(s), True); say('a strip that is too wide is rejected', cone5(one(1.0, e - .05, e + .05, 2.75)), False)
    for i, v, t in ((3, .9, "|g'| = 0.9 l'"), (4, .6, "|beta'| = 0.6 l'"), (0, .5, '|beta| = 0.5'), (2, -4., 'r^2 = 4 f')): k = s.copy(); k[i] = v; say('cone test: %s is rejected' % t, cone5(k), False)
    say('the box of the hole itself is not declared non-flat', box(1.0, e - 1e-6, e + 1e-6, 2), False); say('a box beside the hole is declared non-flat (kappa smaller)', box(1.0, e + 1e-3, e + 2e-3, 12), True); say('a box beside the hole is declared non-flat (kappa larger)', box(1.0, e - 2e-3, e - 1e-3, 12), True)
    q = 0.76765705009210; r = 1 / q      # p*^2: kappa = 1 means eta = 1/rho = p*^2
    say('Schwarzschild at p* with its linear mode is not declared non-flat', box(r, q - 1e-6, q + 1e-6, 2), False); say('strip around Schwarzschild at p* passes (its linear mode is the only one there)', any(cone5(one(r, q - 1e-4, q + 1e-4, x)) for x in (2.75, 3.0, 3.25, 3.5)), True)
    say('Schwarzschild at m r_h = 1.1 p*: the linear perturbation is declared growing', box(r / 1.21, 1.21 * q - 1e-4, 1.21 * q + 1e-4, 12), True); say('Schwarzschild at m r_h = 0.9 p*: the linear perturbation is declared growing', box(r / .81, .81 * q - 1e-4, .81 * q + 1e-4, 12), True)
    F = Flow(np.ones(1), np.ones(1), np.zeros(1), np.zeros(1), np.array([[1., 1., 0, 0, 0]]).T); good = True; M = grid(1.0, (1, 1))
    for _ in range(4): F.prepare(); good &= bool(F.good[0]); Y = F.at(F.th * F.R); o = observe(unit(Y, 1 / F.unit), F.P); F.next(Y)      # a = s r in the unit of zhat of the start: next() changes the unit
    y = lin((1.0, const(1.0, 1)), (-1.0, o['f'])); lo, hi = ranges(mul(mul(y, y), o['t']), M); print('  kappa = 1: t (1-f)^2 in [%.13f, %.13f], must contain 1' % (lo[0, 0], hi[0, 0])); say('kappa = 1: f = 1 - 1/x within the widths, and the widths are below 1e-4', good and lo[0, 0] <= 1 <= hi[0, 0] and hi[0, 0] - lo[0, 0] < 1e-4, True)
    d = lin((1.0, mul(o['a'], o['a'])), (-1.0, o['t'])); lo, hi = ranges(d, M); print('  kappa = 1: (sr)^2 - x^2 in [%.2e, %.2e], must contain 0' % (lo[0, 0], hi[0, 0])); say('kappa = 1: the enclosure of (sr)^2 contains x^2', good and lo[0, 0] <= 0 <= hi[0, 0] and hi[0, 0] - lo[0, 0] < 1e-4, True)
    lo, hi = ranges(lin((1.0, d), (1.0, El(1e-15 * o['t'].c, o['t'].r))), M); say('kappa = 1: (sr)^2 = x^2 (1 - 1e-15) is recognized as wrong', lo[0, 0] <= 0 <= hi[0, 0], False)
    # enclosures with parameters contain the solutions of points of the box, after one and after many steps; a wrong parameter value is recognized
    ok = off = True; worst = 0.0
    for r, dr, e0, sl, dv, z in ((1, .1, .7, .1, .05, .12), (1, .05, .75, .1, .02, .6), (6, .03, 1.4, .14, .01, 1.0), (11.11, .01, 1.8251, .0245, 1e-5, 20.0)):
        pts = ((-1, -1), (.3, -.7), (1, 1), (-.5, .9)); col = np.array([[r, e0, sl, 0., 0.]]).T; W = runto(Flow(np.array([r - dr]), np.array([r + dr]), np.array([-dv]), np.array([dv]), col), z); rr = np.array([r + dr * a for a, b in pts]); vv = np.array([dv * b for a, b in pts]); X = runto(Flow(rr, rr, vv, vv, np.repeat(col, 4, 1)), z)
        if W is None or X is None: ok = False; continue
        for n, (a, b) in enumerate(pts):
            one_off = False
            for c in NAMES:
                val = lambda y: sum(W[c].c[0, POS[i, j]] * a**i * y**j for i, j in IJ); tol = W[c].Ls[0] + W[c].r[0] + X[c].Ls[n] + X[c].r[n] + 1e-12 * W[c].m[0]; worst = max(worst, tol / W[c].m[0]); ok &= abs(val(b) - X[c].c[n, 0]) <= tol < 1e-3 * W[c].m[0]; one_off |= abs(val(.8 * b) - X[c].c[n, 0]) > tol
            off &= one_off
    print('  largest relative error bound in this test %.2e' % worst); say('boxes with parameters contain the solutions of points inside them (4 boxes, 4 points each)', ok, True); say('the same with a wrong parameter value is recognized as wrong', off, True)
    print('RESULT %s (%d controls, %d wrong)' % ('CONTROLS OPEN' if bad else 'CONTROLS PASSED', num, bad)); return 1 if bad else 0
def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ('control', 'cells', 'some') or (sys.argv[1] == 'some' and len(sys.argv) < 3) or (sys.argv[1] == 'cells' and len(sys.argv) < 4): print('RESULT no command'); return 2
    if sys.argv[1] == 'control': return control()
    cells = []; worst = 0.0; t0 = time.time(); count = [0]; opened = []
    for line in open(sys.argv[2]):
        w = line.split()
        if w and w[0] == 'CELL' and w[-1] == 'OK': cells.append([float(w[i]) for i in (1, 2, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18)])    # r0 r1 | rc e0 e1 e2 e3 | w x1 | beta_1 m_1 mu_1 (only for comparison)
    cells.sort(); n = len(cells); rest_ = sys.argv[4 if sys.argv[1] == 'cells' else 3:]; part, parts = (int(rest_[0]), int(rest_[1])) if len(rest_) > 1 else (0, 1); first, last = [float(x) for x in sys.argv[3].split(':')] if sys.argv[1] == 'cells' else (0.0, 0.0)
    gaps = [i for i in range(1, n) if cells[i][0] > cells[i - 1][1]]; covered = n > 0 and cells[0][0] <= first < last <= cells[-1][1] and not gaps
    print('cells in the file: %d%s, covering of [%.12g, %.12g]: %s' % (n, ', rho from %g to %g, gaps %d' % (cells[0][0], cells[-1][1], len(gaps)) if n else '', first, last, covered))
    if sys.argv[1] == 'cells' and not covered: opened.append('covering')
    sel = cells[part::parts]
    if not sel: opened.append('no cells')
    for s0 in range(0, len(sel), 12):
        grp = sel[s0:s0 + 12]; a = np.array(grp).T; k5 = strips(a[0], a[1], a[7], a[2:7], a[8]); jobs = []; before = len(opened)
        for i, g in enumerate(grp):
            if not cone5(k5[:, i]): opened.append('strip of the cell %.8g %.8g' % (g[0], g[1])); print('OPEN', opened[-1], k5[:, i]); continue
            worst = max(worst, *(abs(abs(x) / y - 1) for x, y in zip(k5[:3, i], g[9:12])))
            j = rings(g[0], g[1], g[7], g[2:7])
            if j is None: opened.append('centre line of the cell %.8g %.8g' % (g[0], g[1])); continue
            jobs += j
        for c in outside(jobs, 12, count): opened.append('box rho %g %g v %g %g' % tuple(c[:4])); print('OPEN', opened[-1])
        if len(opened) == before: print('\n'.join('DONE %.17g %.17g' % (g[0], g[1]) for g in grp))       # read by complete.py
        print('%d cells done, up to rho = %.4f, boxes %d, %.0f s, %s' % (s0 + len(grp), grp[-1][1], count[0], time.time() - t0, 'nothing open' if not opened else '%d OPEN' % len(opened)), flush=True)
    print('RESULT %s part %d of %d, %d of %d cells (boxes %d, %.0f s, beta_1 m_1 mu_1 of the strips differ from the first program by at most %.2g relative%s)' % ('NOT CERTIFIED' if opened else 'ALL CERTIFIED', part, parts, len(sel), n, count[0], time.time() - t0, worst, ', open: ' + '; '.join(opened[:4]) if opened else '')); return 1 if opened else 0
if __name__ == '__main__': sys.exit(main())
