#!/usr/bin/env python3
"""Interval check of two inequalities for charged static black holes with a positive cosmological constant.
usage: boxes.py N_SPHERE SHARE SHARES [MAXBOXES]     dimension D = N_SPHERE + 2
       boxes.py N_SPHERE test                        comparison with the direct formulas, and controls that must fail
Coordinates of the holes: la = 2 Lambda/(n(n+1)) and k = f'(1)/(n-1), horizon radius 1; q = 1 - a la - k, a = (n+1)/(n-1).
Coordinates between the horizons: t = 1/r, L = la/t^2 and v = k s/(1-s+k s), s = t^(n-1).
Every operation is rounded outwards by one unit in the last place. README.md explains the formulas."""
import sys, time
import numpy as np
np.seterr(all="ignore")
UP, DN = np.inf, -np.inf

class I:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        s.lo = np.asarray(lo, float); s.hi = s.lo if hi is None else np.asarray(hi, float)
    def __add__(s, o):
        o = iv(o); lo = np.nextafter(s.lo + o.lo, DN)
        return I(np.where((s.lo >= 0) & (o.lo >= 0), np.maximum(lo, 0.0), lo), np.nextafter(s.hi + o.hi, UP))   # a sum of numbers >= 0 is >= 0
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-iv(o))
    def __rsub__(s, o): return iv(o) + (-s)
    def __mul__(s, o):
        o = iv(o)
        def pr(x, y):   # an end point 0 times an infinite end point: the numbers themselves are finite, so the product is 0; other undefined values stay undefined
            z = x * y; return np.where(np.isnan(z) & ((x == 0) | (y == 0)) & ~np.isnan(x) & ~np.isnan(y), 0.0, z)
        c = [pr(s.lo, o.lo), pr(s.lo, o.hi), pr(s.hi, o.lo), pr(s.hi, o.hi)]
        lo = np.nextafter(np.minimum(np.minimum(c[0], c[1]), np.minimum(c[2], c[3])), DN)
        return I(np.where((s.lo >= 0) & (o.lo >= 0), np.maximum(lo, 0.0), lo),
                 np.nextafter(np.maximum(np.maximum(c[0], c[1]), np.maximum(c[2], c[3])), UP))
    __rmul__ = __mul__
    def inv(s):
        """1/s for s >= 0; [0, inf] end at 0; the whole line if s may be negative"""
        bad = ~(s.lo >= 0)
        lo = np.where(np.isinf(s.hi), 0.0, np.nextafter(1.0 / s.hi, DN)); hi = np.where(s.lo > 0, np.nextafter(1.0 / np.where(s.lo > 0, s.lo, 1.0), UP), UP)
        return I(np.where(bad, DN, np.maximum(lo, 0.0)), np.where(bad, UP, hi))
    def __truediv__(s, o): return s * iv(o).inv()
    def __rtruediv__(s, o): return iv(o) * s.inv()
    def sq(s):
        a, b = np.abs(s.lo), np.abs(s.hi); m = np.where((s.lo <= 0) & (s.hi >= 0), 0.0, np.minimum(a, b)); M = np.maximum(a, b)
        return I(np.maximum(np.nextafter(m * m, DN), 0.0), np.nextafter(M * M, UP))
    def sqrt(s): return I(np.maximum(np.nextafter(np.sqrt(np.maximum(s.lo, 0.0)), DN), 0.0), np.nextafter(np.sqrt(np.maximum(s.hi, 0.0)), UP))
    def pos(s): return I(np.maximum(s.lo, 0.0), np.maximum(s.hi, 0.0))
    def cap(s, o): return I(np.maximum(s.lo, o.lo), np.minimum(s.hi, o.hi))
    def __getitem__(s, i): return I(s.lo[i], s.hi[i])
def iv(x): return x if isinstance(x, I) else I(x)
def powi(t, m):            # t >= 0, m >= 0
    r = I(np.ones_like(t.lo))
    for _ in range(m): r = (r * t).pos()
    return r

def hole(n, la, k, ka):
    """quantities of the box of holes; la, k, ka = k/la intervals. All holes with q <= 0 are left out by clipping q at 0."""
    N = n - 1; m = n + 2; a = iv(n + 1.0) / float(N); b = iv(float(N)) / float(n + 1)
    q = (1.0 - a * la - k).pos(); x = 1.0 + q - la
    def Aof(x, q): return ((n + 1.0) * x + ((n + 1.0) * (n + 1.0) * x.sq() + 16.0 * m * q).sqrt()) * 0.5
    # A decreases in la and in k
    lo = Aof(1.0 + (1.0 - a * I(la.hi) - I(k.hi)).pos() - I(la.hi), (1.0 - a * I(la.hi) - I(k.hi)).pos()).lo
    hi = Aof(1.0 + (1.0 - a * I(la.lo) - I(k.lo)).pos() - I(la.lo), (1.0 - a * I(la.lo) - I(k.lo)).pos()).hi
    A = I(np.maximum(lo, 0.0), np.minimum(hi, 2.0 * m)); B = A * float(n) / (2.0 * m)
    den = (A + 2.0) * (2.0 * m)
    ba = ((n + 1.0) * A * (1.0 + a) + 4.0 * m * a) * float(n) / den      # n - B = la ba + k bk
    bk = ((n + 1.0) * A + 4.0 * m) * float(n) / den
    rq = q.sqrt(); d1 = 4.0 * m * q / A + 2.0 * m * rq
    arg = (1.0 - (a + ka) * (a * la + k) / (1.0 + rq).sq()).pos()
    hh = I(np.where(arg.hi > 0, ((n + 1.0) * arg / d1).lo, 0.0), np.where(arg.hi > 0, ((n + 1.0) * arg / d1).hi, 0.0)).pos()   # 1 - min(1, B/(n sqrt q)) = la hh
    return dict(la=la, k=k, ka=ka, q=q, B=B, ba=ba, bk=bk, hh=hh)

def cells(n, P, tau, t, L, v, ratio):
    """P: hole data per cell, tau: number per cell. ratio False: everything divided by L; True: divided by k.
    returns flags (out: beyond the cosmological horizon; ok1, ok2: the two conditions) and enclosures."""
    N = n - 1; fn = float(n); a = iv(n + 1.0) / float(N); b = iv(float(N)) / float(n + 1); kap = 2.0 * N * iv(n + 1.0) / fn
    la, k, ka, B, ba, bk, hh = (P[z] for z in ("la", "k", "ka", "B", "ba", "bk", "hh"))
    tau = I(tau); t2 = t.sq(); s = powi(t, N); one = np.ones_like(t.lo)
    Y = (1.0 - s).pos()
    # polynomials in t with positive coefficients
    PN = I(one); dPN = I(0 * one); pw = [I(one)]
    for i in range(1, N + 2): pw.append((pw[-1] * t).pos())
    for i in range(1, N): PN = PN + pw[i]; dPN = dPN + float(i) * pw[i]
    N2 = I(one); dN2 = I(0 * one)
    for i in range(1, N + 1):
        ci = iv(2.0 * (N + 1 - i)) / float(N); N2 = N2 + ci * pw[i]; dN2 = dN2 + (ci * float(i)) * pw[i]
    u1 = pw[N] + pw[N + 1]; du1 = float(N) * pw[N] + float(N + 1) * pw[N + 1]
    r1 = 1.0 + u1 / PN; r1d = (du1 - u1 * dPN / PN) / PN
    r2 = N2 / PN.sq(); r2d = (dN2 - 2.0 * N2 * dPN / PN) / PN.sq()
    r1 = r1.cap(I(one, a.hi * one)); g2 = a * t2 + r2; g2d = 2.0 * a * t2 + r2d
    w = (1.0 - v).pos()
    H = 1.0 - L * b * r1; G = 1.0 - L * g2
    W = (Y + k * s).cap(Y / w).cap((k * s) / v)
    Py = G * w + v; out = Py.hi <= 0
    Py = Py.pos(); Hy = H * w + tau * v
    p = Y * Py / Hy; e = w * Py / Hy.sq()
    p = p.pos(); e = e.pos()
    j = 1.0 / (1.0 + B * s); bh = (1.0 - la * hh).pos(); g = bh * j; yy = fn + 1.0 - fn * p
    if ratio:   # divided by k
        al = (L / k).cap(1.0 / ka / t2); be = I(one); bW = 1.0 / W; bsW = s * bW; alL = 1.0 / k
    else:       # divided by L
        al = I(one); be = ka * t2; bW = be / W; bsW = (s * bW).cap(v / L); bW = bW.cap((v / L) / s); alL = 1.0 / L
    kW = (k / W).cap(v / s)
    # ---- first inequality
    TL = j * (s * t2 * ba + fn * Y * w * (g2 - b * r1) / Hy) - t2 * hh * j * yy
    Tv = j * (W * bk + fn * Y * (tau - 1.0) / Hy)
    EL = w.sq() * (g2 - 2.0 * b * r1 + L * (b * r1).sq()) / Hy.sq()
    Ev = (w * (2.0 * tau * H - 1.0) + tau.sq() * v) / Hy.sq()
    T = (g * yy - 1.0).cap(L * TL + v * Tv); ok1 = np.ones(len(t.lo), bool); Smin = np.full(len(t.lo), UP)
    K = 2.0 * (n + 1.0) * g - (n + 3.0); GG = g * ((n + 1.0) * (n + 1.0 + float(N) * j) - 2.0 * n * N * j * p)
    need = (K - (W * Hy) * GG * 0.5).hi; loss = np.where((K.hi <= 0) | (need <= 0), 0.0, np.maximum(need, 0) * e.hi * alL.hi * (1 + 1e-12))
    for d in (1.0, float(n - 4)):
        c1 = n + 3.0 - float(N) * j * p + d * (2.0 + T); c2 = n + 3.0 + d - 2.0 * (n + 1.0) * g
        SL = TL * c1 + EL * c2 - float(N) * p * j * t2 * hh; Sv = Tv * c1 + Ev * c2
        S = al * SL + bsW * Sv; val = np.nextafter(S.lo - loss, DN)
        Smin = np.minimum(Smin, val); ok1 &= val > 0
        if d == 1.0: Sfirst = S
    ok1 &= (Hy.lo > 0) & (p.hi < (n + 1.0) / n * (1 - 1e-12))
    # ---- second condition: every zero of Z is one where Z increases with s
    jm = 1.0 + B * s; c = 1.0 - b * la - tau * k; Ns = float(N) * s; n1 = n + 1.0; n3 = 3.0 * n - 1.0
    Bs = B * s; cB = kap * b * r1 - 2.0 * N * Y * g2 - s * n3 * a * t2; cBd = kap * b * r1d + 2.0 * N * Ns * g2 - 2.0 * N * Y * g2d - n3 * a * t2 * (2.0 + N) * s
    h10 = t2 * (2.0 * N * ba / fn - n3 * a); h1 = B * cB + h10
    h20 = 2.0 * N * bk / fn - n3; h2 = h20 - n1 * Bs
    rho = c * g2 + b * t2 - b * r1; rhod = c * g2d + 2.0 * b * t2 - b * r1d
    Hd = -(b * L * (r1d - 2.0 * r1)); BNs = B * Ns
    h1d = B * cBd + 2.0 * h10
    h2d = -(n1 * BNs)
    a20 = n1 * rho + H * h10 + B * (n1 * s * rho + H * cB); a20d = n1 * rhod + Hd * h10 + 2.0 * H * h10 + B * (n1 * (Ns * rho + s * rhod) + Hd * cB + H * cBd)
    b20 = n1 * tau + H * h20 + n1 * Bs * (tau - H); b20d = n1 * BNs * (tau - H) + Hd * h2
    v0 = float(N) + n1 * tau; vs = v0 - kap * tau; Vb = v0 + Bs * vs; Vbd = BNs * vs
    Om = n1 * jm + L * h1 + k * h2; Omd = n1 * BNs + L * (h1d - 2.0 * h1) + k * h2d
    in11 = tau * Om - n1 * jm * c
    E11 = s * in11 + Vb * H; E11d = Ns * in11 + s * (tau * Omd - n1 * c * BNs) + Vbd * H + Vb * Hd
    E02 = s * tau * Vb; E02d = tau * (Ns * Vb + s * Vbd)
    w2 = w.sq()
    Z = w2 * (al * a20 + be * b20) + bW * (w * E11 + kW * E02)
    DZ = w2 * (al * a20d + be * (b20d + 2.0 * b20)) + bW * (w * (E11d + 2.0 * E11) + E11 * Ns / W + kW * (E02d + 2.0 * E02 + 2.0 * Ns * E02 / Y))
    ok2 = (Z.lo > 0) | (Z.hi < 0) | (DZ.lo > 0)
    return dict(out=out, ok1=ok1, ok2=ok2, S=Sfirst, Z=Z, DZ=DZ, val=Smin, p=p, W=W, Hy=Hy, a20d=a20d, b20d=b20d, E11d=E11d, E02d=E02d, a20=a20, b20=b20, E11=E11, E02=E02)

def shrink(n, la, k, t, L, v):
    """use L t^2 = la and v = k s/(1-s+k s); returns the smaller cell and which cells are empty"""
    N = n - 1
    L = L.cap(la / t.sq()); r = (la / L).sqrt(); t = t.cap(r); s = powi(t, N); one = I(np.ones_like(t.lo))
    def vv(k, s): return (k * s / ((1.0 - s).pos() + k * s))
    vl = vv(I(k.lo), I(s.lo)).lo; x = vv(I(k.hi), I(s.hi)); vh = np.where(s.hi >= 1, 1.0, np.minimum(x.hi, 1.0)); vl = np.where(np.isnan(vl) | (k.lo <= 0), 0.0, np.maximum(vl, 0.0))
    v = v.cap(I(vl, vh)); empty = (L.lo > L.hi) | (t.lo > t.hi) | (v.lo > v.hi)
    return t, L, v, empty

# ---------- choice of tau: the best of 16 numbers at the middle of the box (a choice only, the proof is in try_boxes)
UU = np.concatenate([1 - np.logspace(-6, -1.4, 12), np.linspace(0.94, 0.0, 34)[:-1], [0.012, 0.004]])
FF = np.concatenate([np.linspace(0.25, 0.9, 13), [0.94, 0.97, 0.985]])
def choose_tau(n, la, k, kind):
    M = len(la); N = n - 1; ka = k / la; Q = hole(n, I(la), I(k), I(ka)); B = Q["B"].lo
    th = 1 / np.maximum((n + 1) * (B * (n - 2) / n - 1) / (N * (1 + B)), 0.12); nu, nf = len(UU), len(FF)
    bx = np.repeat(np.arange(M), nu * nf); tau = np.repeat(th[:, None] * FF[None, :], nu, axis=1).ravel(); t0 = np.sqrt(la)[bx]; t = t0 + (1 - t0) * np.tile(UU, M * nf)
    s = t ** N; v = k[bx] * s / (1 - s + k[bx] * s); sc = np.full(len(bx), 1e9); L = np.minimum(la[bx] / t ** 2, 1.0)
    for rt in (False, True):
        ii = np.nonzero((kind[bx] == 2) == rt)[0]
        if len(ii):
            r = cells(n, {z: Q[z][bx[ii]] for z in ("la", "k", "ka", "B", "ba", "bk", "hh")}, tau[ii], I(t[ii]), I(L[ii]), I(v[ii]), rt); a, b = (L[ii] / k[bx[ii]], 1.0) if rt else (1.0, ka[bx[ii]] * t[ii] ** 2)
            z = np.maximum(np.maximum(r["Z"].lo, -r["Z"].hi), r["DZ"].lo / 6) / (a + b) / (1 + tau[ii]); x = np.minimum(z, r["val"] / (a + b) / 40); sc[ii] = np.where(r["out"], 1e9, np.where(np.isnan(x), -1e9, x))
    sc = sc.reshape(M, nf, nu).min(axis=2); i = sc.argmax(axis=1); return np.round(tau.reshape(M, nf, nu)[np.arange(M), i, 0], 6), sc[np.arange(M), i]

# ---------- boxes of holes. kind 0: (la, k), la >= LA0.  kind 1: (la, k/la), la <= LA0, k/la <= K0.  kind 2: (k, la/k), la/k <= 1/K0
LA0, K0 = 1.0 / 32, 2.0
def params(kind, X):
    a0, a1, b0, b1 = X.T
    P, Q = I(a0, a1), I(b0, b1)
    l0, k0, r0 = P, Q, Q / P
    l1, k1, r1 = P, (P * Q).pos(), Q
    l2, k2, r2 = (P * Q).pos(), P, Q.inv()
    pick = lambda u, v, w: I(np.where(kind == 0, u.lo, np.where(kind == 1, v.lo, w.lo)), np.where(kind == 0, u.hi, np.where(kind == 1, v.hi, w.hi)))
    l = pick(l0, l1, l2); l = I(l.lo, np.where(kind == 2, np.minimum(l.hi, LA0), l.hi))
    return l, pick(k0, k1, k2), pick(r0, r1, r2)

def nohole(n, la, k):
    """q <= 0, or U >= 0 at the horizon: 4(n+1)(la1 - la) <= 3(n-1)k, or la > LA0 in kind 2 (belongs to kind 0)"""
    N = n - 1; a = iv(n + 1.0) / float(N); la1 = iv(float(n * (n - 3))) / float((n - 2) * (n + 1))
    q = 1.0 - a * la - k; u = 4.0 * (n + 1.0) * (la1 - la) - 3.0 * N * k
    return (q.hi <= 0) | (u.hi <= 0) | (la.lo > la.hi)

def start(n):
    la1 = n * (n - 3) / ((n - 2) * (n + 1.0)) + 1e-9; out = []
    e = np.linspace(LA0, la1, 25); f = np.linspace(0, 1, 33)
    e[0] = LA0
    for i in range(24):
        for j in range(32): out.append((0, e[i], e[i + 1], f[j], f[j + 1]))
    for i in range(4):
        for j in range(8): out.append((1, LA0 * i / 4, LA0 * (i + 1) / 4, K0 * j / 8, K0 * (j + 1) / 8))
    for i in range(32):
        for j in range(4): out.append((2, i / 32, (i + 1) / 32, j / (4 * K0), (j + 1) / (4 * K0)))
    return out

def try_boxes(n, kind, X, depth, tau=None, stat=None):
    la, k, ka = params(kind, X); M = len(kind); closed = nohole(n, la, k)
    if stat is not None: stat["empty"] += int(closed.sum())
    live = np.nonzero(~closed)[0]
    if len(live) == 0: return closed, np.zeros(M)
    lm = np.where(kind == 2, np.minimum(0.25 * (X[:, 0] + X[:, 1]) * (X[:, 2] + X[:, 3]), LA0), 0.5 * (X[:, 0] + X[:, 1])); km = np.where(kind == 1, 0.25 * (X[:, 0] + X[:, 1]) * (X[:, 2] + X[:, 3]), np.where(kind == 0, 0.5 * (X[:, 2] + X[:, 3]), 0.5 * (X[:, 0] + X[:, 1])))
    tv = np.full(M, 1.0)
    if tau is None: tv[live], _ = choose_tau(n, np.maximum(lm[live], 1e-7), np.maximum(km[live], 1e-9), kind[live])
    else: tv[:] = tau
    P = hole(n, la, k, ka); PP = {z: P[z] for z in ("la", "k", "ka", "B", "ba", "bk", "hh")}
    G0 = 20; t0 = np.sqrt(np.maximum(la.lo, 0)) * (1 - 1e-12); ow = np.repeat(live, G0); i = np.tile(np.arange(G0), len(live))
    e = np.linspace(0, 1, G0 + 1); tl = t0[ow] + (1 - t0[ow]) * e[i]; th = np.where(i == G0 - 1, 1.0, t0[ow] + (1 - t0[ow]) * e[i + 1])
    t = I(tl, th); L = I(np.zeros(len(ow)), np.ones(len(ow))); v = I(np.zeros(len(ow)), np.ones(len(ow)))
    fail = np.zeros(M, bool); tot = 0
    for it in range(depth + 1):
        lc, kc = la[ow], k[ow]
        t, L, v, emp = shrink(n, lc, kc, t, L, v); kp = ~emp
        ow, t, L, v = ow[kp], t[kp], L[kp], v[kp]
        if len(ow) == 0: break
        tot += len(ow); todo = np.zeros(len(ow), bool)
        for rt in (False, True):
            ii = np.nonzero((kind[ow] == 2) == rt)[0]
            if len(ii):
                r = cells(n, {z: PP[z][ow[ii]] for z in PP}, tv[ow[ii]], t[ii], L[ii], v[ii], rt); todo[ii] = ~(r["out"] | (r["ok1"] & r["ok2"]))
        ow, t, L, v = ow[todo], t[todo], L[todo], v[todo]
        if len(ow) == 0: break
        cnt = np.bincount(ow, minlength=M); giveup = cnt > 60 + 20 * it
        if it == depth: giveup |= cnt > 0
        fail |= giveup; kp = ~fail[ow]; ow, t, L, v = ow[kp], t[kp], L[kp], v[kp]
        if len(ow) == 0: break
        a = (t.hi - t.lo) * (n - 1) * 0.6; b = (L.hi - L.lo) * 1.2; c = v.hi - v.lo
        kd = np.where((a >= b) & (a >= c), 0, np.where(b >= c, 1, 2)); two = lambda z, h: (I(z.lo, np.where(h, 0.5 * (z.lo + z.hi), z.hi)), I(np.where(h, 0.5 * (z.lo + z.hi), z.lo), z.hi))
        t1, t2 = two(t, kd == 0); L1, L2 = two(L, kd == 1); v1, v2 = two(v, kd == 2); cat = lambda p, q: I(np.concatenate([p.lo, q.lo]), np.concatenate([p.hi, q.hi]))
        ow = np.concatenate([ow, ow]); t, L, v = cat(t1, t2), cat(L1, L2), cat(v1, v2)
    if stat is not None: stat["cells"] += tot
    closed[live] = ~fail[live]; return closed, tv

def run(n, share, shares, maxboxes, verbose=True):
    S = start(n); S = [z for i, z in enumerate(S) if i % shares == share]; st = dict(empty=0, cells=0); T0 = time.time()
    kind = np.array([z[0] for z in S]); X = np.array([z[1:] for z in S], float); done = closed = 0; smallest = 1.0; open_ = 0; nextp = 300
    while len(kind) and done < maxboxes:
        k_, X_ = kind[-128:], X[-128:]; kind, X = kind[:-128], X[:-128]
        ok, _ = try_boxes(n, k_, X_, 13, stat=st); done += len(k_); closed += int(ok.sum())
        k_, X_ = k_[~ok], X_[~ok]
        if len(k_):
            d1 = X_[:, 1] - X_[:, 0]; d2 = X_[:, 3] - X_[:, 2]; smallest = min(smallest, float(np.minimum(d1, d2).min()))
            sc1 = np.where(k_ == 0, d1, np.where(k_ == 1, 8 * d1, d1)); sc2 = np.where(k_ == 0, 1.2 * d2, np.where(k_ == 1, d2 / 4, d2 / 2)); h = sc1 >= sc2
            m1 = 0.5 * (X_[:, 0] + X_[:, 1]); m2 = 0.5 * (X_[:, 2] + X_[:, 3]); A, B = X_.copy(), X_.copy()
            A[h, 1] = m1[h]; B[h, 0] = m1[h]; A[~h, 3] = m2[~h]; B[~h, 2] = m2[~h]
            kind = np.concatenate([kind, k_, k_]); X = np.concatenate([X, A, B])
        if verbose and time.time() - T0 > nextp: print(f"progress n={n} share={share} boxes={done} waiting={len(kind)} smallest={smallest:.2e} seconds={time.time()-T0:.0f}", flush=True); nextp += 300
    open_ = len(kind); w = "CLOSED" if open_ == 0 else "OPEN"
    print(f"RESULT n={n} D={n+2} share={share}/{shares} {w} boxes={done} closed={closed} without_hole={st['empty']} cells={st['cells']} left={open_} smallest={smallest:.2e} seconds={time.time()-T0:.0f}", flush=True)
    if open_: print("first open:", kind[-1], X[-1].tolist())
    return open_ == 0

# ---------- comparison with the formulas written directly, and controls
def direct(n, la, k, tau, s):       # the formulas of README.md as they stand, plain floating point
    N = n - 1.0; q = 1 - la * (n + 1) / N - k; x = 1 + q - la; m = n + 2; A = ((n + 1) * x + np.sqrt((n + 1) ** 2 * x * x + 16 * m * q)) / 2; B = n * A / (2 * m)
    L = la * s ** (-2 / N); b = N / (n + 1); c = 1 - b * la - tau * k; f = 1 - L - x * s + q * s * s; ze = 1 - b * L - c * s; p = f / ze; e = p * p / f; j = 1 / (1 + B * s); g = np.minimum(1, B / (n * np.sqrt(q))) * j
    S2 = g * ((n + 1) ** 2 * (1 - p) - N * j * p * (n + 1 - n * p) + 2 * (n + 1) * e) - (n + 3) * e; SA = g * g * (n + 1 - n * p) ** 2 - e
    Z = -(2 * N * (n + 1) / n) * B * ze ** 2 + 2 * N * B * f * ze + (1 + B * s) * ze * (2 * n * x - (n + 1) * c - (3 * n - 1) * q * s) - (n + 1) * c * (1 + B * s) * f
    W = 1 - s + k * s; return f, L, W, S2 + SA, Z, p, k * s / W
def test(n):
    rng = np.random.default_rng(20261224 + n); N = n - 1; la1 = n * (n - 3) / ((n - 2) * (n + 1.0)); M = 6000; ok = True
    la = la1 * rng.uniform(0.02, 1, M); k = rng.uniform(0.002, 1, M) * (1 - la * (n + 1) / N); tau = rng.uniform(0.4, 3, M); lo = la ** (N / 2); s = lo + (1 - lo) * rng.uniform(0.001, 0.995, M)
    f, L, W, S, Z, p, v = direct(n, la, k, tau, s); ze = 1 - N / (n + 1) * L - (1 - N / (n + 1) * la - tau * k) * s; z = (f > 1e-6) & (ze > 1e-2) & (k > 1e-4)
    la, k, tau, s, lo = (x[z] for x in (la, k, tau, s, lo)); f, L, W, S, Z, p, v = direct(n, la, k, tau, s); wrong = direct(n, la * 1.01, k, tau, s)[3]
    ar = lambda x, h: I(x - h, x + h); P = hole(n, ar(la, 1e-15), ar(k, 1e-15), ar(k / la, 1e-13))
    for rt in (False, True):
        u = k if rt else L; r = cells(n, P, tau, ar(s ** (1.0 / N), 1e-13), ar(L, 1e-12), ar(v, 1e-12), rt)
        inn = lambda J, x, tol: (J.lo - tol <= x) & (x <= J.hi + tol) & (J.hi - J.lo < 1e-3 * (1 + np.abs(x)))
        F = lambda y: direct(n, la, k, tau, y)[4] / (direct(n, la, k, tau, y)[1] * (1 - y) ** 2); ds = 1e-5 * np.minimum(s - lo, 1 - s)
        dF = N * s * (F(s + ds) - F(s - ds)) / (2 * ds) * ((1 - s) / W) ** 2 * (L / u); mid = 0.5 * (r["DZ"].lo + r["DZ"].hi); tol = 1e-3 * (1 + np.abs(dF)) + 1e-9 / (ds * u)
        bad = dict(S=int((~inn(r["S"], S / u, 1e-8 / u)).sum()), Z=int((~inn(r["Z"], Z / (u * W * W), 1e-8 / (u * W * W))).sum()), p=int((~inn(r["p"], p, 1e-9)).sum()), slope=int((np.abs(mid - dF) > tol).sum()))
        c1 = int(inn(r["S"], wrong / u, 1e-8 / u).sum()); c2 = int((np.abs(mid * 1.02 - dF) <= tol).sum())
        print(f"TEST n={n} divided_by={'k' if rt else 'L'} points={len(la)} outside={bad} controls: wrong hole accepted {c1}, slope wrong by 2 percent accepted {c2}")
        ok &= len(la) > 1500 and not any(bad.values()) and c1 < 0.02 * len(la) and c2 < 0.25 * len(la)
    # controls. tau = 0.3 is too small for S_2 + d S_A. With 1.5 times the largest admissible tau, Z is negative at the horizon; where the direct
    # formula shows a zero of Z with the wrong direction the box must stay open (where Z has no zero, the condition holds and the box may close)
    kind = np.zeros(80, int); c = np.stack([rng.uniform(0.06, 0.5, 80) * la1, rng.uniform(0.02, 0.1, 80)], 1); X = np.stack([c[:, 0], c[:, 0] + 1e-5, c[:, 1], c[:, 1] + 1e-5], 1); la, k, ka = params(kind, X); B = hole(n, la, k, ka)["B"].lo; th = 1.5 * (n - 1) * (1 + B) / ((n + 1) * (B * (n - 2) / n - 1)); wrong = np.zeros(80, bool)
    for i in range(80):
        l, kk = c[i] + 5e-6; s = np.linspace(l ** (N / 2), 1, 6001)[1:-1]; f, _, _, _, Z, _, _ = direct(n, l, kk, th[i], s); wrong[i] = (np.diff(np.sign(Z[f > 0])) < 0).any()
    good = int(try_boxes(n, kind, X, 14)[0].sum()); w1 = int(try_boxes(n, kind, X, 9, tau=0.3)[0].sum()); w2 = try_boxes(n, kind, X, 9, tau=th)[0]
    print(f"CONTROL n={n} small boxes 80: closed with the chosen number {good}; with tau=0.3 {w1}; with tau too large: {int(wrong.sum())} have a zero of the wrong direction, of these closed {int((w2 & wrong).sum())}"); ok &= good == 80 and w1 == 0 and wrong.sum() >= 15 and not (w2 & wrong).any()
    # undefined values must never close a cell, 0 * inf = 0, 1/[0,2] = [1/2, inf], and an interval product must contain the products of random points
    z = I(np.array([0.0, np.nan, -1.0]), np.array([0.0, np.nan, 2.0])) * I(np.array([1.0, 0.0, 3.0]), np.array([np.inf, 0.0, 4.0])); y = I(np.array([0.0]), np.array([2.0])).inv()
    x1, x2 = rng.normal(size=(2, 4, 20000)); x1.sort(axis=0); x2.sort(axis=0); pq = I(x1[0], x1[3]) * I(x2[0], x2[3]); ss = I(x1[0], x1[3]) - I(x2[0], x2[3])
    oka = z.lo[0] <= 0 <= z.hi[0] < 1e-300 and np.isnan(z.lo[1]) and z.lo[2] <= -4 and z.hi[2] >= 8 and 0.49 < y.lo[0] <= 0.5 and np.isinf(y.hi[0]) and (pq.lo <= x1[1] * x2[2]).all() and (pq.hi >= x1[1] * x2[2]).all() and (ss.lo <= x1[2] - x2[1]).all() and (ss.hi >= x1[2] - x2[1]).all()
    print(f"TEST n={n} arithmetic {'ok' if oka else 'WRONG'}"); ok &= bool(oka)
    print("RESULT test", "OK" if ok else "FAILED", f"n={n}"); return ok

if __name__ == "__main__":
    n = int(sys.argv[1])
    if sys.argv[2] == "test": sys.exit(0 if test(n) else 1)
    sys.exit(0 if run(n, int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9) else 1)
