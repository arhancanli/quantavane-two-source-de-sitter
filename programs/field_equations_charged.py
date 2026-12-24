"""Independent test, shares no code with the other programs: does a solution of Takahashi's charged system (72), 1209.2867, turned into metric + Maxwell perturbations by (64),(65),(69),(55),(56),
solve the FULL linearised Lovelock-Maxwell equations?  D=n+2, any polynomial W of degree <=3 (cubic term is dynamical from D=7 on), K=1, any gamma.
Metric on the field side: ds^2 = g_ab(t,r,th) + R(t,r,th)^2 dOmega_{n-1}; Riemann^{AB}_{CD} built from the 3-metric and R; Lovelock tensors by exterior powers of the
curvature (sum over index sets, no formula for black holes used). Arithmetic modulo the prime 2^61-1; first order in eps by dual numbers."""
import random, sys, itertools
p = 2**61 - 1
inv0 = lambda x: pow(x % p, p - 2, p)
N = 11
# ---- univariate series in rho
def mul(a, b): return [sum(a[i] * b[k - i] for i in range(k + 1)) % p for k in range(N)]
def add(*s): return [sum(x) % p for x in zip(*s)]
def sc(c, a): return [c * x % p for x in a]
def inv(a):
    b = [inv0(a[0])]
    for k in range(1, N): b.append(-b[0] * sum(a[i] * b[k - i] for i in range(1, k + 1)) % p)
    return b
def d(a): return [(k + 1) * a[k + 1] % p for k in range(N - 1)] + [0]
con = lambda c: [c % p] + [0] * (N - 1)
L = lambda a: mul(d(a), inv(a))
def pw(a, k):
    x = con(1)
    for _ in range(k): x = mul(x, a)
    return x
# ---- polynomials in (t,rho,th) up to degree 2, times 1, eps
def P(dct): return {k: v % p for k, v in dct.items() if v % p}
def pm(a, b):
    o = {}
    for (i, j, k, e), x in a.items():
        for (I, J, K, E), y in b.items():
            if e + E < 2 and i + I + j + J + k + K < 3:
                q = (i + I, j + J, k + K, e + E); o[q] = (o.get(q, 0) + x * y) % p
    return o
def pa(*l):
    o = {}
    for a in l:
        for q, x in a.items(): o[q] = (o.get(q, 0) + x) % p
    return o
def ps(c, a): return {q: c * x % p for q, x in a.items()}
def pd(a, m):
    o = {}
    for q, x in a.items():
        if q[m]: s = list(q); s[m] -= 1; o[tuple(s)] = x * q[m] % p
    return o
Z4 = (0, 0, 0, 0); ONE = {Z4: 1}
def pinv(a):
    v = inv0(a[Z4]); x = {Z4: v}
    for _ in range(3): x = pm(x, pa({Z4: 2}, ps(-1, pm(a, x))))
    return x
def val(a): return (a.get(Z4, 0), a.get((0, 0, 0, 1), 0))
def dm(a, b): return (a[0] * b[0] % p, (a[0] * b[1] + a[1] * b[0]) % p)
def da(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def ds(c, a): return (c * a[0] % p, c * a[1] % p)
def dinv(a): v = inv0(a[0]); return (v, -a[1] * v * v % p)
def lovelock(Riem, D, coef):
    """Riem[(a,b)][(c,d)] dual, a<b up, c<d down. returns E^A_B = sum_p coef[p] Ehat_p, Ehat_p = psi^p delta on constant curvature psi."""
    pairs = list(itertools.combinations(range(D), 2)); E = {(A, B): (coef[0] % p if A == B else 0, 0) for A in range(D) for B in range(D)}
    def sgn(I, a):   # sign of (a, I minus a) relative to I
        pos = [I.index(x) for x in a]; return -1 if (sum(pos) - 1) % 2 else 1
    M = {(): {(): (1, 0)}}
    C = {(): {(): (1, 0)}}      # same for constant curvature 1
    unit = {a: {a: (1, 0)} for a in pairs}
    def step(M, Rm, q):
        o = {}
        for I in itertools.combinations(range(D), 2 * q):
            row = {}
            for a in itertools.combinations(I, 2):
                ra = Rm.get(a)
                if not ra: continue
                I2 = tuple(x for x in I if x not in a); m = M.get(I2)
                if not m: continue
                s1 = sgn(I, a)
                for c, x in ra.items():
                    for J2, y in m.items():
                        if c[0] in J2 or c[1] in J2: continue
                        J = tuple(sorted(c + J2)); z = dm(x, y); s = s1 * sgn(J, c); w = row.get(J, (0, 0)); row[J] = ((w[0] + s * z[0]) % p, (w[1] + s * z[1]) % p)
            if row: o[I] = row
        return o
    for q in range(1, len(coef)):
        M = step(M, Riem, q); C = step(C, unit, q)
        def tens(M):
            o = {}
            for U in itertools.combinations(range(D), 2 * q + 1):
                for A in U:
                    for B in U:
                        up = tuple(x for x in U if x != B); dn = tuple(x for x in U if x != A); x = M.get(up, {}).get(dn)
                        if x: s = -1 if (U.index(A) + U.index(B)) % 2 else 1; w = o.get((A, B), (0, 0)); o[A, B] = ((w[0] + s * x[0]) % p, (w[1] + s * x[1]) % p)
            return o
        if 2 * q + 1 > D: continue
        nrm = inv0(tens(C)[0, 0][0]); 
        for k, x in tens(M).items(): E[k] = da(E[k], ds(coef[q] * nrm % p, x))
    return E
def run(n, seed, deg=3, change=0, charged=True):
    rg = random.Random(seed); rnd = lambda: rg.randrange(2, p - 2); D = n + 2; i_ = inv0
    c = [rnd(), 1] + [rnd() for _ in range(deg - 1)]; r0, psi0, g = rnd(), rnd(), rnd(); m = g - n; eps = rnd() if charged else 0; Q2 = eps * eps % p * i_(n * (n - 1)) % p
    r = [r0, 1] + [0] * (N - 2); ri = inv(r)
    def W(psi, dv=0):
        o = con(0)
        for k in range(len(c) - 1, -1 + dv, -1): o = add(mul(o, psi), con(c[k] * (k if dv else 1)))
        return o
    psi = con(psi0); W1 = W(psi, 1)[0]; mu = (W(psi)[0] + Q2 * pow(i_(r0), 2 * n, p)) * pow(r0, n + 1, p) % p
    rhs = add(sc(mu, pw(ri, n + 1)), sc(-Q2, pw(ri, 2 * n)))
    for k in range(1, N): e = (W(psi)[k] - rhs[k]) % p; psi[k] = (psi[k] - e * i_(W1)) % p
    f = add(con(1), sc(-1, mul(mul(r, r), psi))); T = mul(pw(r, n - 1), W(psi, 1)); T1 = d(T); f1 = d(f); fi = inv(f); E = sc(eps, pw(ri, n))
    A = add(con(2 * g), sc(n, mul(r, f1)), sc(-2 * n, f)); AT = mul(A, T); rn = pw(ri, n); hf = i_(2)
    # (72)
    lq = add(ri, sc(hf, L(T1)), sc(-1, L(AT))); dd = lambda l: add(mul(mul(f, f), add(mul(l, l), d(l))), mul(mul(f, f1), l))      # (f (f q')')/q for l=q'/q
    br = add(L(f), L(T1), sc(-(n - 2), ri), sc(-2, L(AT)))
    Vg = add(sc(g * i_(n), mul(mul(f, ri), add(sc(4 * m, mul(T1, inv(AT))), sc(-1, L(T1))))), sc(2 * n * eps * eps, mul(mul(mul(f, f), mul(rn, inv(AT))), br)), dd(lq))
    lb = sc(-(n - 2) * hf, ri)
    Vem = add(dd(lb), sc(g, mul(mul(f, mul(ri, ri)), add(con(1), sc(4 * eps * eps, mul(inv(AT), pw(ri, n - 1)))))), sc(2 * n * eps * eps, mul(mul(mul(f, f), mul(rn, inv(AT))), add(sc(2 * n - 2, ri), sc(2, L(AT)), sc(-1, L(f))))))
    X0 = add(sc(-4 * g * eps, mul(f, mul(ri, inv(T)))), sc(2 * n * eps, mul(mul(mul(f, f), inv(T)), br)))      # bracket in Vc
    if change == 1: X0 = sc(2, X0)
    if change == 2: Vem = add(Vem, sc(1, f))
    if change == 3: Vg = add(Vg, sc(1, f))
    # Psi = a phi, a = r sqrt(T')/A ; zeta = b w, w = B - (n eps/A) phi, b = r^{-(n-2)/2}/sqrt(n m)
    la = add(ri, sc(hf, L(T1)), sc(-1, L(A)))
    cba = sc(i_(n), mul(rn, X0)); cab = sc(m, mul(mul(T1, inv(mul(A, A))), X0))
    def rh(ph, w):
        o1 = add(mul(f, d(mul(f, d(ph)))), sc(2, mul(mul(mul(f, f), la), d(ph))), mul(add(dd(la), sc(-1, Vg)), ph), sc(-1, mul(cba, w)))
        o2 = add(mul(f, d(mul(f, d(w)))), sc(2, mul(mul(mul(f, f), lb), d(w))), mul(add(dd(lb), sc(-1, Vem)), w), sc(-1, mul(cab, ph)))
        return o1, o2
    ph = [[rnd() for _ in range(N)] for _ in range(2)]; w = [[rnd() for _ in range(N)] for _ in range(2)]
    for i in range(3): a, b = rh(ph[i], w[i]); q = i_((i + 2) * (i + 1)); ph.append(sc(q, a)); w.append(sc(q, b))
    B = [add(x, sc(n * eps, mul(inv(A), y))) for x, y in zip(w, ph)]
    # (65),(64),(55),(56)
    Kc = [add(sc(4 * n * eps, mul(mul(mul(r, f), rn), mul(inv(AT), b))), sc(-2, mul(inv(A), add(sc(n, mul(mul(r, f), d(x))), mul(add(con(g), sc(n, mul(mul(r, f), L(T)))), x))))) for x, b in zip(ph, B)]
    H = [add(sc(-g * i_(n), mul(fi, x)), mul(r, d(k)), sc(-i_(2 * n), mul(mul(A, fi), k))) for x, k in zip(ph, Kc)]
    H0 = [add(h, mul(mul(r, L(T1)), k)) for h, k in zip(H, Kc)]
    dt = lambda u: [sc(i + 1, u[i + 1]) for i in range(len(u) - 1)]
    H1 = [mul(mul(r, fi), add(x, k)) for x, k in zip(dt(ph), dt(Kc))]
    Zf = [mul(mul(pw(ri, n - 2), fi), b) for b in dt(B)]; Yf = [mul(mul(pw(ri, n - 2), f), d(b)) for b in B]
    Xf = [mul(rn, add(sc(hf * eps, add(a, sc(-1, h), sc(n, k))), sc(g, b))) for a, h, k, b in zip(H0, H, Kc, B)]
    # ---- field side
    x = rnd(); q = i_(1 + x * x); s, co = 2 * x * q % p, (1 - x * x) * q % p; S0, S1 = rnd(), rnd(); S2 = (-(n - 1) * co * i_(s) * S1 - g * S0) % p
    # third derivative of S is needed for d_th F_{t th}: S1' = S2 only
    S = P({(0, 0, 0, 0): S0, (0, 0, 1, 0): S1, (0, 0, 2, 0): S2 * hf}); dS = P({Z4: S1, (0, 0, 1, 0): S2}); sin = P({Z4: s, (0, 0, 1, 0): co, (0, 0, 2, 0): -s * hf})
    uni = lambda a: P({(0, j, 0, 0): a[j] for j in range(3)})
    fld = lambda F, w=con(1): P({(i, j, 0, 1): mul(w, F[i])[j] for i in range(3) for j in range(3 - i)})
    z = {}; r2 = mul(r, r); one = pa(ONE, pm(fld(Kc), S))
    G = [[pa(uni(sc(-1, f)), pm(fld(H0, f), S)), pm(fld(H1), S), z], [pm(fld(H1), S), pa(uni(fi), pm(fld(H, fi), S)), z], [z, z, pm(uni(r2), one)]]
    R = pm(pm(uni(r), sin), pa(ONE, ps(hf, pm(fld(Kc), S))))
    def cof(i, j):
        a = [k for k in range(3) if k != i]; b = [k for k in range(3) if k != j]
        return ps((-1) ** (i + j), pa(pm(G[a[0]][b[0]], G[a[1]][b[1]]), ps(-1, pm(G[a[0]][b[1]], G[a[1]][b[0]]))))
    det = pa(*[pm(G[0][j], cof(0, j)) for j in range(3)]); di = pinv(det); Gi = [[pm(di, cof(j, i)) for j in range(3)] for i in range(3)]
    dG = [[[pd(G[a][b], e) for e in range(3)] for b in range(3)] for a in range(3)]
    Ga = [[[ps(hf, pa(*[pm(Gi[a][e], pa(dG[e][b][q_], dG[e][q_][b], ps(-1, dG[b][q_][e]))) for e in range(3)])) for q_ in range(3)] for b in range(3)] for a in range(3)]
    gv = [[[val(Ga[a][b][q_]) for q_ in range(3)] for b in range(3)] for a in range(3)]; Giv = [[val(Gi[a][b]) for b in range(3)] for a in range(3)]
    def rie(a, b, e, h):       # R^a_{b e h}
        o = val(pa(pd(Ga[a][h][b], e), ps(-1, pd(Ga[a][e][b], h))))
        for q_ in range(3): o = da(o, da(dm(gv[a][e][q_], gv[q_][h][b]), ds(-1, dm(gv[a][h][q_], gv[q_][e][b]))))
        return o
    Rm = {}
    pr = [(0, 1), (0, 2), (1, 2)]
    for a, b in pr:
        for e, h in pr:
            o = (0, 0)
            for q_ in range(3): o = da(o, dm(Giv[b][q_], rie(a, q_, e, h)))
            Rm.setdefault((a, b), {})[(e, h)] = o
    dR = [pd(R, a) for a in range(3)]; Rv = val(R); Ri = dinv(Rv)
    hess = [[da(val(pd(dR[a], b)), ds(-1, val(pa(*[pm(Ga[e][a][b], dR[e]) for e in range(3)])))) for b in range(3)] for a in range(3)]
    gr = (0, 0)
    for a in range(3):
        for b in range(3): gr = da(gr, dm(Giv[a][b], dm(val(dR[a]), val(dR[b]))))
    for a in range(3):
        for b in range(3):
            o = (0, 0)
            for e in range(3): o = da(o, dm(Giv[a][e], hess[e][b]))
            o = ds(-1, dm(o, Ri))
            for i in range(3, D): Rm.setdefault((a, i), {})[(b, i)] = o
    sph = dm(da((1, 0), ds(-1, gr)), dm(Ri, Ri))
    for i in range(3, D):
        for j in range(i + 1, D): Rm.setdefault((i, j), {})[(i, j)] = sph
    El = lovelock(Rm, D, [c[0]] + c[1:] + [])
    # Maxwell, F_tr = -E + eps X S
    tr = lambda F: P({(i, j, 0, 1): F[i][j] for i in range(2) for j in range(2 - i)})
    F = [[z] * 3 for _ in range(3)]; F[0][1] = pa(uni(sc(-1, E)), pm(tr(Xf), S)); F[0][2] = pm(tr(Yf), dS); F[1][2] = pm(tr(Zf), dS)
    for a in range(3):
        for b in range(a): F[a][b] = ps(-1, F[b][a])
    FM = [[pa(*[pm(Gi[a][e], F[e][b]) for e in range(3)]) for b in range(3)] for a in range(3)]     # F^a_b
    FU = [[pa(*[pm(FM[a][e], Gi[e][b]) for e in range(3)]) for b in range(3)] for a in range(3)]
    ld = pinv(pm(det, ONE)); lndet = [pa(pm(ld, pd(det, a)), ps(2 * (n - 1), pm(pinv(R), pd(R, a)))) for a in range(3)]
    mx = [val(pa(*[pa(pd(FU[a][b], a), ps(hf, pm(FU[a][b], lndet[a]))) for a in range(3)])) for b in range(3)]
    bian = val(pa(pd(F[1][2], 0), pd(F[2][0], 1), pd(F[0][1], 2)))
    F2 = (0, 0); TT = {}
    for a in range(3):
        for b in range(3): F2 = da(F2, val(pm(FU[a][b], F[a][b])))
    for a in range(D):
        for b in range(D):
            o = (0, 0)
            if a < 3 and b < 3: o = val(pa(*[pm(FU[a][e], F[b][e]) for e in range(3)]))
            if a == b: o = da(o, ds(-i_(4), F2))
            TT[a, b] = o
    kap = 2 * i_(n * (n + 1)) % p; res = {k: da(El[k], ds(kap, TT[k])) for k in El}
    bg = all(x[0] == 0 for x in res.values()) and all(x[0] == 0 for x in mx); 
    bad = sorted(k for k, x in res.items() if x[1]); badm = [b for b in range(3) if mx[b][1]]
    # size of the test: how many first-order entries of the Lovelock tensor itself are non-zero
    return bg, len(bad), badm, bian[1] == 0, sum(1 for x in El.values() if x[1])
if __name__ == '__main__':
    good = tot = 0; ctl = []
    todo = [(3, 2, 3), (4, 2, 3), (5, 3, 4), (6, 3, 3), (7, 3, 2)] if len(sys.argv) < 4 else [tuple(int(v) for v in sys.argv[1:4])]
    for n, deg, seeds in todo:
        for sd in range(1, seeds + 1):
            x = run(n, sd, deg); tot += 1; ok = x[0] and x[1] == 0 and not x[2] and x[3] and x[4] > 0; good += ok
            print('D=%d degree of W %d seed %d: background %s; first order: nonzero field equations %d, Maxwell %s, Bianchi %s; nonzero first-order Lovelock entries %d' % (n + 2, deg, sd, *x))
        for ch in (1, 2, 3): x = run(n, 1, deg, ch); ctl.append(x[1])
    print('solved', good, 'of', tot, '; controls (Vc doubled, Vem or Vg changed), number of field equations that fail:', ctl); assert good == tot and min(ctl) > 0; print('RESULT ALL CHECKS PASSED')
