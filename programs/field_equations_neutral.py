"""tensor and vector master equations of Takahashi and Soda with cubic Lovelock term, D=7 (n=5), K=1, any Lambda: full linearised field equations, exact mod p.
base metric in nb coordinates (t,r,th[,chi]) + several warped round spheres."""
import random, itertools, sys
from field_equations_charged import *
def field(G, warps, coef, D):      # G nb x nb of polys; warps [(R, dim)]
    nb = len(G); hf = inv0(2)
    # inverse to first order in eps and degree 2: Newton from the value at the point
    g0 = [[G[a][b].get(Z4, 0) for b in range(nb)] for a in range(nb)]
    M = [[*g0[i], *[int(i == j) for j in range(nb)]] for i in range(nb)]
    for i in range(nb):
        k = next(k for k in range(i, nb) if M[k][i] % p); M[i], M[k] = M[k], M[i]; v = inv0(M[i][i]); M[i] = [x * v % p for x in M[i]]
        for j in range(nb):
            if j != i: c = M[j][i]; M[j] = [(x - c * y) % p for x, y in zip(M[j], M[i])]
    Gi = [[P({Z4: M[a][nb + b]}) for b in range(nb)] for a in range(nb)]; mm = lambda A, B: [[pa(*[pm(A[a][e], B[e][b]) for e in range(nb)]) for b in range(nb)] for a in range(nb)]
    for _ in range(3): GG = mm(G, Gi); Gi = mm(Gi, [[pa({Z4: 2} if a == b else {}, ps(-1, GG[a][b])) for b in range(nb)] for a in range(nb)])
    pdd = lambda a, m: pd(a, m) if m < 3 else {}
    dG = [[[pdd(G[a][b], e) for e in range(nb)] for b in range(nb)] for a in range(nb)]; R3 = range(nb)
    Ga = [[[ps(hf, pa(*[pm(Gi[a][e], pa(dG[e][b][q], dG[e][q][b], ps(-1, dG[b][q][e]))) for e in R3])) for q in R3] for b in R3] for a in R3]
    gv = [[[val(Ga[a][b][q]) for q in R3] for b in R3] for a in R3]; Giv = [[val(Gi[a][b]) for b in R3] for a in R3]
    def rie(a, b, e, h):
        o = val(pa(pdd(Ga[a][h][b], e), ps(-1, pdd(Ga[a][e][b], h))))
        for q in R3: o = da(o, da(dm(gv[a][e][q], gv[q][h][b]), ds(-1, dm(gv[a][h][q], gv[q][e][b]))))
        return o
    Rm = {}
    for a, b in itertools.combinations(R3, 2):
        for e, h in itertools.combinations(R3, 2):
            o = (0, 0)
            for q in R3: o = da(o, dm(Giv[b][q], rie(a, q, e, h)))
            Rm.setdefault((a, b), {})[(e, h)] = o
    pos = nb; blocks = []
    for R, dim in warps:
        dR = [pdd(R, a) for a in R3]; Ri = dinv(val(R)); blocks.append((list(range(pos, pos + dim)), dR, Ri)); pos += dim
        he = [[da(val(pdd(dR[a], b)), ds(-1, val(pa(*[pm(Ga[e][a][b], dR[e]) for e in R3])))) for b in R3] for a in R3]
        for a in R3:
            for b in R3:
                o = (0, 0)
                for e in R3: o = da(o, dm(Giv[a][e], he[e][b]))
                for i in blocks[-1][0]: Rm.setdefault((a, i), {})[(b, i)] = ds(-1, dm(o, Ri))
    for x, (I1, d1, r1) in enumerate(blocks):
        for y, (I2, d2, r2) in enumerate(blocks[x:], x):
            g_ = (0, 0)
            for a in R3:
                for b in R3: g_ = da(g_, dm(Giv[a][b], dm(val(d1[a]), val(d2[b]))))
            o = dm(da((1 if x == y else 0, 0), ds(-1, g_)), dm(r1, r2))
            for i in I1:
                for j in I2:
                    if i < j: Rm.setdefault((i, j), {})[(i, j)] = o
    assert pos == D; return lovelock(Rm, D, coef)
def bgd(n, rnd, deg):
    c = [rnd(), 1] + [rnd() for _ in range(deg - 1)]; r0, psi0 = rnd(), rnd(); r = [r0, 1] + [0] * (N - 2); ri = inv(r)
    def W(psi, dv=0):
        o = con(0)
        for k in range(len(c) - 1, -1 + dv, -1): o = add(mul(o, psi), con(c[k] * (k if dv else 1)))
        return o
    psi = con(psi0); W1 = W(psi, 1)[0]; mu = W(psi)[0] * pow(r0, n + 1, p) % p; rhs = sc(mu, pw(ri, n + 1))
    for k in range(1, N): e = (W(psi)[k] - rhs[k]) % p; psi[k] = (psi[k] - e * inv0(W1)) % p
    return c, r, ri, add(con(1), sc(-1, mul(mul(r, r), psi))), mul(pw(r, n - 1), W(psi, 1))
def esig(a, sig): return P({(i, j, 0, 1): pow(sig, i, p) * (inv0(2) if i == 2 else 1) * a[j] for i in range(3) for j in range(3 - i)})
uni = lambda a: P({(0, j, 0, 0): a[j] for j in range(3)}); th = lambda a, e=0: P({(0, 0, j, e): a[j] for j in range(3)})
def trig(rnd): x = rnd(); q = inv0(1 + x * x); return 2 * x * q % p, (1 - x * x) * q % p
def tensor(seed, ch=0):
    rg = random.Random(seed); rnd = lambda: rg.randrange(2, p - 2); n = 5; c, r, ri, f, T = bgd(n, rnd, 3); T1 = d(T); sig = rnd(); gt = rnd(); h = inv0(2)
    s, k = trig(rnd); H1 = [k * inv0(s) % p]; H2 = [-s * inv0(k) % p]             # H=cot, -tan ; H' = -1-H^2
    for H in (H1, H2): H.append((-1 - H[0] ** 2) % p); H.append(-2 * H[0] * H[1] * h % p)   # Taylor coefficients to order 2
    H1 += [0] * (N - 3); H2 += [0] * (N - 3)
    # full series of cot, -tan
    for H in (H1, H2):
        for j in range(N - 1): H[j + 1] = -(int(j == 0) + sum(H[i] * H[j - i] for i in range(j + 1))) * inv0(j + 1) % p
    al = [rnd(), rnd()] + [0] * (N - 2)
    def bd(al): # be, de from trace and divergence: be+de=-al/2 ; al'+2H1(al-be)+2H2(al-de)=0
        S_ = sc(-h, al); rhs = add(d(al), sc(2, mul(H1, al)), sc(2, mul(H2, add(al, sc(-1, S_))))); be = mul(rhs, inv(sc(2, add(H1, sc(-1, H2))))); return be, add(S_, sc(-1, be))
    for j in range(2, N - 1):
        be, de = bd(al); e = add(d(d(al)), mul(sc(2, add(H1, H2)), d(al)), sc(-4, add(mul(mul(H1, H1), add(al, sc(-1, be))), mul(mul(H2, H2), add(al, sc(-1, de))))), sc(gt, al))[j - 2]
        # the coefficient of al_j in e_{j-2} is not only j(j-1), because be contains al'; solve linearly
        al[j] = 1; be, de = bd(al); e1 = add(d(d(al)), mul(sc(2, add(H1, H2)), d(al)), sc(-4, add(mul(mul(H1, H1), add(al, sc(-1, be))), mul(mul(H2, H2), add(al, sc(-1, de))))), sc(gt, al))[j - 2]; al[j] = -e * inv0(e1 - e) % p
    be, de = bd(al)
    # phi: T' phi_tt = f^2 T' phi'' + f^2 T' (r^2 f T')'/(r^2 f T') phi' - (2+gt) f T''/((n-2) r) phi    (21) of 1209.2867, l(l+n-1)=gt+2
    a = [rnd(), rnd()] + [0] * (N - 2); q = mul(mul(r, r), mul(f, T1)); g2 = (gt + 2 + ch) % p
    for j in range(2, N):
        res = add(mul(f, d(mul(q, d(a)))), sc(-g2 * inv0(n - 2), mul(mul(r, f), mul(d(T1), a))), sc(-sig * sig, mul(mul(r, r), mul(T1, a))))[j - 2]; a[j] = -res * inv0(f[0] * q[0] * j * (j - 1)) % p
    h_ = esig(a, sig); r2 = uni(mul(r, r)); sn = P({Z4: s, (0, 0, 1, 0): k, (0, 0, 2, 0): -s * h}); cn = P({Z4: k, (0, 0, 1, 0): -s, (0, 0, 2, 0): -k * h})
    G = [[uni(sc(-1, f)), {}, {}], [{}, uni(inv(f)), {}], [{}, {}, pm(r2, pa(ONE, pm(h_, th(al))))]]
    E = field(G, [(pm(pm(uni(r), sn), pa(ONE, ps(h, pm(h_, th(be))))), 2), (pm(pm(uni(r), cn), pa(ONE, ps(h, pm(h_, th(de))))), 2)], c, 7)
    return all(x[0] == 0 for x in E.values()), sum(1 for x in E.values() if x[1])
def vector(seed, ch=0):
    rg = random.Random(seed); rnd = lambda: rg.randrange(2, p - 2); n = 5; c, r, ri, f, T = bgd(n, rnd, 3); T1 = d(T); sig = rnd(); gv = rnd(); h = inv0(2); ka = (gv * inv0(n - 1) - 1 + ch) % p
    s, k = trig(rnd); v0, v1 = rnd(), rnd(); ct, tn = k * inv0(s), s * inv0(k); v2 = (-(3 * ct + tn) * v1 - (gv + n - 1) * v0) % p; V = [v0, v1, v2 * h]
    w = [rnd(), rnd()] + [0] * (N - 2); q = mul(f, mul(mul(ri, ri), inv(T1)))
    for j in range(2, N): res = add(d(mul(q, d(w))), sc(-ka, mul(mul(pw(ri, 3), inv(T)), w)), sc(-sig * sig, mul(mul(mul(ri, ri), inv(mul(T1, f))), w)))[j - 2]; w[j] = -res * inv0(q[0] * j * (j - 1)) % p
    ht = sc(inv0(sig), mul(mul(f, inv(T1)), d(w))); hr = mul(w, inv(mul(f, T1))); r2 = mul(r, r); sn = P({Z4: s, (0, 0, 1, 0): k, (0, 0, 2, 0): -s * h}); cn = P({Z4: k, (0, 0, 1, 0): -s, (0, 0, 2, 0): -k * h})
    A = pm(esig(ht, sig), th(V)); B = pm(esig(hr, sig), th(V))
    G = [[uni(sc(-1, f)), {}, {}, A], [{}, uni(inv(f)), {}, B], [{}, {}, uni(r2), {}], [A, B, {}, pm(uni(r2), pm(cn, cn))]]
    E = field(G, [(pm(uni(r), sn), 3)], c, 7); return all(x[0] == 0 for x in E.values()), sum(1 for x in E.values() if x[1])
if __name__ == '__main__':
    s = [run(5, k, 3, 0, False) for k in (1, 2)]; t = [tensor(k) for k in (1, 2, 3)]; v = [vector(k) for k in (1, 2, 3)]; c = [run(5, 1, 3, 3, False)[1], tensor(1, 1)[1], vector(1, 1)[1]]
    print('D=7, cubic W; (background, nonzero first-order field equations): scalar', [x[:2] for x in s], ' tensor', t, ' vector', v, ' controls', c)
    assert all(x[0] and x[1] == 0 and not x[2] for x in s) and all(x[0] and x[1] == 0 for x in t + v) and min(c) > 0; print('RESULT ALL CHECKS PASSED')
