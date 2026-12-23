# Input for the frame equations: Riemann tensor and its covariant derivatives at one point, in an orthonormal frame, for ANY metric given by Taylor jets.
import itertools, numpy as np
ETA = np.diag([-1., 1, 1, 1])
class Jets:                                                # truncated polynomials in nv variables, last axis = monomials
    def __init__(s, nv, order):
        s.nv, s.order = nv, order; s.mon = sorted([m for m in itertools.product(range(order+1), repeat=nv) if sum(m) <= order], key=lambda m: (sum(m), m))
        s.ix = {m: i for i, m in enumerate(s.mon)}; s.n = len(s.mon); s.tab = []
        for i, m in enumerate(s.mon):
            js = [j for j, k in enumerate(s.mon) if sum(m)+sum(k) <= order]; s.tab.append((np.array(js), np.array([s.ix[tuple(np.add(m, s.mon[j]))] for j in js])))
        s.D = []
        for v in range(nv):
            f, t, c = [], [], []
            for i, m in enumerate(s.mon):
                if m[v]: k = list(m); k[v] -= 1; f.append(i); t.append(s.ix[tuple(k)]); c.append(m[v])
            s.D.append((np.array(f), np.array(t), np.array(c, float)))
    def const(s, x): x = np.asarray(x, float); o = np.zeros(x.shape + (s.n,)); o[..., 0] = x; return o
    def var(s, v, x0): o = s.const(x0); m = [0]*s.nv; m[v] = 1; o[s.ix[tuple(m)]] = 1; return o
    def mul(s, sub, A, B):                                 # einsum over tensor indices, product in the monomials
        i, o = sub.split('->'); a, b = i.split(','); out = None
        for k in range(s.n):
            if not A[..., k].any(): continue
            js, os = s.tab[k]; r = np.einsum(a + ',' + b + 'Z->' + o + 'Z', A[..., k], B[..., js])
            if out is None: out = np.zeros(r.shape[:-1] + (s.n,))
            out[..., os] += r
        return out
    def m(s, A, B): return s.mul(',->', A, B)
    def inv(s, A):                                         # scalar inverse
        z = A[..., 0]; e = -A/z; e[..., 0] = 0; t = s.const(1.0); out = t.copy()
        for _ in range(s.order): t = s.m(e, t) if e.any() else 0*t; out = out + t
        return out/z
    def minv(s, G):                                        # matrix inverse by Newton steps
        X = s.const(np.linalg.inv(G[..., 0]))
        for _ in range(3): X = 2*X - s.mul('ab,bc->ac', s.mul('ab,bc->ac', X, G), X)
        return X
    def d(s, A, J):                                        # new first index = coordinate; J[mu][v] = d s_v / d x^mu
        out = np.zeros((4,) + A.shape)
        for v in range(s.nv):
            f, t, c = s.D[v]; q = np.zeros(A.shape); q[..., t] = A[..., f]*c
            for m in range(4):
                if J[m][v]: out[m] += J[m][v]*q
        return out
def killing(P, g, J, e, mu):                               # coordinate vector d_mu: frame components K^a and grad_a K_b (d_mu must be a symmetry)
    dK = P.d(g[mu], J)[..., 0]; kk = (dK - dK.T)/2; return ETA@(e@g[mu, :, 0]), e@kk@e.T
def tower(P, g, J, nmax=3):
    # returns [R_abcd, nabla_e R_abcd, nabla_f nabla_e R_abcd, ...] in an orthonormal frame at the point; first index = last derivative; and the frame
    gi = P.minv(g); dg = P.d(g, J); low = (np.einsum('cabZ->abcZ', dg) + np.einsum('bacZ->abcZ', dg) - dg)/2    # low[a][b][c] = Gamma_{a,bc}
    Gm = P.mul('ae,ebc->abc', gi, low); dG = P.d(Gm, J); GG = P.mul('ace,edb->abcd', Gm, Gm); K = np.einsum('cadbZ->abcdZ', dG) + GG
    R = P.mul('ae,ebcd->abcd', g, K - np.einsum('abcdZ->abdcZ', K)); out = [R]
    for n in range(nmax):
        T = out[-1]; D = P.d(T, J); k = T.ndim - 1; idx = 'abcdefgh'[:k]
        for p in range(k): D = D - P.mul('ymn,' + idx[:p] + 'y' + idx[p+1:] + '->m' + idx[:p] + 'n' + idx[p+1:], Gm, T)
        out.append(D)
    w, U = np.linalg.eigh(g[..., 0]); e = (U/np.sqrt(np.abs(w))).T; e = e*np.sign(np.linalg.det(e))              # e[a][mu], e[0] timelike
    res = []
    for T in out:
        T = T[..., 0]
        for _ in range(T.ndim): T = np.tensordot(T, e, axes=(0, 1))
        res.append(T)
    return res, e
def kerr(a, r0, x0, nmax=3, M=1.0, bad=0.0):
    P = Jets(2, nmax + 2); r, x = P.var(0, r0), P.var(1, x0); m, c = P.m, P.const; J = np.zeros((4, 2)); J[1, 0] = J[2, 1] = 1
    R2 = m(r, r) + c(a*a); Sg = m(r, r) + a*a*m(x, x); s2 = c(1.) - m(x, x); G = 2*M*m(r, P.inv(Sg)); G = G + bad*m(G, m(x, x)); Dl = R2 - 2*M*r; g = np.zeros((4, 4, P.n))
    g[0, 0] = G - c(1.); g[0, 3] = g[3, 0] = -a*m(s2, G); g[3, 3] = m(s2, R2 + a*a*m(s2, G)); g[1, 1] = m(Sg, P.inv(Dl)); g[2, 2] = m(Sg, P.inv(s2)); T, e = tower(P, g, J, nmax); return T, e, [killing(P, g, J, e, 0), killing(P, g, J, e, 3)]
def truth(P, g, v, f0, J, e):                              # state (b, nu, W) of a known v; f0 = flat metric at the point
    s = -v[:, 0]@np.linalg.solve(f0, v[:, 0]); nu = s/(1 - s); u = -np.linalg.solve(g[..., 0], v[:, 0])/np.sqrt(nu); ub = np.linalg.solve(e.T, u); sg = np.sign(ub[0]); b = sg*ub[1:]
    dv = P.d(v, J)[..., 0]; L = boost(b); fr = L@e; Fs = (fr@(dv - dv.T)@fr.T)[1:, 1:]; W = -sg*np.array([Fs[2, 1] - Fs[1, 2], Fs[0, 2] - Fs[2, 0], Fs[1, 0] - Fs[0, 1]])/4/np.sqrt(nu)
    return np.concatenate([b, [nu], W])
def boost(b):
    g = np.sqrt(1 + b@b); L = np.zeros((4, 4)); L[0, 0] = g; L[0, 1:] = L[1:, 0] = b; L[1:, 1:] = np.eye(3) + np.outer(b, b)/(1 + g); return L
def manufactured(rng, nmax=3, nv=2, size=0.3, bump=0.0):
    # g = Minkowski + v v with a random polynomial timelike v (with vorticity); bump != 0 adds a random symmetric tensor of degree >= 2: then no v should exist
    P = Jets(nv, nmax + 2); J = np.eye(4) if nv == 4 else rng.normal(size=(4, nv)); v = rng.normal(size=(4, P.n))*size; v[:, 0] = rng.normal(size=4)*.15; v[0, 0] = -0.8
    g = P.const(ETA) + P.mul('a,b->ab', v, v); z = None if bump else 0
    if bump: B = rng.normal(size=g.shape)*bump; B[..., :1+nv] = 0; g = g + B + np.einsum('abZ->baZ', B)
    T, e = tower(P, g, J, nmax); return T, e, None, (truth(P, g, v, ETA, J, e) if z == 0 else None)
def manufactured_sym(rng, nmax=3, size=0.25, bump=0.0):
    # the same with v(rho, z) invariant under d_t and d_phi of Minkowski space; coordinates t, rho, z, phi
    P = Jets(2, nmax + 2); J = np.zeros((4, 2)); J[1, 0] = J[2, 1] = 1; rho = P.var(0, 1.3); v = rng.normal(size=(4, P.n))*size; v[:, 0] = rng.normal(size=4)*.15; v[0, 0] = -0.8
    f = P.const(ETA); f[3, 3] = P.m(rho, rho); g = f + P.mul('a,b->ab', v, v)
    if bump: B = rng.normal(size=g.shape)*bump; B[..., :3] = 0; g = g + B + np.einsum('abZ->baZ', B)
    T, e = tower(P, g, J, nmax); return T, e, [killing(P, g, J, e, 0), killing(P, g, J, e, 3)], (None if bump else truth(P, g, v, f[..., 0], J, e))
