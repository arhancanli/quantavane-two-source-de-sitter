"""Certificates that exclude critical points with V > 0 in the so(6-q,q) theories (five dimensions, all 42 scalar fields), at a given point x of the slice.
V = Q_x(Y,Y), Y symmetric 6x6 of signature (6-q,q), Y = P - N, P,N >= 0, PN = 0, rank N = q.  At a critical point: Q(Y,P) = (6-q) lam, Q(Y,N) = -q lam, V = 6 lam, D(Y,Y) = 0
for D = sum_u mu_u tanh(2x_u) dQ/d(2x_u).  Certificate:  D(Y,Y) = a Q(Y,P) - b Q(Y,N) + Rem(P,N),  Rem >= 0,  (6-q) a + q b > 0.   Then lam <= 0.
Rem is a sum of: squares; 2x2 minors of P with a non-negative matrix; <P(x)N,W>, W >= 0; terms in PN = 0; for N: 2x2 minors (q=1: with any sign, they vanish; q>=2: non-negative matrix)
and, only for rank N <= 2, 2 tr(wNwN) - (tr wN)^2 >= 0 summed with a non-negative matrix.  All of it is invariant under a finite symmetry group, so that only blocks of size 6 and 2 remain.
modes:  scan SEED SECONDS | exact SEED SECONDS | box SEED SECONDS XMAX | control"""
import sys, time, json, itertools
from fractions import Fraction as F
import numpy as np
IN = {1: (1, 2), 2: (0, 2), 3: (0, 1)}      # u=2,3,4 (as 1,2,3) -> positions of the two planes s,t
KEYS = ['p+', 'p-', 'z'] + [k + l + str(u) for k in 'ad' for l in '+-' for u in (1, 2, 3)]
def forms(c, s, z, mu, num=float):
    """blocks of D and Q; planes s=2,3,4: p+-=(Y_1s,1s +- Y_ut,ut)/sqrt2, z=Y_1s,ut; a+-=(Y_1s,1t +- Y_us,ut)/sqrt2, d+-=(Y_1s,us +- Y_1t,ut)/sqrt2"""
    P = c[0]*c[1]*c[2]*c[3]; pi = s[0]*s[1]*s[2]*s[3]; S = sum(v*v for v in s); nu = [m*v for m, v in zip(mu, z)]; T = sum(nu); M = sum(mu); D, Q = {}, {}; o = num(0)
    di = lambda v: [[v if i == j else o for j in range(3)] for i in range(3)]
    D['p+'], D['p-'], D['z'] = di(P*T - M*pi), di(P*T + M*pi), di(2*sum(m*v*v for m, v in zip(mu, s))); Q['p+'], Q['p-'], Q['z'] = di(P - pi - 1), di(P + pi + 1), di(4 + S)
    for u in (1, 2, 3):
        i, j = IN[u]; a, b = i + 1, j + 1; C1, C2, S1, S2 = c[0]*c[u], c[a]*c[b], s[0]*s[u], s[a]*s[b]; n1, n2, m1, m2 = nu[0] + nu[u], nu[a] + nu[b], mu[0] + mu[u], mu[a] + mu[b]
        g1, g2 = s[0]**2 + s[u]**2, s[a]**2 + s[b]**2; h1, h2 = mu[0]*s[0]**2 + mu[u]*s[u]**2, mu[a]*s[a]**2 + mu[b]*s[b]**2
        for K, v in ((D, (-(C1*n1 + C2*n2), -(C1*n1 - C2*n2), -2*(m1*S1 + m2*S2))), (Q, (-(C1 + C2), -(C1 - C2), -2*(S1 + S2)))):
            for k, w in zip(('p+', 'p-', 'z'), v): K[k][i][j] = K[k][j][i] = w
        for g, l in ((1, '+'), (-1, '-')):
            D['a%s%d' % (l, u)] = [[C1*(n1*(4 + g2) + 2*h2) - g*S1*(m1*g2 + 2*h2) + g*2*m2*S2]]; Q['a%s%d' % (l, u)] = [[C1*(4 + g2) - g*S1*g2 + g*2*S2]]
            D['d%s%d' % (l, u)] = [[C2*(n2*(4 + g1) + 2*h1) - g*S2*(m2*g1 + 2*h1) + g*2*m1*S1]]; Q['d%s%d' % (l, u)] = [[C2*(4 + g1) - g*S2*g1 + g*2*S1]]
    return D, Q, P
# ---- constant tables: every functional as a list (block, i, j, coefficient) from brute force on 6x6 matrices
OPP = [5, 4, 3, 2, 1, 0]; R2 = 2**-.5
def basis():
    B = {}; e = np.eye(6); sy = lambda i, j: (np.outer(e[i], e[j]) + np.outer(e[j], e[i]))
    for k, g in (('p+', 1), ('p-', -1)): B[k] = [(np.outer(e[s], e[s]) + g*np.outer(e[OPP[s]], e[OPP[s]]))*R2 for s in range(3)]
    B['z'] = [sy(s, OPP[s]) for s in range(3)]
    for u, (i, j) in IN.items():
        for g, l in ((1, '+'), (-1, '-')): B['a%s%d' % (l, u)] = [(sy(i, j) + g*sy(OPP[j], OPP[i]))*R2]; B['d%s%d' % (l, u)] = [(sy(i, OPP[j]) + g*sy(j, OPP[i]))*R2]
    return B
BA = basis(); DIM = {k: len(v) for k, v in BA.items()}
def table(f):        # f(X,Y) bilinear on symmetric matrices -> block matrices (checked to be block diagonal)
    out = {k: np.array([[f(x, y) for y in BA[k]] for x in BA[k]]) for k in KEYS}; rng = np.random.default_rng(1)
    for _ in range(2):
        A = {k: rng.normal(size=DIM[k]) for k in KEYS}; C = {k: rng.normal(size=DIM[k]) for k in KEYS}; X, Y = (sum(v*b for k in KEYS for v, b in zip(q[k], BA[k])) for q in (A, C))
        assert abs(f(X, Y) - sum(A[k]@out[k]@C[k] for k in KEYS)) < 1e-9
    return out
L2 = list(itertools.combinations(range(6), 2)); li = {p: i for i, p in enumerate(L2)}
def wedge(i, j): return (li[i, j], 1) if i < j else (li[j, i], -1)
def adapted(space):   # invariant blocks of Lambda^2 (15) and R6xR6 (36): lists of 3 or 1 (2) vectors
    bl = {}
    if space == 'L':
        def v(*t):
            x = np.zeros(15)
            for i, j, c in t: k, s = wedge(i, j); x[k] += s*c
            return x
        bl['U'] = [v((s, OPP[s], 1)) for s in range(3)]
        for u, (i, j) in IN.items():
            for g, l in ((1, '+'), (-1, '-')): bl['w%s%d' % (l, u)] = [v((i, j, 1), (OPP[i], OPP[j], g))]; bl['y%s%d' % (l, u)] = [v((i, OPP[j], 1), (OPP[i], j, -g))]
        return bl
    v = lambda *t: sum(c*np.eye(36)[6*i + j] for i, j, c in t)
    for g, l in ((1, '+'), (-1, '-')):
        bl['E' + l] = [v((s, s, 1), (OPP[s], OPP[s], g)) for s in range(3)]; bl['G' + l] = [v((s, OPP[s], 1), (OPP[s], s, g)) for s in range(3)]
        for u, (i, j) in IN.items(): bl['x%s%d' % (l, u)] = [v((i, j, 1), (OPP[i], OPP[j], g)), v((j, i, 1), (OPP[j], OPP[i], g))]; bl['q%s%d' % (l, u)] = [v((i, OPP[j], 1), (OPP[i], j, -g)), v((OPP[j], i, 1), (j, OPP[i], -g))]
    return bl
LA, LB = np.array(L2).T
def lam2(P, N): a, b, c, d = LA[:, None], LB[:, None], LA[None], LB[None]; return (P[a, c]*N[b, d] + P[b, d]*N[a, c] - P[a, d]*N[b, c] - P[b, c]*N[a, d])/2
def sym(f): return lambda X, Y: (f(X, Y) + f(Y, X))/2
def build():
    Lb, Tb = adapted('L'), adapted('T'); TL, TT, TK = {}, {}, {}
    for k, vs in Lb.items():
        for i in range(len(vs)):
            for j in range(i, len(vs)): TL[k, i, j] = table(lambda X, Y, a=vs[i], b=vs[j]: a@lam2(X, Y)@b)
    for k, vs in Tb.items():
        for i in range(len(vs)):
            for j in range(i, len(vs)): TT[k, i, j] = table(lambda X, Y, a=vs[i].reshape(6, 6), b=vs[j].reshape(6, 6): (np.sum((X@b@Y)*a) + np.sum((X@a@Y)*b))/2)
    for k in KEYS:
        for i in range(DIM[k]):
            for j in range(i, DIM[k]): TK[k, i, j] = table(sym(lambda X, Y, a=BA[k][i], b=BA[k][j]: 2*np.trace(a@X@b@Y) - np.trace(a@X)*np.trace(b@Y)))
    TO = [table(lambda X, Y, s=s: (sum((X@Y)[k, k] for k in (s, OPP[s])))) for s in range(3)]
    return Lb, Tb, TL, TT, TK, TO
Lb, Tb, TL, TT, TK, TO = build()
def lin(tabs, W, k):   # sum over i<=j of W_ij (2 - delta) * table
    n = 0
    for (b, i, j), t in tabs.items():
        if b in W and np.abs(t[k]).max() > 1e-12: n = n + W[b][i, j]*((1 if i == j else 2)*t[k])
    return n
CACHE = {}
def problem(q, mode, tie):
    import cvxpy as cp
    if (q, mode, tie) in CACHE: return CACHE[q, mode, tie]
    m = cp.Variable(4, nonneg=True); a, b, t = cp.Variable(), cp.Variable(), cp.Variable(); par = {}
    for k in KEYS: par[k] = [cp.Parameter((DIM[k], DIM[k]), symmetric=DIM[k] > 1) for _ in range(5)]
    fr = cp.Parameter(nonneg=True); zp = cp.Parameter(4, nonneg=True)
    psd = lambda bl: {k: cp.Variable((len(v), len(v)), PSD=True) if len(v) > 1 else cp.Variable((1, 1), nonneg=True) for k, v in bl.items()}
    WP, WT = psd(Lb), psd(Tb); WN = {k: cp.Variable((len(v), len(v)), symmetric=len(v) > 1) for k, v in Lb.items()} if q == 1 else psd(Lb); WK = psd(BA) if q == 2 else {}; th = cp.Variable(3); con = [zp@m == 1]
    if tie: con += [b == -a, m[1] == m[0], m[2] == m[0], m[3] == m[0]]
    for k in KEYS:
        D = sum(m[r]*par[k][r] for r in range(4)); Q = par[k][4]; PP = D - a*Q - lin(TL, WP, k); NN = D - b*Q - lin(TL, WN, k) - lin(TK, WK, k); PN = -D + a*Q/2 + b*Q/2 - lin(TT, WT, k)/2 - sum(th[r]*TO[r][k] for r in range(3))/2
        con.append(cp.bmat([[PP, PN], [PN.T, NN]]) - (t*np.eye(2*DIM[k]) if mode == 'interior' else 0) >> 0)
    val = (6 - q)*a + q*b
    if mode == 'interior': con += [val == fr, t <= 1] + [W - t*np.eye(W.shape[0]) >> 0 for G in (WP, WT, WK) + ((WN,) if q >= 2 else ()) for W in G.values()]
    CACHE[q, mode, tie] = (cp.Problem(cp.Maximize(t if mode == 'interior' else val), con), par, fr, zp, m, a, b, WP, WT, WN, WK, th); return CACHE[q, mode, tie]
def solve(c, s, z, q, mode='value', tie=False, frac=None):
    """flow normalised by sum mu_u z_u = 1; forms divided by P"""
    pr, par, fr, zp, m, a, b, WP, WT, WN, WK, th = problem(q, mode, tie)
    for r in range(4):
        D, Q, P = forms(c, s, z, [1. if i == r else 0. for i in range(4)])
        for k in KEYS: par[k][r].value = np.array(D[k])/P; par[k][4].value = np.array(Q[k])/P
    zp.value = np.array(z)
    if frac is not None: fr.value = frac
    st = 'fail'
    for sol in ('CLARABEL', 'SCS'):
        try: pr.solve(solver=sol); st = pr.status
        except Exception: continue
        if a.value is not None: break
    if a.value is None: return st, None, None
    return st, pr.value, dict(mu=m.value, a=float(a.value), b=float(b.value), WP={k: v.value for k, v in WP.items()}, WT={k: v.value for k, v in WT.items()}, WN={k: v.value for k, v in WN.items()}, WK={k: v.value for k, v in WK.items()}, th=th.value)
def ldl_pos(M):        # exact: positive definite?
    n = len(M); M = [r[:] for r in M]
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = M[i][k]/M[k][k]
            for j in range(k, n): M[i][j] -= f*M[k][j]
    return True
def exact_check(cF, sF, zF, q, sol, den=10**7):
    """rounds all multipliers to rationals and proves with fractions that every block and every multiplier is positive definite and (6-q)a + qb > 0"""
    r = lambda v: F(round(float(v)*den), den); mu = [max(F(0), r(v)) for v in sol['mu']]; a, b = r(sol['a']), r(sol['b']); D, Q, P = forms(cF, sF, zF, mu, F); D = {k: [[v/P for v in row] for row in D[k]] for k in KEYS}; Q = {k: [[v/P for v in row] for row in Q[k]] for k in KEYS}
    rt = lambda x: F(round(x*8), 8)           # tables are multiples of 1/8
    R = {n: {k: [[r((M[i][j] + M[j][i])/2) for j in range(len(M))] for i in range(len(M))] for k, M in sol[n].items()} for n in ('WP', 'WT', 'WN', 'WK')}; th = [r(v) for v in sol['th']]
    for n in ('WP', 'WT') + (('WN', 'WK') if q >= 2 else ()):
        for k, M in R[n].items():
            if not ldl_pos([[M[i][j] + (F(1, den) if i == j else 0) for j in range(len(M))] for i in range(len(M))]): return False
            for i in range(len(M)): M[i][i] += F(1, den)
    def add(tabs, W, k):
        n = DIM[k]; out = [[F(0)]*n for _ in range(n)]
        for (g, i, j), t in tabs.items():
            if g in W:
                w = W[g][i][j]*(1 if i == j else 2)
                for x in range(n):
                    for y in range(n):
                        assert abs(t[k][x, y]*8 - round(t[k][x, y]*8)) < 1e-9
                        out[x][y] += w*rt(t[k][x, y])
        return out
    for k in KEYS:
        n = DIM[k]; A, B, C, K = add(TL, R['WP'], k), add(TL, R['WN'], k), add(TT, R['WT'], k), add(TK, R['WK'], k); M = [[F(0)]*(2*n) for _ in range(2*n)]
        for i in range(n):
            for j in range(n):
                o = sum(th[s]*rt(TO[s][k][i, j]) for s in range(3)); M[i][j] = D[k][i][j] - a*Q[k][i][j] - A[i][j]; M[n + i][n + j] = D[k][i][j] - b*Q[k][i][j] - B[i][j] - K[i][j]; M[i][n + j] = M[n + j][i] = -D[k][i][j] + (a + b)/2*Q[k][i][j] - C[i][j]/2 - o/2
        if not ldl_pos(M): return False
    return (6 - q)*a + q*b > 0
class I:             # interval with outward rounding (floating point, one unit in the last place on each side of every operation)
    __slots__ = ('l', 'h')
    def __init__(self, l, h=None): self.l = float(l); self.h = float(l if h is None else h)
    @staticmethod
    def up(l, h): return I(np.nextafter(l, -np.inf), np.nextafter(h, np.inf))
    @staticmethod
    def of(v): return v if isinstance(v, I) else I(v)
    def __add__(a, b): b = I.of(b); return I.up(a.l + b.l, a.h + b.h)
    __radd__ = __add__
    def __neg__(a): return I(-a.h, -a.l)
    def __sub__(a, b): return a + (-I.of(b))
    def __rsub__(a, b): return I.of(b) + (-a)
    def __mul__(a, b): b = I.of(b); p = (a.l*b.l, a.l*b.h, a.h*b.l, a.h*b.h); return I.up(min(p), max(p))
    __rmul__ = __mul__
    def __pow__(a, n):
        assert n == 2
        q = (a.l*a.l, a.h*a.h); return I.up(0. if a.l <= 0 <= a.h else min(q), max(q))
def box_forms(x, w, mu):
    """blocks of D and Q for all x' with |x'_r - x_r| <= w (cosh, sinh, tanh of numpy are widened by 4e-15 relative)"""
    e = 4e-15; c, s, z = [], [], []
    for v in x:
        l, h = 2*(v - w), 2*(v + w); cl = 1. if l <= 0 <= h else min(np.cosh(l), np.cosh(h)); ch = max(np.cosh(l), np.cosh(h)); c.append(I(cl*(1 - e), ch*(1 + e))); sl, sh = np.sinh(l), np.sinh(h); s.append(I(sl - e*abs(sl), sh + e*abs(sh)))
        tl, th = np.tanh(l), np.tanh(h); z.append(I(tl - e*abs(tl), th + e*abs(th))**2)
    return forms(c, s, z, [float(m) for m in mu], I)
def box_check(x, w, q, sol, P0):
    """rigorous up to the correctness of IEEE arithmetic: the fixed multipliers P0*W certify every point of the box.  Multipliers are moved into the cones by a shift 1e-11."""
    a, b = sol['a'], sol['b']; mu = [max(0., float(m)) for m in sol['mu']]
    if not (6 - q)*a + q*b > 1e-9: return False
    G = {}
    for n in ('WP', 'WT', 'WN', 'WK'):
        G[n] = {}
        for k, M in sol[n].items():
            M = (np.array(M) + np.array(M).T)/2
            if n in ('WP', 'WT') or q >= 2:
                M = M + 1e-11*np.eye(len(M))
                if np.linalg.eigvalsh(M)[0] < 1e-13*max(1, np.abs(M).max()): return False
            G[n][k] = P0*M
    D, Q, _ = box_forms(x, w, mu)
    for k in KEYS:
        n = DIM[k]; z0 = np.zeros((n, n)); A, B, C, K = (lin(t, G[g], k) + z0 for t, g in ((TL, 'WP'), (TL, 'WN'), (TT, 'WT'), (TK, 'WK'))); O = sum(P0*sol['th'][r]*TO[r][k] for r in range(3)); lo, hi = np.zeros((2*n, 2*n)), np.zeros((2*n, 2*n))
        for i in range(n):
            for j in range(n):
                Dk, Qk = I.of(D[k][i][j]), I.of(Q[k][i][j]); PP = Dk - a*Qk; NN = Dk - b*Qk; PN = (a + b)/2*Qk - Dk; f = 1e-13*(np.abs(A).max() + np.abs(B).max() + np.abs(C).max() + np.abs(K).max() + np.abs(O).max())
                for (r, t), E, d in (((i, j), PP, A[i, j]), ((n + i, n + j), NN, B[i, j] + K[i, j]), ((i, n + j), PN, C[i, j]/2 + O[i, j]/2), ((n + j, i), PN, C[i, j]/2 + O[i, j]/2)): lo[r, t] = E.l - d - f; hi[r, t] = E.h - d + f
        mid, rad = (lo + hi)/2, (hi - lo)/2*(1 + 1e-12); mid = (mid + mid.T)/2; dg = np.diag(mid)
        if dg.min() <= 0: return False
        sc = 1/np.sqrt(dg); m2 = mid*np.outer(sc, sc); r2 = rad*np.outer(sc, sc)
        if np.linalg.eigvalsh(m2)[0] <= r2.sum(1).max()*(1 + 1e-9) + 1e-12*n: return False
    return True
def cs(x): x = np.asarray(x, float); return np.cosh(2*x), np.sinh(2*x), np.tanh(2*x)**2
def chamber(rng):
    X = np.sort(np.abs(rng.normal(size=4))*rng.choice([.05, .2, .5, 1.]))[::-1]; X[3] *= rng.choice([-1, 1, 0]); m = rng.integers(0, 4)
    if m == 1: X[2] = X[3] = 0
    if m == 2: X[1] = X[2] = abs(X[3])
    X[0] = max(X[0], X[1] + X[2] + X[3], X[1]) + rng.choice([0, 0, .05, .5]); return X
def main():
    mode = sys.argv[1]; np.set_printoptions(precision=4, suppress=True, linewidth=200); t0 = time.time()
    if mode == 'control':
        ok = True
        # so(3,3) has a de Sitter vacuum at x = 0.  Y = diag(1,1,1,-1,-1,-1) solves the Y-equations for all x = (x1,0,0,0): V = 18 - 6 cosh 2x1, so D(Y,Y) = -6 z1 cosh 2x1 < 0 < lam = V/6.
        # Every certificate for q = 3 therefore has a value <= -6 c1/(3 - c1) < 0 there.  (At x = 0 itself D = 0 and there is no certificate of this kind for any q.)
        for x1 in (.05, .1, .3, .5):
            c1 = np.cosh(2*x1); bound = -6*c1/(3 - c1)
            for q in (1, 2, 3):
                st, v, _ = solve(*cs((x1, 0, 0, 0)), q); good = (v is not None and v > .5) if q < 3 else (v is None or v == -np.inf or v <= bound + 1e-3*abs(bound)); ok &= good
                print('x = (%s,0,0,0), signature (%d,%d): %s, largest value %s, %s' % (x1, 6 - q, q, st, v, 'must be positive' if q < 3 else 'must be <= %.4f' % bound), 'ok' if good else 'FAILED', flush=True)
        # Hull's SO(5,1) theory, scalar manifold E6(6)/USp(4,4): the scalar matrix on (6,2) is diag(1,1,1,1,1,-1) x diag(1,-1), Y = diag(1,1,1,1,1,-1)
        J = np.diag([1., 1, 1, 1, 1, -1]); V = lambda A, B, Y: 2*np.trace(A@Y@B@Y) - np.trace(A@Y)*np.trace(B@Y)
        print('potential at x = 0, scalar matrix diag(A,B): so(6) %.0f, so(3,3) %.0f, so(5,1) in E6/USp(8) %.0f, Hull so(5,1) in E6/USp(4,4) %.0f (positive: de Sitter; A, B are not positive there, so P, N and every inequality above are not available)' % (V(np.eye(6), np.eye(6), np.eye(6)), V(np.eye(6), np.eye(6), np.diag([1., 1, 1, -1, -1, -1])), V(np.eye(6), np.eye(6), J), V(J, -J, J)))
        print('RESULT ' + ('CONTROLS PASSED' if ok else 'FAILED')); return
    if mode == 'box':
        rng = np.random.default_rng(int(sys.argv[2])); lim = float(sys.argv[3]); xm = float(sys.argv[4]); res = {1: [], 2: []}; n = 0
        while time.time() - t0 < lim:
            x = np.sort(rng.random(4)*xm)[::-1]; x[3] *= rng.choice([-1, 1]); n += 1
            if x[0] < x[1:].sum() or x[1] < .02: continue
            fc, fs, fz = cs(x)
            for q in (1, 2):
                w = 0.; st, v, sol = solve(fc, fs, fz, q)
                if v is not None and v > 1e-7:
                    for fr in (.2, .5):
                        _, t, s2 = solve(fc, fs, fz, q, 'interior', frac=fr*v)
                        for k in range(3, 22):
                            if s2 is not None and 2.**-k > w and box_check(x, 2.**-k, q, s2, float(np.prod(fc))): w = 2.**-k; break
                res[q].append((w, tuple(np.round(x, 3).tolist())))
        for q in (1, 2):
            w = np.array([r[0] for r in res[q]]); g = w > 0; vol = 2*xm**4/24*len(w)/max(n, 1); print('RESULT box xmax %s seed %s q=%d points %d, certified on a box: %d, half-widths (quantiles 0, .1, .5, .9, 1) %s, estimated number of boxes for this region %.2e, points without box %s' % (sys.argv[4], sys.argv[2], q, len(w), g.sum(), np.quantile(w[g], [0, .1, .5, .9, 1]) if g.any() else None, vol*np.mean(1/(2*w[g])**4) if g.any() else np.nan, [r[1] for r in res[q] if r[0] == 0][:12]))
        return
    rng = np.random.default_rng(int(sys.argv[2])); lim = float(sys.argv[3]); n = 0; cnt = {1: [0, 0], 2: [0, 0]}; low = {1: (9, None), 2: (9, None)}
    while time.time() - t0 < lim:
        x = chamber(rng); n += 1
        if mode == 'exact':
            r = [F(max(-9990, min(9990, round(float(np.tanh(v))*10000))), 10000) for v in x]; c = [(1 + v*v)/(1 - v*v) for v in r]; s = [2*v/(1 - v*v) for v in r]; z = [(u/w)**2 for u, w in zip(s, c)]; fc, fs, fz = (np.array([float(v) for v in w]) for w in (c, s, z))
        else: fc, fs, fz = cs(x)
        if fz.max() < 1e-4: continue
        for q in (1, 2):
            st, v, sol = solve(fc, fs, fz, q); cnt[q][1] += 1; good = v is not None and v > 1e-7
            if mode == 'exact' and good:
                st2, t, sol2 = solve(fc, fs, fz, q, 'interior', frac=.3*v); good = sol2 is not None and exact_check(c, s, z, q, sol2); st = st2 + ' slack %.1e' % (t if t is not None else np.nan)
            cnt[q][0] += bool(good); rel = v if v is not None else np.nan; low[q] = min(low[q], (rel if rel == rel else 9, tuple(np.round(x, 4).tolist())))
            if not good or n <= 12 or mode == 'exact' and n % 20 == 0: print('OK  ' if good else 'NONE', 'q', q, 'x', [str(v) for v in r] if mode == 'exact' else np.round(x, 4), st, 'value (6-q)a+qb %.4f' % rel, '' if sol is None else 'mu %s a %.4f b %.4f' % (sol['mu'], sol['a'], sol['b']), flush=True)
    print('RESULT %s seed %s points %d, certificates found q=1: %d of %d, q=2: %d of %d, lowest value (6-q)a+qb, x: %s %s' % (mode, sys.argv[2], n, *cnt[1], *cnt[2], low[1], low[2]))
if __name__ == '__main__': main()
