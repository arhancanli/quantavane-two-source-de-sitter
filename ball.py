# Scalar modes of the six vacua (a)-(f) of arXiv:2011.06600, Table I: A L^2 + 9/4 > 0 at every Kaluza-Klein level.
# All real numbers are balls (python-flint, 200 bits); every positivity test is an identity between integer matrices, checked exactly.
# No floating point number enters a bound: floating point is used only to guess the triangular factor L, which is then checked in integers.
# usage: ball.py KEY [KEY ...]      KEY in a b c d e f G2 so7 (so7 is the control and must be refused)
import sys, json, time, itertools, os
from math import comb
import numpy as np
from flint import arb, arb_mat, fmpz_mat, ctx
T0 = time.time()
def say(*a): print('[%4.0f]' % (time.time()-T0), *a, flush=True)
ctx.prec = 200
Z0 = arb(0); SC = 2**40                      # integer matrices are 2^40 times the real ones
PR = list(itertools.combinations(range(8), 2)); IX = {p: k for k, p in enumerate(PR)}
ROT = [k for k, p in enumerate(PR) if p[1] < 7]; RP = [PR[k] for k in ROT]
def sg(p):
    p = list(p); return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p))) % 2 else 1
# ---------- integer data: the 56, the embedding tensor (9), 70 symmetric generators, seven commuting nilpotent generators
def lam(L):
    d = np.eye(8, dtype=int); M = np.array([[L[i, k]*d[j, l]-L[i, l]*d[j, k]+d[i, k]*L[j, l]-d[i, l]*L[j, k] for (k, l) in PR] for (i, j) in PR])
    O = np.zeros((28, 28), int); return np.block([[M, O], [O, -M.T]])
def half(q):
    A = np.zeros((28, 28), int)
    for a in itertools.combinations(range(4), 2):
        b = tuple(k for k in range(4) if k not in a); u = (q[a[0]], q[a[1]]); v = (q[b[0]], q[b[1]])
        A[IX[tuple(sorted(u))], IX[tuple(sorted(v))]] += sg(a+b)*sg(u)*sg(v)
    return A
def four(q):
    r = tuple(k for k in range(8) if k not in q); O = np.zeros((28, 28), int); return np.block([[O, half(q)], [sg(tuple(q)+r)*half(r), O]])
def E8(i, j): M = np.zeros((8, 8), int); M[i, j] = 1; return M
X = np.zeros((56, 56, 56), int)
for m, (a, b) in enumerate(PR):
    X[m] = lam(E8(a, b)-E8(b, a)) if b < 7 else lam(E8(a, 7))
    if b == 7: X[28+m] = -X[m]
SIG = np.array([[1, 1, 1, -1, -1, -1, -1, 1], [1, -1, -1, 1, 1, -1, -1, 1], [1, -1, 1, -1, 1, -1, 1, -1]])   # three sign changes in SL(8), determinant 1, that leave X invariant
bits = lambda v: int(sum((x < 0) << k for k, x in enumerate(v)))
P56 = np.array([bits(SIG[:, i]*SIG[:, j]) for i, j in PR]*2); PROT = P56[ROT]
ZS = [lam(E8(i, j)+E8(j, i)) for i, j in PR]+[lam(np.diag([1]*k+[-k]+[0]*(7-k))) for k in range(1, 8)]
for t in itertools.combinations(range(7), 3):
    q = t+(7,); r = tuple(k for k in range(8) if k not in q); ZS.append(four(q)+sg(q+r)*four(r))
ZS = np.array(ZS); NZ = (ZS*ZS).sum((1, 2)); NN = [(1/arb(int(n))).sqrt() for n in NZ]                       # P_I = ZS_I/sqrt(NZ_I), Tr P_I P_J = delta_IJ
assert len(ZS) == 70 and (ZS == ZS.transpose(0, 2, 1)).all() and (np.einsum('iab,jab->ij', ZS, ZS) == np.diag(NZ)).all()
PI = []
for M in ZS:
    c = {int(P56[a] ^ P56[b]) for a, b in zip(*np.nonzero(M))}; assert len(c) == 1; PI.append(c.pop())
PI = np.array(PI); NZE = [[(int(a), int(b), int(M[a, b])) for a, b in zip(*np.nonzero(M))] for M in ZS]
RT = np.array([(E8(a, b)-E8(b, a))[:7, :7] for a, b in RP]); C3 = np.einsum('iab,jbc->ijac', RT, RT); C3 = C3-C3.transpose(1, 0, 2, 3)
CS = -np.einsum('ijac,kca->ijk', C3, RT)//2                                                                   # [T_i,T_j] = c_ij^k T_k
F4 = []
for q in itertools.combinations(range(7), 4):
    a, b, c, d = q; F4.append([(RP.index(u), RP.index(v), s) for u, v, s in (((a, b), (c, d), 1), ((a, c), (b, d), -1), ((a, d), (b, c), 1))])
def integer_checks():
    Om = np.block([[np.zeros((28, 28), int), np.eye(28, dtype=int)], [-np.eye(28, dtype=int), np.zeros((28, 28), int)]]); L = X@Om; XF = X.astype(float)      # small integers, exact in double precision
    assert not sum(L.transpose(p) for p in itertools.permutations(range(3))).any()                          # linear constraint
    for m in range(56):
        if X[m].any(): assert not (XF[m]@XF-XF@XF[m]+np.tensordot(XF[m], XF, (1, 0))).any()                          # quadratic constraint
    assert (C3 == np.einsum('ijk,kac->ijac', CS, RT)).all() and (np.einsum('ijk,ijl->kl', CS, CS) == 10*np.eye(21, dtype=int)).all()
    assert (X[np.ix_(ROT, ROT, ROT)] == -CS).all()                                                             # [T_A,T_B] = -X_AB^C T_C with T_ab = y_a d_b - y_b d_a
    assert (FL[X != 0] == 0).all()                                                                              # X is invariant under the sign changes
    say('integer identities: linear and quadratic constraint, structure constants, sign of T, sign changes: OK')
# superpotential (13); the labels 5 and 7 of (22), (23) and Table I are exchanged so that W has the form (13)
QS = [(1, 2, 3, 8), (1, 4, 5, 8), (1, 6, 7, 8), (2, 5, 7, 8), (8, 2, 4, 6), (6, 3, 5, 8), (4, 7, 3, 8)]
CI = [(-1, -1, -1, 1, 1, 1, 1, -1), (-1, 1, 1, -1, -1, 1, 1, -1), (-1, 1, 1, 1, 1, -1, -1, -1), (1, -1, 1, 1, -1, 1, -1, -1), (1, -1, 1, -1, 1, -1, 1, -1), (1, 1, -1, 1, -1, -1, 1, -1), (1, 1, -1, -1, 1, 1, -1, -1)]
def cm(u, v): return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])
def ca(*u): return (sum((x[0] for x in u), Z0), sum((x[1] for x in u), Z0))
def Wz(z):
    a, b, c, d, e, f, g = z; return ca(cm(cm(a, b), c), cm(cm(a, f), g), cm(cm(b, e), g), cm(cm(c, e), f), cm(ca(cm(a, e), cm(b, f), cm(c, g)), d), (arb(1), Z0))
def Vz(r):      # e^K (sum |(z-zbar) D_i W|^2 - 3 |W|^2) with (z-zbar) D_i W = -W(z_i -> conjugate)
    z = [(r[i], r[7+i]) for i in range(7)]; ab = lambda w: w[0]*w[0]+w[1]*w[1]; s = -3*ab(Wz(z)); p = arb(1)
    for i in range(7): s += ab(Wz(z[:i]+[(z[i][0], -z[i][1])]+z[i+1:])); p *= z[i][1]
    return 4*s/(p*128)
def refine(r):  # Newton with central differences in 900 bits; only a guess, nothing below depends on its quality
    ctx.prec = 900; r = [arb(x) for x in r]; h = arb(2)**-150; n = 14
    def at(*s):
        q = list(r)
        for i, e in s: q[i] = q[i]+e*h
        return Vz(q)
    for it in range(7):
        f0 = Vz(r); fp = [at((i, 1)) for i in range(n)]; fm = [at((i, -1)) for i in range(n)]; g = [(fp[i]-fm[i])/(2*h) for i in range(n)]
        H = [[None]*n for _ in range(n)]
        for i in range(n):
            H[i][i] = (fp[i]+fm[i]-2*f0)/(h*h)
            for j in range(i): H[i][j] = H[j][i] = (at((i, 1), (j, 1))+f0-fp[i]-fp[j])/(h*h)
        st = arb_mat(H).solve(arb_mat([[x] for x in g])).entries(); r = [(r[i]-st[i]).mid() for i in range(n)]
        if max(abs(float(s)) for s in st) < 1e-35: break
    ctx.prec = 200; return [(x+0).mid() for x in r]
def rnd(b):     # integer n with |n - 2^40 b| < 2, checked
    c = b*SC; n = c.mid().floor().unique_fmpz(); assert n is not None and bool(abs(c-n) < 2); return int(n)
def positive(A, n_units, pert, c=2**30):
    """A = integer symmetric matrix, true matrix = A/2^40 + error, |entry of error| < n_units/2^40, further error of norm <= pert.  Shift c/2^40 = 2^-10.
    A - c = L L^T/2^40 + R/2^40 with L, R exact; returns a rigorous lower bound for the smallest eigenvalue, or None."""
    n = len(A); assert (A == A.T).all()
    try: L = np.linalg.cholesky(A/float(SC)-(c/SC)*np.eye(n))
    except np.linalg.LinAlgError: return None
    Lz = np.rint(L*float(SC)).astype(np.int64); M = fmpz_mat(n, n, Lz.ravel().tolist()); D = A-c*np.eye(n, dtype=np.int64)
    R = fmpz_mat(n, n, D.ravel().tolist())*SC-M*M.transpose(); e = R.entries(); worst = max(sum(map(abs, e[i*n:(i+1)*n])) for i in range(n))   # exact integers, scale 2^80
    low = arb(c)/SC-arb(worst)/(arb(SC)**2)-arb(n*n_units)/SC-pert; return low if bool(low > 0) else None
dot = lambda a, b: sum((p*q for p, q in zip(a, b)), Z0)
FL = P56[:, None, None] ^ P56[None, :, None] ^ P56[None, None, :]; W = [np.nonzero(FL == c) for c in range(8)]   # entries of a three-index tensor by sign class
def dress(x):   # coset representative S = exp(sum x_i E_i) diag(prod y_i^(c_i/4)); the E_i commute and (sum x_i E_i)^4 = 0.  Returns S^-1, dressed X, its partner Q, V, |Y|^2
    E = np.zeros((56, 56), object)+Z0
    for i in range(7):
        q = tuple(k-1 for k in QS[i]); r = tuple(k for k in range(8) if k not in q); g = sg(q+r)*four(r)
        for a, b in zip(*np.nonzero(g)): E[a, b] = E[a, b]+int(g[a, b])*x[i]
    E = arb_mat(E.tolist()); E2 = E*E; E3 = E2*E; assert all(t.is_zero() for t in (E3*E).entries()); one = arb_mat(np.eye(56, dtype=int).tolist()); D = []
    for a, b in PR:
        t = arb(1)
        for i in range(7):
            k = CI[i][a]+CI[i][b]; assert k in (-2, 0, 2); t = t*(x[7+i].sqrt() if k == 2 else 1/x[7+i].sqrt() if k == -2 else 1)
        D.append(t)
    D = D+[1/t for t in D]; U = (one+E+E2/2+E3/6).tolist(); V_ = (one-E+E2/2-E3/6).tolist()
    S = [[U[a][b]*D[b] for b in range(56)] for a in range(56)]; Si = [[V_[a][b]/D[a] for b in range(56)] for a in range(56)]
    nz = lambda M: [[(b, M[a][b]) for b in range(56) if not M[a][b].is_zero()] for a in range(56)]
    Sr, Sc = nz(S), nz([list(c) for c in zip(*Si)]); d1 = {}; d2 = {}; Y = np.zeros((56,)*3, object)+Z0
    for m, n, p in zip(*np.nonzero(X)):
        for a, u in Sc[m]: k = (a, int(n), int(p)); d1[k] = d1.get(k, Z0)+u*int(X[m, n, p])
    for (a, n, p), v in d1.items():
        for b, u in Sc[n]: k = (a, b, p); d2[k] = d2.get(k, Z0)+u*v
    for (a, b, p), v in d2.items():
        for c, u in Sr[p]: Y[a, b, c] = Y[a, b, c]+u*v
    assert all(t.is_zero() for t in Y[FL != 0])
    Q = (Y+7*Y.transpose(0, 2, 1))/arb(672); return Si, Y, Q, dot(Y[W[0]], Q[W[0]]), dot(Y[W[0]], Y[W[0]])
def delta(T, I):  # variation of a tensor T_ab^c under S -> S exp(eps Z_I), Z_I symmetric
    O = np.zeros((56,)*3, object)+Z0
    for r, c, v in NZE[I]: O[r] -= v*T[c]; O[:, r] -= v*T[:, c]; O[:, :, c] += v*T[:, :, r]
    return O
def second_order(Y, Q, gens=range(70)):   # gradient in the 14 invariant directions, their Hessian, full Hessian, Pi0^T Pi0
    H = np.zeros((70, 70), object)+Z0; PP = H.copy(); P0 = np.zeros((56, 70), object)+Z0; grad = H0 = None
    for J in gens:
        for c, e, v in NZE[J]: P0[:, J] += v*Y[:, c, e]
        P0[:, J] *= NN[J]
    for c in range(8):
        idx = [J for J in gens if PI[J] == c]; k = len(idx); a1, a2, a3 = [], [], []
        if not k: continue
        for J in idx:
            t = delta(Y, J); a1 += [u*NN[J] for u in t[W[c]]]; a2 += [u*NN[J]/672 for u in (t+7*t.transpose(0, 2, 1))[W[c]]]; a3 += [u*NN[J] for u in delta(Q, J)[W[c]]]
        w = len(W[c][0]); a1, a2, a3 = arb_mat(k, w, a1), arb_mat(k, w, a2), arb_mat(k, w, a3); t1 = a1.transpose(); s = a3*t1; h = 2*(a2*t1)+s+s.transpose()
        if c == 0: grad = 2*(a1*arb_mat(w, 1, list(Q[W[0]]))); H0 = h
        for i in range(k):
            for j in range(k): H[idx[i], idx[j]] = h[i, j]; PP[idx[i], idx[j]] = dot(P0[:, idx[i]], P0[:, idx[j]])
    return grad, H0, H, PP
def first_order(Si, Y, L2):   # G = L^2 Si^T Si and N_m = L^2 Si_cm (-4 X_ca^b + 24 X_ab^c) [P_I,P_J]_ab / 2 for the 21 rotations m
    G = np.zeros((21, 21), object)+Z0; SR = [[(k, Si[a][m]) for k, m in enumerate(ROT) if not Si[a][m].is_zero()] for a in range(56)]; B = 24*Y.transpose(2, 0, 1)-4*Y; Wm = np.zeros((21, 56, 56), object)+Z0
    for a in range(56):
        for m, u in SR[a]:
            Wm[m] += u*B[a]
            for n, v in SR[a]: G[m, n] = G[m, n]+u*v*L2
    N = np.zeros((21, 70, 70), object)+Z0
    for I in range(70):
        for J in range(I):
            ms = np.nonzero(PROT == (PI[I] ^ PI[J]))[0]
            if len(ms) == 0: continue
            C = ZS[I]@ZS[J]; C = C-C.T; ab = [(int(a), int(b), int(C[a, b])) for a, b in zip(*np.nonzero(C))]; f = NN[I]*NN[J]*L2/2
            for m in ms: t = f*sum((v*Wm[m, a, b] for a, b, v in ab), Z0); N[m, I, J] = t; N[m, J, I] = -t
    return G, N
def fro(es): return dot([t.abs_upper() for t in es], [t.abs_upper() for t in es]).sqrt()   # upper bound of the Euclidean norm; the squares of upper bounds, because the square root of a ball that contains 0 is not a number
def show(key, what, A, low, shift):   # the eigenvalue printed at the end is floating point, for comparison with other programs only
    say(key, what, 'dimension %d:' % len(A), 'positive, smallest eigenvalue > %.3e' % float(low.lower()) if low is not None else 'NOT CERTIFIED', '(numerically %.5f)' % (np.linalg.eigvalsh(A/float(SC))[0]-shift))
def high_levels(key, M0, G, Nn, tps, l0, err0, blocks=range(8)):   # all levels >= l0: the matrix Q(t, phi, s, l0), split into 8 blocks by the sign changes
    t, ph, s = [round(v*2**20) for v in tps]; assert s >= 0; phi, sb = arb(ph)/2**20, arb(s)/2**20; w4 = np.zeros((21, 21), object); out = []     # phi, s and the 4-form are exact numbers k/2^20
    for q in F4:
        k = round(-t*sum(z*float(G[u, v].mid()) for u, v, z in q)/3) if all(PROT[u] == PROT[v] for u, v, z in q) else 0
        for u, v, z in q: w4[u, v] = w4[v, u] = z*k
    err = err0(abs(1+5*phi)+abs(phi))
    for b in blocks:
        r1 = [i for i in range(70) if PI[i] == b]; r2 = [(i, J) for i in range(21) for J in range(70) if PROT[i] ^ PI[J] == b]; k = len(r1); n = k+len(r2); A = np.zeros((n, n), np.int64)
        for i, I in enumerate(r1):
            for j, J in enumerate(r1[:i+1]): A[i, j] = A[j, i] = rnd(M0[I, J]+(arb(9)/4+sb*l0*(l0+5) if i == j else 0))
            for j, (m, J) in enumerate(r2):
                if not Nn[m, I, J].is_zero(): A[i, k+j] = A[k+j, i] = rnd((1+5*phi)*Nn[m, I, J]/2)
        for i, (m, I) in enumerate(r2):
            for j, (o, J) in enumerate(r2[:i+1]):
                v = Z0
                if I == J: v = G[m, o]+arb(int(w4[m, o]))/2**20-(sb if m == o else 0)
                for c in np.nonzero(CS[m, o])[0]: v = v+phi*int(CS[m, o, c])*Nn[c, I, J]
                if not v.is_zero(): A[k+i, k+j] = A[k+j, k+i] = rnd(v)
        out.append(positive(A, 2, err)); show(key, 'levels >= %d, block %d,' % (l0, b), A, out[-1], 0)
    return out
def act(i, s):   # rotation T_ab = a+_a a_b - a+_b a_a on a monomial: list of (monomial, sign, f), coefficient sign*sqrt(f)
    a, b = RP[i]; o = []
    for p, q, e in ((a, b, 1), (b, a, -1)):
        if s[q]: u = list(s); f = s[q]*(s[p]+1); u[q] -= 1; u[p] += 1; o.append((tuple(u), e, f))
    return o
def low_levels(key, M0, G, Nn, n, err):   # polynomials of degree n in seven variables, normalised monomials: contains the levels n, n-2, ...
    st = [tuple(c.count(i) for i in range(7)) for c in itertools.combinations_with_replacement(range(7), n)]; pos = {s: k for k, s in enumerate(st)}; ns = len(st); assert ns == comb(n+6, 6); out = []
    ps = np.array([bits([np.prod([SIG[k, i]**s[i] for i in range(7)]) for k in range(3)]) for s in st]); sq = {}; M2 = {}; NR = {}
    def root(k):
        if k not in sq: sq[k] = arb(k).sqrt()
        return sq[k]
    T = [np.array([(pos[u], k, e, f) for k, s in enumerate(st) for u, e, f in act(i, s)], dtype=np.int64).reshape(-1, 4) for i in range(21)]
    for k, s in enumerate(st):                       # -G^ij T_i T_j
        for j in range(21):
            for u, e, f in act(j, s):
                for i in range(21):
                    if G[i, j].is_zero(): continue
                    for w, e2, f2 in act(i, u):
                        if pos[w] <= k: M2[pos[w], k] = M2.get((pos[w], k), Z0)-e*e2*root(f*f2)*G[i, j]
    Mi = np.zeros((ns, ns), np.int64)
    for (a, b), v in M2.items(): Mi[a, b] = Mi[b, a] = rnd(v)
    ks = sorted({int(f) for t in T for f in t[:, 3]}); kp = {f: i for i, f in enumerate(ks)}; TB = [[None]*8 for _ in range(21)]; cls = [np.nonzero(ps == c)[0] for c in range(8)]; loc = np.zeros(ns, int)
    for c in range(8): loc[cls[c]] = np.arange(len(cls[c]))
    for i in range(21):
        for c in range(8): z = T[i][ps[T[i][:, 1]] == c]; TB[i][c] = (loc[z[:, 0]], loc[z[:, 1]], z[:, 2], np.array([kp[int(f)] for f in z[:, 3]], dtype=int))
    for m, I, J in zip(*np.nonzero(PROT[:, None, None] == (PI[None, :, None] ^ PI[None, None, :]))):
        if J < I and ks: NR[m, I, J] = np.array([rnd(Nn[m, I, J]*root(f)) for f in ks], dtype=np.int64)
    for b in range(8):
        off = np.cumsum([0]+[len(cls[b ^ PI[I]]) for I in range(70)]); dim = int(off[-1]); A = np.zeros((dim, dim), np.int64)
        for I in range(70):
            c = b ^ PI[I]; ii = off[I]+np.arange(len(cls[c])); A[off[I]:off[I+1], off[I]:off[I+1]] += Mi[np.ix_(cls[c], cls[c])]; A[ii, ii] += rnd(M0[I, I])+9*SC//4
            for J in range(I):
                if PI[J] == PI[I]: v = rnd(M0[I, J]); jj = off[J]+np.arange(len(cls[c])); A[ii, jj] += v; A[jj, ii] += v
                elif ks:
                    for m in np.nonzero(PROT == (PI[I] ^ PI[J]))[0]: r, q, e, k = TB[m][b ^ PI[J]]; v = e*NR[m, I, J][k]; A[off[I]+r, off[J]+q] += v; A[off[J]+q, off[I]+r] += v
        out.append(positive(A, 4, err)); show(key, 'lowest A L^2, polynomials of degree %d, block %d,' % (n, b), A, out[-1], 2.25)
    return out
def run(key, start, tps, N, printed):
    x = refine(start); d = max(abs(float(x[i])-start[i]) for i in range(14)); assert d < 6e-5; say(key, 'refined point agrees with Table I, largest difference %.1e' % d)
    Si, Y, Q, V, Y2 = dress(x); assert bool(V < 0) and bool(abs(V-Vz(x)) < arb(10)**-40); L2 = -3/(2*V)
    say(key, 'V (units of 2011.08542)', (4*V).str(12), ' -3/V', (-3/V).str(10), ' equal to the superpotential formula')
    # exact critical point: Newton-Kantorovich in the 14 invariant directions; third derivative of V bounded by 8/672 * 216 |Y|^2 e^(6|phi|)
    grad, H0, H, PP = second_order(Y, Q); Hi = H0.inv(); beta = fro(Hi.entries()); eta = fro((Hi*grad).entries()); rho = 2*eta; K3 = arb(8*216)/672*Y2*(6*rho).exp()
    f = lambda t: '%.3e' % float(t.upper()); say(key, 'dimension of the invariant sector', H0.nrows(), ' |gradient| <=', f(fro(grad.entries())), ' beta <=', f(beta), ' K3 <=', f(K3), ' eta <=', f(eta), ' beta K3 eta <=', f(beta*K3*eta))
    assert H0.nrows() == 14, 'wrong sector'
    assert bool(beta*K3*eta < arb(1)/2), 'Newton-Kantorovich condition not reached'; say(key, 'exact critical point within', f(rho), 'of the point used')
    M0 = (24*H+PP/arb(6))*L2; G, Nn = first_order(Si, Y, L2)
    # from the point used to the exact critical point, operator norms: |form of M0| <= (24*36*8/672 + 1/6)|Y|^2, |N_m| <= 28 |Si||Y|, |G| <= |Si|^2
    si2 = dot([t for r in Si for t in r], [t for r in Si for t in r]); ex = lambda k: (k*rho).exp()-1; dV = arb(8)/672*Y2*ex(6); aL = abs(L2); dL = aL*dV/(abs(V)-dV); pr = lambda k: ex(k)*(aL+dL)+dL
    eM = (arb(24*36*8)/672+arb(1)/6)*Y2*pr(6); eG = si2*pr(2); eN = 28*(si2*Y2).sqrt()*pr(4); mid = np.array([[float(M0[i, j].mid()) for j in range(70)] for i in range(70)])
    say(key, 'mass^2 L^2 at level 0, two lowest and two highest:', np.round(np.linalg.eigvalsh(mid)[[0, 1, -2, -1]], 6))
    if printed: compare(key, np.linalg.eigvalsh(mid), 4*V, printed)
    if key == 'G2': level1(M0, G, Nn)
    lows = high_levels(key, M0, G, Nn, tps, N+1, lambda k: eM+eG+21*eN*k)
    for n in ([N, N-1] if N else [0]): lows += low_levels(key, M0, G, Nn, n, eM+21*n*n*eG+21*n*eN)
    good = all(t is not None for t in lows); assert len(lows) == 8*(3 if N else 2)
    say(key, 'A L^2 + 9/4 > %.3e at every level (0..%d directly, >= %d by the lemma)' % (min(float(t.lower()) for t in lows), N, N+1) if good else 'refused'); return good
def compare(key, ev, V4, pr):     # printed level 0 values: scalars, and vector masses which appear in the first term on the Goldstone directions
    left = list(ev); w = 0; cnt = 0
    for s, m in sorted(pr['scalars']+pr['vectors'], key=lambda q: float(q[0])):
        if float(s) == 0: continue
        u = 10.0**-len(s.split('.')[1])
        for _ in range(m): y = min(left, key=lambda z: abs(z-float(s))); left.remove(y); w = max(w, abs(y-float(s))/u); cnt += 1
    ok = w < .6 and not left and sum(m for _, m in pr['scalars']) == 70 and abs(float(V4)-float(pr['V'])) < .51e-6
    say(key, 'printed level 0 values of 2011.08542, Appendix C: %d values, largest deviation %.4f units of the last printed digit, V' % (cnt, w), pr['V'], 'OK' if ok else 'DIFFERENT'); assert ok
def level1(M0, G, Nn):            # closed formula (18) of 2011.06600 at the G2 point, level 1 (floating point test of the formula, not a bound)
    f = np.vectorize(lambda t: float(t.mid())); T1 = RT.astype(float); A = np.kron(f(M0), np.eye(7))-np.kron(np.eye(70), np.einsum('ij,iab,jbc->ac', f(G), T1, T1))+np.einsum('mij,mab->iajb', f(Nn), T1).reshape(490, 490)
    e = np.linalg.eigvalsh(A); want = np.repeat([0, 1.5, 5, 6, 9, 12], [154, 128, 108, 56, 42, 2]); say('G2 level 1 against the closed formula, all 490 eigenvalues: largest difference %.1e' % abs(e-want).max()); assert abs(e-want).max() < 1e-9
if __name__ == '__main__':
    J = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'input.json'))); keys = sys.argv[1:]; integer_checks(); res = {}
    for k in keys: v = J['points'][k]; res[k] = run(k, v['re']+v['im'], v['t_phi_s'], v['N'], J['printed'].get(k))
    ok = all(res[k] == (k != 'so7') for k in keys)
    print('RESULT', 'OK' if ok else 'FAILED', '; '.join('%s: %s' % (k, 'A L^2 > -9/4 at every level' if res[k] else 'refused') for k in keys), '(ball arithmetic, exact integer factorisations, %.0f s)' % (time.time()-T0), flush=True); sys.exit(0 if ok else 1)
