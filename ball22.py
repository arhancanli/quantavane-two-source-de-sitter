# Scalar modes of the vacuum P23715872 of arXiv:2011.08542 (key g): A L^2 + 9/4 > 0 at every Kaluza-Klein level.
# Same method as for the six vacua of arXiv:2011.06600, now in the 22 scalars invariant under two sign changes, with gauge directions inside the sector.
# All real numbers are balls (python-flint, 200 bits); every positivity test is an identity between integer matrices, checked exactly.
# No floating point number enters a bound, with one exception that is exact: products of integer matrices are computed in double precision
# after splitting, with all partial sums below 2^53 (asserted), so they are the exact integers.
# usage: ball22.py KEY      KEY in g, G2, so7 (so7 is the control and must be refused)
import sys, json, time, itertools, os
from math import comb
import numpy as np
from flint import arb, arb_mat, fmpz_mat, ctx
from scipy.linalg.lapack import dpotrf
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
NC = 4
SIG = np.array([[1, 1, 1, -1, -1, -1, -1, 1], [1, -1, -1, 1, 1, -1, -1, 1]])   # two sign changes in SL(8), determinant 1, that leave X invariant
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
def positive_big(A, n_units, pert, c=2**35, kL=26, kH=13, step=1024):
    """Same statement as positive(), for dimensions up to about 20000; shift c/2^40 = 2^-5.  L = (2^kH H + K)/2^kL with integer H, K; the four products
    H H^T, H K^T, K H^T, K K^T are computed in double precision with |partial sums| < 2^53 (asserted), hence exactly; then R = 2^12 (A - c) - L L^T, scale 2^52, in 64-bit integers."""
    n = len(A); assert A.dtype == np.int64 and int(abs(A).max()) < 2**49 and 2*kL == 52
    F = np.array(A, dtype=np.float64, order='F'); F /= float(SC); F[np.diag_indices(n)] -= c/SC
    F, info = dpotrf(F, lower=1, overwrite_a=1, clean=1)
    if info != 0: return None
    H = np.empty((n, n), np.float32); K = np.empty((n, n), np.float32); F = F.T      # F.T is C ordered: row j of F.T = column j of L; H, K hold L^T
    for i in range(0, n, step):
        z = np.rint(F[i:i+step]*2.0**kL); h = np.rint(z/2.0**kH); k = z-h*2.0**kH; H[i:i+step] = h; K[i:i+step] = k; assert (H[i:i+step] == h).all() and (K[i:i+step] == k).all()
    del F; mh = max(float(abs(H[i:i+step]).max()) for i in range(0, n, step)); mk = max(float(abs(K[i:i+step]).max()) for i in range(0, n, step)); assert n*max(mh, mk)**2 < 2.0**52
    row = np.zeros(n, object)+0; I64 = np.int64
    for j0 in range(0, n, step):          # rows j0..j1 of L against rows 0..j1, only the first j1 columns of L are not zero there
        j1 = min(n, j0+step); a = H[:j1, j0:j1].T.astype(np.float64); b = K[:j1, j0:j1].T.astype(np.float64); acc = np.zeros((j1-j0, j1), I64)
        for q0 in range(0, j1, 4096):
            q1 = min(j1, q0+4096); u = H[:j1, q0:q1].astype(np.float64); v = K[:j1, q0:q1].astype(np.float64)
            hh = a@u; hk = a@v+b@u; kk = b@v; assert abs(hh).max() < 2.0**(61-2*kH) and abs(hk).max() < 2.0**(60-kH)
            acc[:, q0:q1] = (hh.astype(I64) << (2*kH))+(hk.astype(I64) << kH)+kk.astype(I64)
        R = (A[j0:j1, :j1] << 12)-acc; d = np.arange(j1-j0); R[d, j0+d] -= I64(c) << 12; R = abs(R); assert int(R.max()) < 2**48
        s1 = R.sum(1); s2 = R[:, :j0].sum(0); row[j0:j1] += s1.astype(object); row[:j0] += s2.astype(object)
    worst = int(max(row)); low = arb(c)/SC-arb(worst)/2**52-arb(n*n_units)/SC-pert; return low if bool(low > 0) else None
dot = lambda a, b: sum((p*q for p, q in zip(a, b)), Z0)
FL = P56[:, None, None] ^ P56[None, :, None] ^ P56[None, None, :]; W = [np.nonzero(FL == c) for c in range(NC)]   # entries of a three-index tensor by sign class
CL = [[a for a in range(56) if P56[a] == c] for c in range(NC)]
def expo(ph):   # exp(sum ph_I P_I) for the generators I of the sector: a 56 x 56 table of balls, exact zeros between different sign classes
    F = np.zeros((56, 56), object)+Z0; O = F.copy()
    for I, v in ph.items():
        for a, b, z in NZE[I]: F[a, b] = F[a, b]+z*NN[I]*v
    for c in CL:
        M = arb_mat(len(c), len(c), [F[a, b] for a in c for b in c]).exp()
        for i, a in enumerate(c):
            for j, b in enumerate(c): O[a, b] = M[i, j]
    return O
def mul(A, C):  # product of two such tables
    O = np.zeros((56, 56), object)+Z0
    for c in CL:
        n = len(c); M = arb_mat(n, n, [A[a, b] for a in c for b in c])*arb_mat(n, n, [C[a, b] for a in c for b in c])
        for i, a in enumerate(c):
            for j, b in enumerate(c): O[a, b] = M[i, j]
    return O
def dress(S, Si):   # Y_ab^c = Si_a^m Si_b^n X_mn^p S_p^c, its partner Q, V, |Y|^2
    nz = lambda M: [[(b, M[a][b]) for b in range(56) if not M[a][b].is_zero()] for a in range(56)]
    Sr, Sc = nz(S), nz(Si.T); d1 = {}; d2 = {}; Y = np.zeros((56,)*3, object)+Z0
    for m, n, p in zip(*np.nonzero(X)):
        for a, u in Sc[m]: k = (a, int(n), int(p)); d1[k] = d1.get(k, Z0)+u*int(X[m, n, p])
    for (a, n, p), v in d1.items():
        for b, u in Sc[n]: k = (a, b, p); d2[k] = d2.get(k, Z0)+u*v
    for (a, b, p), v in d2.items():
        for c, u in Sr[p]: Y[a, b, c] = Y[a, b, c]+u*v
    assert all(t.is_zero() for t in Y[FL != 0])
    Q = (Y+7*Y.transpose(0, 2, 1))/arb(672); return Y, Q, dot(Y[W[0]], Q[W[0]]), dot(Y[W[0]], Y[W[0]])
def delta(T, I):  # variation of a tensor T_ab^c under S -> S exp(eps Z_I), Z_I symmetric
    O = np.zeros((56,)*3, object)+Z0
    for r, c, v in NZE[I]: O[r] -= v*T[c]; O[:, r] -= v*T[:, c]; O[:, :, c] += v*T[:, :, r]
    return O
def second_order(Y, Q, gens=range(70)):   # gradient in the 22 invariant directions, their Hessian, full Hessian, Pi0^T Pi0
    H = np.zeros((70, 70), object)+Z0; PP = H.copy(); P0 = np.zeros((56, 70), object)+Z0; grad = H0 = None
    for J in gens:
        for c, e, v in NZE[J]: P0[:, J] += v*Y[:, c, e]
        P0[:, J] *= NN[J]
    for c in range(NC):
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
def high_levels(key, M0, G, Nn, tps, l0, err0, blocks=range(NC)):   # all levels >= l0: the matrix Q(t, phi, s, l0), split into 4 blocks by the sign changes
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
    ps = np.array([bits([np.prod([SIG[k, i]**s[i] for i in range(7)]) for k in range(len(SIG))]) for s in st]); sq = {}; M2 = {}; NR = {}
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
    ks = sorted({int(f) for t in T for f in t[:, 3]}); kp = {f: i for i, f in enumerate(ks)}; TB = [[None]*NC for _ in range(21)]; cls = [np.nonzero(ps == c)[0] for c in range(NC)]; loc = np.zeros(ns, int)
    for c in range(NC): loc[cls[c]] = np.arange(len(cls[c]))
    for i in range(21):
        for c in range(NC): z = T[i][ps[T[i][:, 1]] == c]; TB[i][c] = (loc[z[:, 0]], loc[z[:, 1]], z[:, 2], np.array([kp[int(f)] for f in z[:, 3]], dtype=int))
    for m, I, J in zip(*np.nonzero(PROT[:, None, None] == (PI[None, :, None] ^ PI[None, None, :]))):
        if J < I and ks: NR[m, I, J] = np.array([rnd(Nn[m, I, J]*root(f)) for f in ks], dtype=np.int64)
    for b in range(NC):
        off = np.cumsum([0]+[len(cls[b ^ PI[I]]) for I in range(70)]); dim = int(off[-1]); A = np.zeros((dim, dim), np.int64)
        for I in range(70):
            c = b ^ PI[I]; ii = off[I]+np.arange(len(cls[c])); A[off[I]:off[I+1], off[I]:off[I+1]] += Mi[np.ix_(cls[c], cls[c])]; A[ii, ii] += rnd(M0[I, I])+9*SC//4
            for J in range(I):
                if PI[J] == PI[I]: v = rnd(M0[I, J]); jj = off[J]+np.arange(len(cls[c])); A[ii, jj] += v; A[jj, ii] += v
                if ks:          # with two sign changes three rotations keep the class, so this also applies for PI[J] == PI[I]
                    for m in np.nonzero(PROT == (PI[I] ^ PI[J]))[0]: r, q, e, k = TB[m][b ^ PI[J]]; v = e*NR[m, I, J][k]; A[off[I]+r, off[J]+q] += v; A[off[J]+q, off[I]+r] += v
        out.append(positive_big(A, 4, err)); say(key, 'polynomials of degree %d, block %d, dimension %d:' % (n, b, dim), 'A L^2 + 9/4 > %.3e' % float(out[-1].lower()) if out[-1] is not None else 'NOT CERTIFIED'); del A
    return out
def gauge(Si, S):   # noncompact part of the four generators of ISO(7) that commute with the sign changes, dressed: directions along which V is constant
    out = []; sec = [I for I in range(70) if PI[I] == 0]
    for m in range(28):
        if P56[m]: continue
        XS = arb_mat([[Z0+int(v) for v in r] for r in X[m]]); t = (arb_mat(Si.tolist())*XS*arb_mat(S.tolist())).tolist()
        out.append([sum((z*(t[a][b]+t[b][a])/2 for a, b, z in NZE[I]), Z0)*NN[I] for I in sec])
    return out
def run(key, phi, tps, N, printed):
    sec = [I for I in range(70) if PI[I] == 0]; ns = len(sec); assert ns == 22 and all(phi[I] == 0 for I in range(70) if I not in sec)
    ph = {I: arb(phi[I]) for I in sec}; S = expo(ph); Si = expo({I: -v for I, v in ph.items()}); f = lambda t: '%.3e' % float(t.upper())
    for it in range(6):       # Newton: S -> S exp(step), exact elements of the group inside the balls
        Y, Q, V, Y2 = dress(S, Si); grad, H0, _, _ = second_order(Y, Q, sec); hf = np.array([[float(H0[i, j].mid()) for j in range(ns)] for i in range(ns)])
        w, E = np.linalg.eigh(hf); keep = abs(w) > 1e-6*abs(w).max(); k = int(keep.sum()); E1 = [[int(round(v*2**50)) for v in r] for r in E[:, keep]]    # slice: k columns of integers / 2^50
        E1 = arb_mat([[arb(v)/2**50 for v in r] for r in E1]); hs = E1.transpose()*H0*E1; gs = E1.transpose()*grad; Hi = hs.inv(); st = E1*(Hi*gs)
        size = fro([t for t in (Hi*gs).entries()]); say(key, 'iteration', it, 'V (units of 2011.08542)', (4*V).str(14), 'gradient <=', f(fro(grad.entries())), 'step <=', f(size))
        if bool(size < arb(10)**-45): break
        assert it < 5, 'Newton iteration did not converge'
        mv = {I: (-st[i, 0]).mid() for i, I in enumerate(sec)}; S = mul(S, expo(mv)); Si = mul(expo({I: -v for I, v in mv.items()}), Si)
    assert bool(V < 0); L2 = -3/(2*V)
    # Newton-Kantorovich on the slice S exp(E1 w); third derivative of V bounded by 8/672 * 216 |Y|^2 e^(6|phi|)
    n1 = (1+fro((E1.transpose()*E1-arb_mat(np.eye(k, dtype=int).tolist())).entries())).sqrt(); beta = fro(Hi.entries()); eta = size; rho = 2*eta*n1; K3 = arb(8*216)/672*Y2*(6*rho).exp()*n1**3
    say(key, 'dimension of the invariant sector', ns, 'slice', k, ' beta <=', f(beta), ' K3 <=', f(K3), ' eta <=', f(eta), ' beta K3 eta <=', f(beta*K3*eta)); assert bool(beta*K3*eta < arb(1)/2), 'Newton-Kantorovich condition not reached'
    # the slice and the gauge directions span the sector: then the gradient vanishes in all 22 directions
    if k < ns:
        GD = gauge(Si, S); g0 = np.array([[float(v.mid()) for v in r] for r in GD]); pick = []; base = E[:, keep]
        for j in np.argsort(-np.linalg.norm(g0-g0@base@base.T, axis=1)):
            if len(pick) < ns-k and np.linalg.svd(np.c_[base, g0[pick+[j]].T], compute_uv=False)[-1] > 1e-3: pick.append(int(j))
        assert len(pick) == ns-k, 'gauge directions missing'
        MM = arb_mat([[E1[i, j] for j in range(k)]+[GD[p][i] for p in pick] for i in range(ns)]); iv = fro(MM.inv().entries()); si = fro([t for r in Si for t in r])*fro([t for r in S for t in r])
        move = (4*rho).exp()-1; assert bool(iv*move*(100*si+100) < arb(1)/2)      # change of the 22 columns between the point used and the critical point: |X_m| <= 10, |d exp - 1| <= e^(4 rho) - 1
        say(key, 'gauge directions used', len(pick), ' norm of the inverse of (slice, gauge) <=', f(iv))
    say(key, 'exact critical point within', f(rho), 'of the point used')
    _, _, H, PP = second_order(Y, Q); M0 = (24*H+PP/arb(6))*L2; G, Nn = first_order(Si, Y, L2)
    # from the point used to the exact critical point, operator norms: |form of M0| <= (24*36*8/672 + 1/6)|Y|^2, |N_m| <= 28 |Si||Y|, |G| <= |Si|^2
    si2 = dot([t for r in Si for t in r], [t for r in Si for t in r]); ex = lambda k: (k*rho).exp()-1; dV = arb(8)/672*Y2*ex(6); aL = abs(L2); dL = aL*dV/(abs(V)-dV); pr = lambda k: ex(k)*(aL+dL)+dL
    eM = (arb(24*36*8)/672+arb(1)/6)*Y2*pr(6); eG = si2*pr(2); eN = 28*(si2*Y2).sqrt()*pr(4); mid = np.array([[float(M0[i, j].mid()) for j in range(70)] for i in range(70)])
    say(key, 'mass^2 L^2 at level 0, two lowest and two highest:', np.round(np.linalg.eigvalsh(mid)[[0, 1, -2, -1]], 6))
    if printed: compare(key, np.linalg.eigvalsh(mid), 4*V, printed)
    if key == 'G2': level1(M0, G, Nn)
    lows = high_levels(key, M0, G, Nn, tps, N+1, lambda k: eM+eG+21*eN*k)
    if key == 'so7': lows += low_levels(key, M0, G, Nn, 1, eM+21*eG+21*eN)+low_levels(key, M0, G, Nn, 0, eM)
    else:
        for n in ([N, N-1] if N else [0]): lows += low_levels(key, M0, G, Nn, n, eM+21*n*n*eG+21*n*eN)
    good = all(t is not None for t in lows); assert len(lows) == NC*(3 if N else 2)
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
    for k in keys: v = J['points'][k]; res[k] = run(k, v['phi'], v['t_phi_s'], v['N'], J['printed'].get(k))
    ok = all(res[k] == (k != 'so7') for k in keys)
    print('RESULT', 'OK' if ok else 'FAILED', '; '.join('%s: %s' % (k, 'A L^2 > -9/4 at every level' if res[k] else 'refused') for k in keys), '(ball arithmetic, exact integer factorisations, %.0f s)' % (time.time()-T0), flush=True); sys.exit(0 if ok else 1)
