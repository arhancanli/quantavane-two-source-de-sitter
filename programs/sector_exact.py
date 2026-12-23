"""The SU(3,1) theory on the scalars fixed by the group Gamma of order 8 (section "The de Sitter vacuum of the SU(3,1) theory").  Exact: integers, residues
modulo primes with a size bound, and polynomials over the rational numbers.  27 = A_ij (15) + B_ia (12) of SL(6) x SL(2); d = D/sqrt(10) with entries of D in 0, 1, -1.
2 V = |Z|^2 + sum_M tr(D_M Z D_M Z), Z = embedding tensor as an antisymmetric form.  This is the potential of the paper divided by 6 (checked in sector_second.py)."""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np
from flint import fmpz_mat, nmod_mat, fmpq_mpoly_ctx, Ordering
ok = []
def check(text, value): ok.append(bool(value)); print(('ok      ' if value else 'FAILED  ') + text, flush=True)
A = list(itertools.combinations(range(6), 2)); ia = {p: i for i, p in enumerate(A)}; ib = lambda i, a: 15 + 2*i + a; I27 = np.eye(27, dtype=np.int64)
def perm_sign(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))
D = np.zeros((27, 27, 27), np.int64)
def put(i, j, k, v):
    for p in itertools.permutations((i, j, k)): D[p] = v
for a, b, c in itertools.combinations(A, 3):
    if len({*a, *b, *c}) == 6: put(ia[a], ia[b], ia[c], perm_sign(a + b + c))
for i, j in A: put(ia[i, j], ib(i, 0), ib(j, 1), 1); put(ia[i, j], ib(i, 1), ib(j, 0), -1)
check('sum D_MPQ D_NPQ = 10 delta_MN', (np.tensordot(D, D, ([1, 2], [1, 2])) == 10*I27).all())
def in_e6(t): a = np.tensordot(t, D, ([0], [0])); return not (a + a.transpose(1, 0, 2) + a.transpose(1, 2, 0)).any()
# four commuting sl(2)
def triple(T):
    Tc = tuple(i for i in range(6) if i not in T)
    for sg in (1, -1):
        t = np.zeros((27, 27), np.int64); h = np.zeros((27, 27), np.int64)
        for S, al, s0, w in ((T, 0, 1, 1), (Tc, 1, sg, -1)):
            for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
                i, j, s = S[a], S[b], s0
                if i > j: i, j, s = j, i, -s
                m, n = ia[i, j], ib(S[c], al); t[m, n] = t[n, m] = s; h[m, m] = w; h[n, n] = -w
        if in_e6(t) and in_e6(h): return t, h, h @ t
ts, hs, ks = zip(*[triple(T) for T in ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))]); com = lambda a, b: (a @ b == b @ a).all(); rs = list(itertools.combinations(range(4), 2))
check('t_r, h_r, k_r in e6; t_r symmetric, k_r antisymmetric, t_r^3 = t_r, k_r^2 = -t_r^2, tr t_r^2 = 12', all(in_e6(k) and (t == t.T).all() and (k == -k.T).all() and (t @ t @ t == t).all() and (k @ k == -t @ t).all() and np.trace(t @ t) == 12 for t, k in zip(ts, ks)))
check('the four sl(2) commute', all(com(a[r], b[s]) and com(a[s], b[r]) for r, s in rs for a in (ts, hs, ks) for b in (ts, hs, ks)))
P = {q: ts[q[0]] @ ts[q[0]] @ ts[q[1]] @ ts[q[1]] for q in rs}; R = lambda r, s, e: (ks[r] + e*ks[s]) @ P[r, s]
Z = [R(0, 1, 1) - R(2, 3, -1), R(0, 2, 1) - R(1, 3, -1), R(0, 3, -1) - R(1, 2, 1)]; comb = lambda z: sum(int(a)*b for a, b in zip(z, Z))
zs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]      # a quadratic form in z is determined by these six values
Df = D.astype(float)                                                         # float64 with integers far below 2^53 is exact
def X(z):   # sqrt(10) X_MN^P = D_MNQ Z^PQ + D_MQS D_NRT D^PQR Z^ST
    z = z.astype(float); v = np.tensordot(np.tensordot(z, Df, ([1], [2])), Df, ([2], [2])); return np.rint(np.tensordot(Df, z, ([2], [1])) + np.tensordot(Df, v, ([2, 1], [0, 3]))).astype(np.int64)
check('quadratic constraint Z^MN X_N = 0 for all z = (z1,z2,z3)', all(not np.tensordot(comb(z).astype(float), X(comb(z)).astype(float), ([1], [0])).any() for z in zs))
def signs(M):   # numbers of positive and negative eigenvalues of a symmetric integer matrix, from its characteristic polynomial (rule of Descartes, exact because all roots are real)
    c = [int(q) for q in fmpz_mat([[int(v) for v in r] for r in M]).charpoly().coeffs()]; ch = lambda v: sum(a*b < 0 for a, b in zip(v, v[1:]))
    return ch([q for q in c if q]), ch([q*(-1)**i for i, q in enumerate(c) if q])
x1 = X(comb((1, 1, 1))).astype(float); kap = np.rint(np.tensordot(x1, x1, ([1, 2], [2, 1]))).astype(np.int64); G = [I27 - 2*t @ t for t in ts]
check('trace form of the gauge algebra at z = (1,1,1): 6 non-compact and 9 compact directions, so su(3,1)', signs(kap) == (6, 9))
check('Gamma: gamma_r = 1 - 2 t_r^2 = exp(pi k_r); traces 3, and -5 for products of two; product of all four is 1; every gamma_r and every k_r leaves all Z(z) invariant', all((g @ g == I27).all() and all((g @ z @ g == z).all() for z in Z) for g in G) and [int(np.trace(g)) for g in G] == [3]*4 and all(np.trace(G[a] @ G[b]) == -5 for a, b in rs) and (G[0] @ G[1] @ G[2] @ G[3] == I27).all() and all(not (k @ z + z @ k.T).any() for k in ks for z in Z))
check('gauge algebra elements fixed by gamma_0: u(3), compact (0,9); by gamma_1, gamma_2, gamma_3: (4,5) as for u(2,1)', [signs(kap @ (I27 + g)) for g in G] == [(0, 9)] + [(4, 5)]*3)
# fixed subalgebra: 14 known elements, and an upper bound from a rank modulo a prime
zero = [ia[0, 5], ia[1, 4], ia[2, 3]]; bl = [P[0, 1] + P[2, 3], P[0, 2] + P[1, 3], P[0, 3] + P[1, 2]]; H2 = []
for q in ((1, -1, 0), (0, 1, -1)):
    for pm in itertools.permutations(zero):
        h = sum(a*b for a, b in zip(q, bl)).copy()
        for a, m in zip(q, pm): h[m, m] = -2*a
        if in_e6(h): H2.append(h); break
known = np.array([m.ravel() for m in (*ts, *hs, *ks, *H2)]); pr = 2147483629
rank = lambda m: nmod_mat(m.shape[0], m.shape[1], [int(v) % pr for v in m.ravel()], pr).rank()
free = [(a, b) for a in range(27) for b in range(27) if all(g[a, a] == g[b, b] for g in G)]; rng = np.random.default_rng(1); C = rng.integers(-3, 4, size=(27**3, 130)); eq = []
for a, b in free: t = np.zeros((27, 27), np.int64); t[a, b] = 1; u = np.tensordot(t, D, ([0], [0])); eq.append((u + u.transpose(1, 0, 2) + u.transpose(1, 2, 0)).ravel() @ C)
check('gamma_r are diagonal; the elements of e6 fixed by Gamma: at least %d, at most %d (4 sl(2) and R^2)' % (rank(known), len(free) - rank(np.array(eq))), all((g == np.diag(np.diag(g))).all() for g in G) and rank(known) == 14 == len(free) - rank(np.array(eq)))
check('R^2 multiplies Z_i by exp(2 s q_i), q1 + q2 + q3 = 0', len(H2) == 2 and all((h @ z + z @ h == 2*a*z).all() for h, q in zip(H2, ((1, -1, 0), (0, 1, -1))) for a, z in zip(q, Z)))
# closed form of the potential
M, p_, r_ = np.nonzero(D); pq = np.array([(i, j) for i in range(len(M)) for j in range(len(M)) if M[i] == M[j]]); a, b = pq.T; Pi, Ri, Si, Qi = p_[a], r_[a], p_[b], r_[b]; sg = D[M[a], Pi, Ri]*D[M[b], Si, Qi]
PR = [268435399, 268435367, 268435361]; mod = PR[0]*PR[1]*PR[2]
def V2(w):      # 2 V at the points exp(sum x_r t_r) Z(z), z in zs, exp(x_r) = w_r integer; exact
    bound = 1
    for v in w: bound *= 2*v*v                  # largest row sum of |E_r|, E_r = 2 w exp(x t)
    assert 2*(len(sg) + 729)*bound**4 < mod     # entries of Z(z) are at most 1 for z in zs
    x, m = [0]*len(zs), 1
    for q in PR:
        E = I27
        for t, v in zip(ts, w): E = E @ (2*v*I27 + (v*v - 1)*t + (v - 1)**2*(t @ t)) % q
        for n, z in enumerate(zs):
            y = E @ (comb(z) @ E.T % q) % q; r = (int((y*y % q).sum()) + int((sg*(y[Pi, Qi]*y[Si, Ri] % q)).sum())) % q; x[n] += m*((r - x[n])*pow(m, -1, q) % q)
        m *= q
    return [Fr(v if 2*v < m else v - m, int(np.prod([2*a for a in w]))**4) for v in x]
def K(z, c, e=2):
    n = sum(v*v for v in z); k = [[n if i == j else 0 for j in range(4)] for i in range(4)]
    for i, l, m in ((1, 2, 3), (2, 1, 3), (3, 1, 2)): k[0][i] = k[i][0] = e*z[l - 1]*z[m - 1]; k[l][m] = k[m][l] = -e*z[l - 1]*z[m - 1]
    return k
F = lambda z, c, e=2: 4*sum(K(z, c, e)[i][j]*(c[i]*c[j] - 1) for i in range(4) for j in range(4))
nodes = list(itertools.product((1, 2, 3), repeat=4)); ch = lambda w: [(Fr(v*v) + Fr(1, v*v))/2 for v in w]
if len(sys.argv) > 1: nodes = nodes[::int(sys.argv[1])]; print('only a part of the nodes is used: NOT the full check')
assert max(int(abs(comb(z)).max()) for z in zs) == 1; val = {(z, w): v for w in nodes for z, v in zip(zs, V2(w))}
check('V = 4 (c^T K c - 1^T K 1) at %d nodes c (three values of each c_r) and six z' % len(nodes), all(v == 2*F(z, ch(w)) for (z, w), v in val.items()))
check('control: with 3 instead of 2 in K this fails', any(v != 2*F(z, ch(w), 3) for (z, w), v in val.items()))
check('c = (1,C,C,C), z = (1,1,1): V = -12 (C-1)(C-3), proportional to eq. (4.15) of arXiv:2101.04149', all(F((1, 1, 1), (1, C, C, C)) == -12*(C - 1)*(C - 3) for C in map(Fr, range(1, 6))))
# identities of the uniqueness proof
R_ = fmpq_mpoly_ctx.get(['z1', 'z2', 'z3', 'u', 'S'], Ordering.degrevlex); z1, z2, z3, u, S = R_.gens(); zz = (z1, z2, z3); y = [v*v for v in zz]; N = sum(y[1:], y[0]); p = z1*z2*z3; Di = [N + 2*v for v in y]; DD = Di[0]*Di[1]*Di[2]
oth = ((1, 2), (0, 2), (0, 1)); cn = [2*(zz[i]*u - zz[l]*zz[m]) for i, (l, m) in enumerate(oth)]      # c_i = cn_i / D_i
FD = [S*y[i]*DD - 2*zz[l]*zz[m]*cn[i]*Di[l]*Di[m] + 2*zz[l]*zz[m]*cn[l]*cn[m]*Di[i] for i, (l, m) in enumerate(oth)]
f = lambda v, k=8: k*N*u**2*v - 16*p*N*u - 16*p**2 + 4*v*(3*N**2 + 4*N*v - 4*v**2)
check('sum z_i c_i - u = u (2 - N T) - 2 p T, T = sum 1/D_i', sum((zz[i]*cn[i]*Di[l]*Di[m] for i, (l, m) in enumerate(oth)), 0*u) - u*DD == u*(2*DD - N*sum((Di[l]*Di[m] for l, m in oth), 0*u)) - 2*p*sum((Di[l]*Di[m] for l, m in oth), 0*u))
check('(F_i - F_j) D1 D2 D3 = (y_i - y_j)(S D1 D2 D3 - f(y_l)) for the three pairs', all(FD[i] - FD[j] == (y[i] - y[j])*(S*DD - f(y[3 - i - j])) for i, j in ((0, 1), (0, 2), (1, 2))))
check('control: with 7 instead of 8 in f this fails', FD[0] - FD[1] != (y[0] - y[1])*(S*DD - f(y[2], 7)))
Q_ = fmpq_mpoly_ctx.get(['s'], Ordering.degrevlex); s, = Q_.gens(); t = s*s; w = 6 - t; un = 2*(8 + 7*t); c1, c3 = 2*(4 + t), 10*s    # z = (1,1,s); common denominator s w:  u = un/(s w), c1 = c2 = c1/(s w), c3 = c3/(s w)
nn = 2 + t; check('z = (1,1,s), t = s^2: c1 = c2 = 2(4+t)/(s(6-t)), c3 = 10/(6-t) solve the equations in x', nn*c1 + 2*s*s*w - 2*(c1 + s*c3) == 0 and nn*c3 + 2*s*w - 4*s*c1 == 0 and 2*c1 + s*c3 == un)
Sn = 2*c1**2 + c3**2 - 3*t*w**2; g = lambda a, b, cc: a*Sn - 2*s*w*b + cc                         # s^2 w^2 F_i
F1 = Sn - 2*s*(c1*s*w) + 2*s*c1*c3; F3 = t*Sn - 2*(c3*s*w) + 2*c1**2
check('F_1 - F_3 = (1 - t)(48 + 40 t - 3 t^2)/(6 - t)^2', F1 - F3 == (1 - t)*t*(48 + 40*t - 3*t**2))
print('RESULT ALL CHECKS PASSED' if all(ok) else 'RESULT NOT PASSED'); raise SystemExit(0 if all(ok) else 1)
