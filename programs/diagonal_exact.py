"""so(p,q) theories, p+q=6, on the ten scalars fixed by the diagonal sign matrices: exact check of the closed form
  V = P sum_e y_e^2 - 2(1+pi) sum_{opposite} y_e y_e' - 2 sum_{r<u} c_r c_u (y_rs y_rt + y_us y_ut),   c_r=cosh 2x_r, s_r=sinh 2x_r, P=c1c2c3c4, pi=+-s1s2s3s4,
edges e=rs of a tetrahedron = the six directions, {s,t} = the two other vertices. 27 = a_ij + b_i^1, b_i^2, cubic form Pf(a) + a_ij b_i^1 b_j^2, 2V = |Z|^2 + sum_M tr(d_M Z d_M Z).
V is a Laurent polynomial in W_r=exp(2x_r) with exponents -2..2 (checked: exp(i pi k_r) maps Z to -Z) and quadratic in y: 5^4 nodes and 21 pairs determine it. Three primes; the
coefficients (times 2^8) are integers below 2^40 (sum of absolute values of all terms), so equality modulo the primes is equality."""
import itertools, sys
import numpy as np
ok = []
def check(t, v): ok.append(bool(v)); print(('ok      ' if v else 'FAILED  ') + t, flush=True)
P2 = list(itertools.combinations(range(6), 2)); ia = {}
for n, (i, j) in enumerate(P2): ia[i, j] = (n, 1); ia[j, i] = (n, -1)
ib = lambda i, al: 15 + 6*al + i; d = np.zeros((27, 27, 27), np.int64)
def perm_sign(p): return round(np.linalg.det(np.eye(len(p))[list(p)]))
for p in itertools.permutations(range(6)):
    if p[0] < p[1] and p[2] < p[3] and p[4] < p[5]: d[ia[p[0], p[1]][0], ia[p[2], p[3]][0], ia[p[4], p[5]][0]] = perm_sign(p)
for (i, j), (n, s) in ia.items():
    for q in itertools.permutations((n, ib(i, 0), ib(j, 1))): d[q] += s
d = np.where(abs(d) > 0, np.sign(d), 0)
check('cubic form symmetric, 45 terms', all((d == d.transpose(q)).all() for q in itertools.permutations(range(3))) and np.count_nonzero(d) == 270)
def inv(t): a = np.tensordot(t.T, d, 1); return np.abs(a + a.transpose(1, 0, 2) + a.transpose(1, 2, 0)).max() == 0
E = list(itertools.combinations(range(4), 2)); num = {e: i for i, e in enumerate(E)}; ed = lambda a, b: num[min(a, b), max(a, b)]
def gen(T):
    Tc = tuple(i for i in range(6) if i not in T)
    for sg in itertools.product((1, -1), repeat=6):
        t = np.zeros((27, 27), np.int64); it = iter(sg)
        for S, al in ((T, 0), (Tc, 1)):
            for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): n, _ = ia[S[a], S[b]]; t[n, ib(S[c], al)] = t[ib(S[c], al), n] = next(it)
        if inv(t): return t
def commuting():
    out = []
    for u in range(4):
        t = gen(tuple(ed(u, v) for v in range(4) if v != u)); out.append(t)
    return out
ts = commuting(); check('four commuting symmetric elements of e6(6) with t^3 = t, tr t^2 = 12', all(t is not None and (t@t@t == t).all() and np.trace(t@t) == 12 for t in ts) and all((a@b == b@a).all() for a, b in itertools.combinations(ts, 2)))
def ZY(y):
    Z = np.zeros((27, 27), np.int64)
    for i in range(6): Z[ib(i, 0), ib(i, 1)] = y[i]; Z[ib(i, 1), ib(i, 0)] = -y[i]
    return Z
# Lambda^2(27) index placement: Z^{MN} lives on the b-block; in this basis b carries lower gl(6) index, the point acts by E Z E^T
one = np.eye(27, dtype=np.int64); check('exp(i pi k_r) = 1 - 2t_r^2 maps Z_y to -Z_y', all(((one - 2*t@t)@ZY([1, 2, 3, 5, 7, 11])@(one - 2*t@t) == -ZY([1, 2, 3, 5, 7, 11])).all() for t in ts))
opp = [(0, 5), (1, 4), (2, 3)]
def closed(c, s, y, q, sg, cc=2):
    P = c[0]*c[1] % q*c[2] % q*c[3] % q; pi = sg*(s[0]*s[1] % q*s[2] % q*s[3]) % q; v = P*(sum(a*a for a in y) % q) - 2*(1 + pi)*(sum(y[a]*y[b] for a, b in opp) % q)
    for r, u in itertools.combinations(range(4), 2):
        m, n = [k for k in range(4) if k not in (r, u)]; v = (v - cc*(c[r]*c[u] % q)*((y[ed(r, m)]*y[ed(r, n)] + y[ed(u, m)]*y[ed(u, n)]) % q)) % q
    return v % q
def potential(Es, Z, q):    # batch of points; 2V = |Z'|^2 + sum tr(dZ' dZ')
    ZZ = np.matmul(np.matmul(Es, Z) % q, Es.transpose(0, 2, 1)) % q; n = (ZZ*ZZ % q).sum((1, 2)); tr = 0
    nz = [(M, np.nonzero(d[M])) for M in range(27)]
    for M, (A, B) in nz:     # d_M has one entry +-1 per row on its support
        v = d[M][A, B]; W = ZZ[:, B][:, :, A]*v[None, :, None]  # (d_M Z)[A_i, A_j] = v_i Z[B_i, A_j]
        tr = tr + (W*W.transpose(0, 2, 1) % q).sum((1, 2))
    return (n + tr) % q
sgn = set(); bad = 0; count = 0; ctl = 0
for q in (33554393, 33554383, 33554371):
    h2 = pow(2, -1, q); nodes = [2, 3, 5, 7, 11]; fac = {}
    for r in range(4):
        for w in nodes:
            wi = pow(w, -1, q); ch = (w + wi)*h2 % q; sh = (w - wi)*h2 % q; fac[r, w] = ((one + sh*ts[r] + (ch - 1)*(ts[r]@ts[r])) % q, (w*w + wi*wi)*h2 % q, (w*w - wi*wi)*h2 % q)
    pts = list(itertools.product(nodes, repeat=4)); G = np.array([fac[0, a][0]@fac[1, b][0] % q @ (fac[2, c][0]@fac[3, e][0] % q) % q for a, b, c, e in pts]); C = [np.array([fac[r, p[r]][1] for p in pts]) for r in range(4)]; S = [np.array([fac[r, p[r]][2] for p in pts]) for r in range(4)]
    for i in range(6):
        for j in range(i, 6):
            y = [0]*6; y[i] += 1; y[j] += 1 if j != i else 0; v = potential(G, ZY(y), q); count += len(pts)
            hit = [g for g in (1, -1) if (v == 2*closed(C, S, y, q, g) % q).all()] ; bad += not hit
            if (i, j) in opp: sgn.add(tuple(hit))
            elif i != j: ctl += not (v == 2*closed(C, S, y, q, 1, 3) % q).all()
check('closed form at all %d nodes (three primes)' % count, bad == 0); check('one sign of s1s2s3s4 for all three pairs of opposite edges: %s' % sorted(sgn), len(sgn) == 1 and len(next(iter(sgn))) == 1)
check('control: a changed coefficient (3 instead of 2) is rejected for all 12 pairs of adjacent edges and all primes', ctl == 36)
print('RESULT ' + ('ALL CHECKS PASSED' if all(ok) else 'FAILED')); sys.exit(not all(ok))
