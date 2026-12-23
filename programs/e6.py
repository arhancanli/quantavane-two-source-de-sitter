"""E6 on the 27, built from the cubic form det a + det b + det c - tr(abc) of three 3x3 matrices.  Integers and rationals only.

Conventions.  d = matrix of the cubic form, entries 0, 1, -1, with d_{MPQ} d_{NPQ} = 10 delta_{MN}.  Elements of e6 are 27x27 matrices acting on
column vectors of the 27.  An embedding tensor is an antisymmetric matrix Z (the 351); g in e6 acts by g Z + Z g^T.
X[M] (matrix) = the generator that the vector e_M gauges:  X[M]^P_N = d_{MNQ} Z^{PQ} + d_{MQS} Z^{ST} d_{NRT} d_{PQR}.
Quadratic constraint: sum_N Z^{MN} X[N] = 0."""
import collections, itertools
import numpy as np
from flint import fmpq, fmpq_mat

def ix(s, i, j): return 9*s + 3*i + j

def cubic():
    d = np.zeros((27, 27, 27), np.int64)
    perms = list(itertools.permutations(range(3)))
    sign = {q: round(np.linalg.det(np.eye(3)[list(q)])) for q in perms}
    for s in range(3):
        for q in perms:
            for o in perms:
                d[ix(s, o[0], q[o[0]]), ix(s, o[1], q[o[1]]), ix(s, o[2], q[o[2]])] = sign[q]
    for i, j, k in itertools.product(range(3), repeat=3):
        for q in itertools.permutations((ix(0, i, j), ix(1, j, k), ix(2, k, i))): d[q] = -1
    return d

d = cubic(); df = d.astype(float); ONE = np.eye(27, dtype=np.int64)
assert (np.einsum('mkl,nkl->mn', d, d) == 10*ONE).all()

def proj18(R):
    """18 times the orthogonal projection of a 27x27 matrix on e6 (checked in foundations.py)."""
    q = np.einsum('kl,mkp,nlp->nm', R.astype(float), df, df, optimize=True)
    return 3*R + np.trace(R)*ONE - 3*np.rint(q).astype(np.int64)

def elem(a, b):
    R = np.zeros((27, 27), np.int64); R[a, b] = 1; return proj18(R)

def in_e6(t):
    y = np.tensordot(t, d, ([0], [0])); return not (y + y.transpose(1, 0, 2) + y.transpose(1, 2, 0)).any()

def X_of(Z):
    """Integer array x[M,P,N] = X[M]^P_N.  All intermediate numbers are far below 2^53."""
    z = Z.astype(float); a = np.einsum('mnq,pq->mpn', df, z)
    u = np.tensordot(np.tensordot(df, z, ([2], [0])), df, ([2], [2]))          # u[m,q,n,r] = d[m,q,s] Z[s,t] d[n,r,t]
    return np.rint(a + np.tensordot(u, df, ([1, 3], [1, 2])).transpose(0, 2, 1)).astype(np.int64)

# ---- roots
WT = np.array([np.diag(elem(a, a)) for a in range(27)])                        # WT[:,a] = weight of e_a (redundant coordinates)
ROOT = {}
def _roots():
    for a in range(27):
        for b in range(27):
            if a != b:
                t = elem(a, b)
                if t.any(): ROOT.setdefault(tuple(WT[:, a] - WT[:, b]), t//abs(t).max())
_roots()
assert len(ROOT) == 72
_f = np.random.default_rng(7).integers(-999, 999, size=27)
POS = [r for r in ROOT if np.dot(_f, r) > 0]; assert len(POS) == 36
_ps = set(POS); SIMPLE = [r for r in POS if not any(tuple(np.array(r) - np.array(q)) in _ps for q in POS)]; assert len(SIMPLE) == 6
ES = [ROOT[r] for r in SIMPLE]; HS = [x@x.T - x.T@x for x in ES]
CARTAN = np.array([[int(np.trace(a@b))//6 for b in HS] for a in HS])

def dynkin_type(nodes):
    """Type of the subdiagram on the given nodes, read off from the Cartan matrix."""
    left = set(nodes); out = []
    while left:
        comp = [left.pop()]
        for i in comp:
            new = [j for j in left if CARTAN[i, j]]; comp += new; left -= set(new)
        deg = sorted(sum(1 for j in comp if j != i and CARTAN[i, j]) for i in comp); n = len(comp)
        if deg[-1] <= 2: out.append('A%d' % n)
        else:
            c = next(i for i in comp if sum(1 for j in comp if j != i and CARTAN[i, j]) == 3); arms = []
            for s in [j for j in comp if j != c and CARTAN[c, j]]:
                k = [c, s]
                while True:
                    nx = [j for j in comp if j not in k and CARTAN[k[-1], j]]
                    if not nx: break
                    k.append(nx[0])
                arms.append(len(k) - 1)
            arms.sort(); out.append('D%d' % n if arms[:2] == [1, 1] else 'E%d' % n if arms[:2] == [1, 2] else '?')
    c = collections.Counter(out)
    return '+'.join(('%d' % c[k] if c[k] > 1 else '') + k for k in sorted(c, key=lambda s: (-int(s[1:]), s)))

assert dynkin_type(range(6)) == 'E6' and round(np.linalg.det(CARTAN)) == 3

def nodes_of_type(name):
    return next(list(q) for k in range(1, 7) for q in itertools.combinations(range(6), k) if dynkin_type(q) == name)

def principal_sl2(nodes):
    c = np.rint(np.linalg.solve(CARTAN[np.ix_(nodes, nodes)].astype(float), 2*np.ones(len(nodes)))).astype(int)
    E = sum(ES[i] for i in nodes); F = sum(int(x)*ES[i].T for x, i in zip(c, nodes)); H = E@F - F@E
    assert (H@E - E@H == 2*E).all() and (H@F - F@H == -2*F).all(); return E, F, H

# ---- exact linear algebra
def rref(rows):
    """Reduced row echelon form over Q; returns (rows as lists of fmpq, pivots)."""
    if not len(rows): return [], []
    M, r = fmpq_mat([[x if isinstance(x, fmpq) else fmpq(int(x)) for x in q] for q in rows]).rref(); n = M.ncols(); out = []; piv = []
    for i in range(r):
        q = [M[i, j] for j in range(n)]; out.append(q); piv.append(next(j for j in range(n) if q[j] != 0))
    return out, piv

def nullspace(rows, n):
    """Integer basis of the null space; the k-th vector is the only one with a non-zero entry at the k-th free column."""
    R, piv = rref(rows); out = []; free = [j for j in range(n) if j not in piv]
    for f in free:
        v = [fmpq(0)]*n; v[f] = fmpq(1)
        for q, p in zip(R, piv): v[p] = -q[f]
        l = 1
        for x in v: l = l*int(x.q)//int(np.gcd(l, int(x.q)))
        out.append([int(x*l) for x in v])
    return out, free

class Sector:
    """All embedding tensors invariant under the principal sl2 of the Levi subalgebra on the given nodes.
    U: integer basis (weight vectors of the torus of the centraliser), W: weights, X: generators, eqs: consequences of the quadratic constraint
    (as dictionaries {(i,j): coefficient}), lforms: the sl2-component of Theta as linear forms, cent: basis of the centraliser, act: its action on U."""
    def __init__(self, nodes, seed=1):
        self.nodes = list(nodes); self.type = dynkin_type(nodes); self.E, self.F, self.H = E, F, H = principal_sl2(self.nodes); h = np.diag(H)
        lam = np.array([np.diag(x) for x in HS]).T; m3 = np.rint(3*lam@np.linalg.inv(CARTAN)).astype(int); assert (m3@CARTAN == 3*lam).all()
        oth = [k for k in range(6) if k not in self.nodes]; tw = m3[:, oth]                                 # weights under the torus commuting with the sl2
        bl = collections.defaultdict(list)
        for a in range(27):
            for b in range(a + 1, 27):
                if h[a] + h[b] == 0: bl[tuple(int(x) for x in tw[a] + tw[b])].append((a, b))
        U, W, P = [], [], []
        for w, prs in sorted(bl.items()):
            Zs = []
            for a, b in prs: Z = np.zeros((27, 27), np.int64); Z[a, b] = 1; Z[b, a] = -1; Zs.append(Z)
            M = np.array([(E@Z + Z@E.T).ravel() for Z in Zs]).T; M = np.unique(M[M.any(1)], axis=0)
            vs, free = nullspace(M.tolist(), len(prs))
            for v, f in zip(vs, free): U.append(sum(x*Z for x, Z in zip(v, Zs))); W.append(w); P.append((prs[f], v[f]))
        for Z in U: assert not (E@Z + Z@E.T).any() and not (F@Z + Z@F.T).any()
        self.U = np.array(U); self.W = W; self.P = P; self.n = n = len(U); self.X = np.array([X_of(Z) for Z in U])
        # sl2-component of Theta: the numbers tr(X[M] s), s in the sl2
        cov = np.stack([np.einsum('imab,ba->im', self.X, s) for s in (E, F, H)], 1).reshape(n, -1); self.lforms = rref(np.unique(cov.T, axis=0).tolist())[0]
        # centraliser of the sl2: torus and root vectors
        cen = [np.diag(tw[:, k]) for k in range(len(oth))]; ctype = ['t']*len(oth); rb = collections.defaultdict(list); cw = [(0,)*len(oth)]*len(oth)
        for r, t in ROOT.items():
            if (H@t == t@H).all():
                a, b = np.argwhere(t)[0]; w = tuple(int(x) for x in tw[a] - tw[b])
                if any(w): rb[w].append(t)
        for w, ts in sorted(rb.items()):
            M = np.array([(E@t - t@E).ravel() for t in ts]).T; M = np.unique(M[M.any(1)], axis=0)
            for v in nullspace(M.tolist(), len(ts))[0]: cen.append(sum(x*t for x, t in zip(v, ts))); ctype.append('r'); cw.append(w)
        self.cent, self.ctype, self.cw = cen, ctype, cw
        for g in cen: assert not (g@E - E@g).any() and not (g@F - F@g).any() and in_e6(g)
        self.act = [self.matrix(g) for g in cen]
        # consequences of the quadratic constraint: random integer combinations of its components, weight by weight
        rng = np.random.default_rng(seed); pr = rng.integers(-3, 4, size=(729, 84)); mr = rng.integers(-3, 4, size=(27*84, 400))
        Xr = (self.X.reshape(n, 27, 729)@pr).astype(float); Uf = self.U.astype(float); wk = collections.defaultdict(list); self.eqs = []
        for i in range(n):
            for j in range(i, n): wk[tuple(x + y for x, y in zip(W[i], W[j]))].append((i, j))
        for w, ks in sorted(wk.items()):
            rows = []
            for i, j in ks:
                c = Uf[i]@Xr[j]; c = c + Uf[j]@Xr[i] if i != j else c; rows.append(np.rint(c).astype(np.int64).ravel())
            M = np.array(rows)@mr[:, :min(400, len(ks) + 12)]
            if M.any(): self.eqs += [{k: x for k, x in zip(ks, r) if x != 0} for r in rref(M.T.tolist())[0]]
    def matrix(self, g):
        """Action of g on U: list of rows of fmpq; checked to be exact."""
        Y = [g@Z + Z@g.T for Z in self.U]; A = [[fmpq(int(y[p]), int(q)) for y in Y] for p, q in self.P]
        l = 1
        for r in A:
            for x in r: l = l*int(x.q)//int(np.gcd(l, int(x.q)))
        AI = np.array([[int(x*l) for x in r] for r in A], np.int64).reshape(self.n, self.n); assert (np.tensordot(AI.T, self.U, 1) == l*np.array(Y)).all(); return A
    def tensor(self, c):
        """Integer Z and X for coefficients c (rationals), scaled by the common denominator."""
        c = [x if isinstance(x, fmpq) else fmpq(int(x)) for x in c]; l = 1
        for x in c: l = l*int(x.q)//int(np.gcd(l, int(x.q)))
        v = [int(x*l) for x in c]; Z = sum(a*u for a, u in zip(v, self.U)); return Z, sum(a*u for a, u in zip(v, self.X))

def rank_mod(M, p=2147483629):
    """Rank modulo the prime p: a lower bound for the rank over Q."""
    M = np.array(M, dtype=np.int64) % p; r = 0
    for k in range(M.shape[1]):
        q = np.nonzero(M[r:, k])[0]
        if len(q) == 0: continue
        q = q[0] + r; M[[r, q]] = M[[q, r]]; M[r] = M[r]*pow(int(M[r, k]), p - 2, p) % p; o = np.nonzero(M[r+1:, k])[0] + r + 1
        M[o] = (M[o] - M[o, k][:, None]*M[r] % p) % p; r += 1
        if r == M.shape[0]: break
    return r
