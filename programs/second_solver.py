"""Second program, separate code and another construction of E6: 27 = A_ij (15) + B_ia (12) of SL(6) x SL(2), cubic form = Pfaffian of A + A B B.
usage: second_solver.py CLASS [CLASS ...]      CLASS = A4, A3+A1, 2A2+A1, A2+2A1, 2A2, A2+A1, A2, 3A1, 2A1
For each class and each normal form of the sl2-component l of Theta it lists all solution families of the quadratic constraint on the sl2-invariant tensors
(Python fractions).  A family whose non-zero coordinates all have weight 1 for one torus element h satisfies h.Theta = Theta ("scaled").  For every other
family random points are tested: each has to satisfy the full constraint and either Theta in e6.Theta, or dim g0 = rank tr_27 = 15.  A family for which no point
is found has to be empty: the program derives 1 = 0 from its remaining equations, exactly (function contradiction).  The multiplets of l and the types of
its normal forms are computed and compared with the list that is used.  The last step is a test at random points and not a proof.  The proof is in classes_complete.py."""
import collections, itertools, math, sys, time
from fractions import Fraction as Fr
import numpy as np
T0 = time.time(); P = 2147483647
A = list(itertools.combinations(range(6), 2)); ia = {q: i for i, q in enumerate(A)}; ib = lambda i, a: 15 + 2*i + a
D = np.zeros((27, 27, 27), np.int64); sgn = lambda s: (-1)**sum(s[a] > s[b] for a in range(6) for b in range(a + 1, 6))
for a, b, c in itertools.permutations(A, 3):
    if len(set(a + b + c)) == 6: D[ia[a], ia[b], ia[c]] = sgn(a + b + c)
for (i, j), k in ia.items():
    for u, v, s in ((ib(i, 0), ib(j, 1), 1), (ib(i, 1), ib(j, 0), -1)):
        for q in itertools.permutations((k, u, v)): D[q] = s
DF = D.astype(float); I27 = np.eye(27, dtype=np.int64)
def element(a, b): R = np.zeros((27, 27), np.int64); R[a, b] = 1; return 3*R + np.trace(R)*I27 - 3*(D[:, b, :]@D[:, a, :].T)
def root(a, b): T = element(a, b); return T//abs(T).max()
E0 = [root(ib(i, 0), ib(i + 1, 0)) for i in range(5)] + [root(ib(3, 1), ia[4, 5])]; H0 = [x@x.T - x.T@x for x in E0]
C = np.array([[int(np.trace(a@b))//6 for b in H0] for a in H0]); assert round(np.linalg.det(C)) == 3 and all(C[i, i] == 2 for i in range(6)); HW = np.array([np.diag(h) for h in H0])
EDGES = [(i, j) for i in range(6) for j in range(i) if C[i, j]]; assert sorted(EDGES) == [(1, 0), (2, 1), (3, 2), (4, 3), (5, 2)]              # chain 0-1-2-3-4 with 5 attached to 2
NODES = {'2A1': [0, 2], '3A1': [0, 2, 4], 'A2': [0, 1], 'A2+A1': [0, 1, 3], 'A2+2A1': [0, 1, 3, 5], '2A2': [0, 1, 3, 4], '2A2+A1': [0, 1, 3, 4, 5], 'A3+A1': [0, 1, 2, 4], 'A4': [0, 1, 2, 3]}

def kind(nodes):
    """Dynkin type of a node set without a branch point: connected components are chains A_n."""
    todo = sorted(nodes); comps = []
    while todo:
        c = {todo[0]}
        while True:
            m = c | {j for j in todo for i in c if C[i, j]}
            if m == c: break
            c = m
        assert all(sum(1 for j in c if j != i and C[i, j]) <= 2 for i in c); comps.append(len(c)); todo = [j for j in todo if j not in c]
    q = collections.Counter(comps); return '+'.join('%sA%d' % (q[n] if q[n] > 1 else '', n) for n in sorted(q, reverse=True))

def rref(rows):
    rows = [[x if isinstance(x, Fr) else Fr(int(x)) for x in r] for r in rows]; rows = [r for r in rows if any(r)]; out = []; n = len(rows[0]) if rows else 0
    for c in range(n):
        k = next((i for i, r in enumerate(rows) if r[c]), None)
        if k is None: continue
        r = rows.pop(k); r = [x/r[c] if x else x for x in r]; f = lambda q: [x - q[c]*y if y else x for x, y in zip(q, r)] if q[c] else q
        rows = [q for q in map(f, rows) if any(q)]; out = [f(q) for q in out] + [r]
        if not rows: break
    return out
def null(M, n):
    R = rref(M); piv = [next(i for i, x in enumerate(r) if x) for r in R]; out = []
    for f in [i for i in range(n) if i not in piv]:
        v = [Fr(0)]*n; v[f] = Fr(1)
        for r, p in zip(R, piv): v[p] = -r[f]
        l = int(np.lcm.reduce([x.denominator for x in v])); out.append([int(x*l) for x in v])
    return out
def rank_mod(M):
    M = np.array(M, np.int64) % P; r = 0
    for c in range(M.shape[1]):
        q = np.nonzero(M[r:, c])[0]
        if len(q) == 0: continue
        q = q[0] + r; M[[r, q]] = M[[q, r]]; M[r] = M[r]*pow(int(M[r, c]), P - 2, P) % P; o = np.nonzero(M[r+1:, c])[0] + r + 1; M[o] = (M[o] - M[o, c][:, None]*M[r] % P) % P; r += 1
        if r == M.shape[0]: break
    return r
def X_of(Z):                                                                       # x[M,N,P]: the generator gauged by e_M maps e_N to sum_P x[M,N,P] e_P
    z = Z.astype(float); t = np.tensordot(DF, z, ([2], [1])); u = np.tensordot(np.tensordot(DF, z, ([2], [0])), DF, ([2], [2]))
    return np.rint(t + (u.transpose(0, 2, 1, 3).reshape(729, 729)@DF.reshape(27, 729).T).reshape(27, 27, 27)).astype(np.int64)

LTRACE = 'imnp,np->im'                                                             # tr(X_M s): the generator gauged by e_M has the matrix entries (P,N), so s enters with (N,P)
def centraliser_roots(E, F, H, tw):
    """Weights of the roots of the centraliser of the sl2 under its torus tw."""
    seen = set(); grp = collections.defaultdict(list); out = set()
    for a, b in itertools.permutations(range(27), 2):
        r = tuple(HW[:, a] - HW[:, b]); w = tuple(int(t[a] - t[b]) for t in tw)
        if r in seen or not any(w): continue
        seen.add(r); T = element(a, b)
        if T.any() and (H@T == T@H).all(): grp[w].append(T//abs(T).max())
    for w, ts in grp.items():
        M = np.array([np.concatenate([(E@T - T@E).ravel(), (F@T - T@F).ravel()]) for T in ts]).T
        if not M.any() or null(np.unique(M[M.any(1)], axis=0).tolist(), len(ts)): out.add(w)
    return out
def multiplets(lf, W, roots):
    """The multiplets of the centraliser in the space of l: lists of numbers of the forms, and the number of the form of weight zero under the semisimple part (or None)."""
    lw = []; left = set(range(len(lf))); out = []
    for r in lf: q = {W[i] for i, x in enumerate(r) if x}; assert len(q) == 1; lw.append(q.pop())
    while left:
        c = [min(left)]; left.remove(c[0])
        for i in c: new = [j for j in sorted(left) if tuple(x - y for x, y in zip(lw[i], lw[j])) in roots]; c += new; left -= set(new)
        z = [k for k in c if len(c) > 1 and all(len(c)*x == sum(lw[j][t] for j in c) for t, x in enumerate(lw[k]))]; assert len(z) <= 1; out.append((sorted(c), z[0] if z else None))
    return out
def kind_of(on, multi):
    """Type of a normal form of l in each multiplet: 0 zero, 1 a vector of non-zero weight (null in the adjoint of sl2 and in the 7 of G2), 2 the vector of weight zero (not null)."""
    assert all(len(on & set(c)) <= 1 for c, _ in multi); return tuple(0 if not on & set(c) else 2 if z in on else 1 for c, z in multi)

def sector(name):
    idx = NODES[name]; assert kind(idx) == name, 'node set %s is of type %s and not %s' % (idx, kind(idx), name)
    c = np.rint(np.linalg.solve(C[np.ix_(idx, idx)].astype(float), 2*np.ones(len(idx)))).astype(int); E = sum(E0[i] for i in idx); F = sum(int(x)*E0[i].T for x, i in zip(c, idx)); H = E@F - F@E; assert (H@E - E@H == 2*E).all()
    tw = [sum(int(q)*HW[i] for i, q in enumerate(t)) for t in null(C[idx].tolist(), 6)]; h = np.diag(H); bl = collections.defaultdict(list); U, W = [], []
    for a in range(27):
        for b in range(a):
            if h[a] + h[b] == 0: bl[tuple(int(t[a] + t[b]) for t in tw)].append((a, b))
    for w, prs in sorted(bl.items()):
        cols = []
        for a, b in prs: Z = np.zeros((27, 27), np.int64); Z[a, b] = 1; Z[b, a] = -1; cols.append((Z, np.concatenate([(E@Z + Z@E.T).ravel(), (F@Z + Z@F.T).ravel()])))
        M = np.array([q for _, q in cols]).T; M = np.unique(M[M.any(1)], axis=0)
        for v in null(M.tolist(), len(prs)): U.append(sum(x*Z for x, (Z, _) in zip(v, cols))); W.append(w)
    X = np.array([X_of(Z) for Z in U]); n = len(U); U = np.array(U); lf = rref(np.unique(np.stack([np.einsum(LTRACE, X, s) for s in (E, F, H)], 1).reshape(n, -1).T, axis=0).tolist())
    mult = int((h == 2).sum() - (h == 4).sum()); assert len(lf) == mult, 'the space of l has dimension %d and not %d, the multiplicity of the triplet in the 27' % (len(lf), mult); multi = multiplets(lf, W, centraliser_roots(E, F, H, tw))
    rng = np.random.default_rng(0); pr = rng.integers(-3, 4, size=(729, 90)); Xr = X.reshape(n, 27, 729)@pr; mr = rng.integers(-3, 4, size=(27*90, 300)); wk = collections.defaultdict(list); eqs = []
    for i in range(n):
        for j in range(i, n): wk[tuple(np.array(W[i]) + np.array(W[j]))].append((i, j))
    for w, ks in wk.items():
        M = np.array([(U[i]@Xr[j] + (U[j]@Xr[i] if i != j else 0)).ravel() for i, j in ks])@mr[:, :len(ks) + 12]
        if M.any(): eqs += [{k: x for k, x in zip(ks, r) if x} for r in rref(M.T.tolist())]
    return U, W, X, lf, eqs, multi

# polynomials: {sorted tuple of variables: coefficient}
def put(e, v, l):                                                                  # x_v -> l
    o = collections.defaultdict(Fr)
    for m, c in e.items():
        q = [(tuple(x for x in m if x != v), c)]
        for _ in range(m.count(v)): q = [(r + a, c_*b) for r, c_ in q for a, b in l.items()]
        for r, c_ in q: o[tuple(sorted(r))] += c_
    return {m: c for m, c in o.items() if c}
def reduce(eqs):
    ms = sorted({m for e in eqs for m in e}, key=lambda m: (-len(m), m)); return [{m: x for m, x in zip(ms, r) if x} for r in rref([[e.get(m, Fr(0)) for m in ms] for e in eqs])]
def solve(eqs, sol, out):
    while True:
        eqs = [e for e in eqs if e]; eqs = reduce(eqs) if eqs else []
        if any(set(e) == {()} for e in eqs): return
        e = next((e for e in eqs if max(map(len, e)) == 1), None)
        if e is None: break
        v = next(m for m in e if m)[0]; l = {m: -c/e[(v,)] for m, c in e.items() if m != (v,)}; sol = {a: put(b, v, l) for a, b in sol.items()}; sol[v] = l; eqs = [put(f, v, l) for f in eqs]
    for e in eqs:                                                                  # a quadratic equation in one variable with rational roots: one branch for each root
        vs = {i for m in e for i in m}
        if len(vs) == 1 and max(map(len, e)) == 2:
            v = vs.pop(); a, b, c = e[(v, v)], e.get((v,), Fr(0)), e.get((), Fr(0)); q = b*b - 4*a*c; t = Fr(math.isqrt(abs(q.numerator)), math.isqrt(q.denominator))
            if t*t == q:
                for r in {(-b + t)/(2*a), (-b - t)/(2*a)}: l = {(): r} if r else {}; solve([put(f, v, l) for f in eqs], {**{a: put(b, v, l) for a, b in sol.items()}, v: l}, out)
                return
    for e in sorted(eqs, key=len):
        com = set(e and next(iter(e))) if len(e) == 1 else set.intersection(*[set(m) for m in e])
        if com:
            v = min(com); solve([put(f, v, {}) for f in eqs], {**{a: put(b, v, {}) for a, b in sol.items()}, v: {}}, out); q = {}
            for m, c in e.items(): m = list(m); m.remove(v); q[tuple(m)] = c
            solve(eqs + [q], sol, out); return
    out.append((sol, eqs))
show = lambda e: ' '.join('%s%s' % ('%+g' % float(c) if m == () or abs(c) != 1 else '+' if c > 0 else '-', '*'.join('x%d' % i for i in m)) for m, c in e.items()) or '0'
def one_weight(ws): return not any(r[-1] and not any(r[:-1]) for r in rref([[Fr(x) for x in w] + [Fr(1)] for w in ws]))

GEN = np.array([element(a, b) for a in range(27) for b in range(27)])[np.random.default_rng(2).permutation(729)[:230]]; UP = np.triu_indices(27, 1); MIX = np.random.default_rng(3).integers(-9, 10, size=(230, 95)); PRO = np.random.default_rng(1).integers(0, 1000, size=(729, 60))
def point_type(U, X, c):
    l = int(np.lcm.reduce([x.denominator for x in c])); v = [int(x*l) for x in c]; assert max(map(abs, v)) < 10**6; Z = sum(a*u for a, u in zip(v, U)); x = sum(a*u for a, u in zip(v, X))
    if np.tensordot(Z.astype(object) if abs(Z).max() > 10**5 else Z, x, ([1], [0])).any(): return 'CONSTRAINT VIOLATED'
    o = np.array([(g@Z + Z@g.T)[UP] for g in GEN]); o = (MIX.T@(o % P)) % P; r = rank_mod(o)
    if rank_mod(np.concatenate([o, Z[UP][None]])) == r: return 'in e6.Theta'
    x = x % P; L = (x.reshape(27, 729)@PRO) % P; g = rank_mod(L); y = x.reshape(27, 729); t = np.array([[int((y[a]*(x[b].T.ravel()) % P).sum() % P) for b in range(27)] for a in range(27)]); k = rank_mod(t)
    return 'dim g0 = %d, rank tr_27 = %d' % (g, k)
def sample(sol, res, n, rng):
    """One random rational point of a family; None if the random choices contradict the remaining equations."""
    while True:
        free = [i for i in range(n) if i not in sol]
        if not free: return [sol[i].get((), Fr(0)) for i in range(n)]
        used = [i for i in free if any(i in m for e in res for m in e)]; v = int(rng.choice(used or free)); eq = {(v,): Fr(1)}; c = int(rng.choice([-3, -2, -1, 0, 1, 2, 3])); eq.update({(): Fr(-c)} if c else {}); out = []; solve(res + [eq], sol, out)
        if not out: return None
        sol, res = out[int(rng.integers(len(out)))]

def contradiction(res):
    """True if 1 = 0 follows from the equations by multiplying them with variables up to degree D and taking linear combinations over Q, D = 2, 3, 4."""
    vs = sorted({i for e in res for m in e for i in m}); key = lambda m: (len(m), m)
    def echelon(rows):
        piv = {}
        for r in rows:
            r = dict(r)
            while r:
                m = max(r, key=key); c = r[m]
                if m not in piv: piv[m] = {k: x/c for k, x in r.items()}; break
                for k, x in piv[m].items():
                    y = r.get(k, 0) - c*x
                    if y: r[k] = y
                    else: r.pop(k, None)
            if () in piv: break
        return piv
    for D in (2, 3, 4):
        if D > 2 and math.comb(len(vs) + D, D) > 6000: return False                 # too large: not decided, the family counts as FAILED
        G = echelon(res)
        while True:
            if () in G: return True
            N = echelon(sorted(list(G.values()) + [{tuple(sorted(m + (v,))): c for m, c in g.items()} for g in G.values() if max(map(len, g)) < D for v in vs], key=len))
            if () in N: return True
            if len(N) == len(G): break
            G = N
    return False
def normal_2A1(U, W, lf, eqs):
    """Class 2A1.  The centraliser is so(7) + C, U = 1 + 7 + 35 (charge c0) + 21 (charge -2 c0); l is the 1, xi the 7, F the 35.
    (a) For l = 1 the constraint contains exactly 7 independent linear equations for the part of charge c0; they form a submodule of 7 + 35, so they say xi = 0.
    (b) F is the structure tensor of a metric Lie algebra with an ideal sl2 on a non-degenerate E3 (paper, class 2A1), so the sl2 of a short root of so(7) annihilates F: linear equations."""
    idx = NODES['2A1']; E = E0[idx[0]] + E0[idx[1]]; F = E.T; H = E@F - F@E; assert (H@E - E@H == 2*E).all(); tw = [sum(int(q)*HW[i] for i, q in enumerate(t)) for t in null(C[idx].tolist(), 6)]; R = {}
    for a, b in itertools.permutations(range(27), 2):
        w = tuple(HW[:, a] - HW[:, b])
        if w not in R: T = element(a, b); R[w] = (T//abs(T).max() if T.any() else None, tuple(int(t[a] - t[b]) for t in tw))
    grp = collections.defaultdict(list); cen = {}; short = []
    for T, w in R.values():
        if T is not None and any(w) and (H@T == T@H).all(): grp[w].append(T)
    for w, ts in grp.items():
        M = np.array([(E@T - T@E).ravel() for T in ts]).T; v = null(np.unique(M[M.any(1)], axis=0).tolist(), len(ts)) if M.any() else [[int(i == j) for j in range(len(ts))] for i in range(len(ts))]; assert len(v) <= 1
        if v:
            cen[w] = sum(x*T for x, T in zip(v[0], ts)); assert (F@cen[w] == cen[w]@F).all()
            if sum(1 for x in v[0] if x) == 2: short.append(w)
    assert len(cen) == 18 and len(short) == 6; c = null([list(w) for w in cen], len(tw)); assert len(c) == 1; ch = [sum(x*y for x, y in zip(c[0], w)) for w in W]; lead = next(i for i, x in enumerate(lf[0]) if x); c0 = ch[lead]
    up = [i for i in range(len(U)) if ch[i] == c0]; assert len(up) == 43 and all(x == -2*c0 for i, x in enumerate(ch) if i not in up) and len(lf) == 1
    l = {**{(i,): -x/lf[0][lead] for i, x in enumerate(lf[0]) if x and i != lead}, (): 1/lf[0][lead]}; L = [e for e in reduce([f for f in (put(f, lead, l) for f in eqs) if f]) if max(map(len, e)) <= 1]
    assert all(() not in e for e in L) and all(len({ch[m[0]] for m in e}) == 1 for e in L); k = sum(1 for e in L if next(iter(e))[0] in up); assert k == 7, '(a)'
    s1 = short[0]; s2 = tuple(-x for x in s1); assert s2 in short; rows = []
    for g in (cen[s1], cen[s2]): M = np.array([(g@U[i] + U[i]@g.T)[np.triu_indices(27, 1)] if i in up else np.zeros(351, np.int64) for i in range(len(U))]).T; rows += np.unique(M[M.any(1)], axis=0).tolist()
    rows = rref(rows); assert len(rows) == 33                                       # 3 on the seven xi, 30 on the 35
    print('   linear equations for l = 1: %d on the part of charge c0 (xi = 0), %d on the 21' % (k, len(L) - k)); return [{(i,): x for i, x in enumerate(r) if x} for r in rows]

def forms(name, multi):
    """The normal forms of l (set of the coordinates that are 1), further fixed coordinates, label.  The list has to contain every type of l != 0; for A2 an element of E6
    exchanges the two triplets, so l in the second triplet alone is not listed."""
    if name == 'A2+A1': (t, _), (o, _) = sorted(multi, key=lambda q: -len(q[0])); assert (len(t), len(o)) == (3, 1); return [({t[0]}, {}, 'triplet'), ({o[0]}, {}, 'singlet'), ({t[0], o[0]}, {}, 'triplet + singlet')]
    z = lambda *a: {k: 0 for k in a}; b0 = z(17, 20, 21, 42, 45, 50)
    if name == 'A2': return [({0}, {**b0, 20: 1, 50: 1}, 'rank b = 3'), ({0}, {**b0, 20: 1}, 'rank b = 2'), ({0}, {**b0, 17: 1}, 'rank b = 1'), ({0}, {**b0, **z(2, 7, 23, 26, 29, 32)}, 'b = 0, xi = 0'), ({0}, {**b0, **z(7, 23, 26, 29, 32), 2: 1}, 'b = 0, rank xi = 1'), ({0}, {**b0, **z(7, 23, 26, 32), 2: 1, 29: 1}, 'b = 0, rank xi = 2'), ({0, 1}, {}, '')]
    return {'2A1': [({0}, {}, 'F = a E3 + F\' on E4')], 'A4': [({0}, {}, '')], 'A3+A1': [({0}, {}, '')], '3A1': [({0}, {}, '')], 'A2+2A1': [({0}, {}, ''), ({1}, {}, ''), ({2}, {}, '')], '2A2+A1': [({0}, {}, ''), ({1}, {}, ''), ({2}, {}, '')], '2A2': [({0}, {}, ''), ({3}, {}, ''), ({6}, {}, '')]}[name]
def run(name, points=6):
    U, W, X, lf, eqs, multi = sector(name); n = len(U); rng = np.random.default_rng(1); ok = True; print('CASE %s: node set %s of type %s, dim U = %d, %d equations (%.1f s)' % (name, NODES[name], kind(NODES[name]), n, len(eqs), time.time() - T0), flush=True)
    if name == '3A1':                                                              # two consequences of the constraint for l = e0 in this basis: they leave four values of (x7, y), y = x10 - x11
        E = reduce(list(eqs) + [{**{(i,): c for i, c in enumerate(r) if c}, **({(): Fr(-1)} if k == 0 else {})} for k, r in enumerate(lf)])
        while True:
            e = next((e for e in E if max(map(len, e)) == 1), None)
            if e is None: break
            v = max(m for m in e if m)[0]; l = {m: -c/e[(v,)] for m, c in e.items() if m != (v,)}; two = [put(f, v, l) for f in (two if 'two' in locals() else [{(7, 7): Fr(1), (7,): Fr(2, 3)}, {(10, 10): Fr(1), (10, 11): Fr(-2), (11, 11): Fr(1), (7, 10): Fr(1), (7, 11): Fr(-1), (10,): Fr(2), (11,): Fr(-2), (7,): Fr(2)}])]; E = reduce([f for f in (put(f, v, l) for f in E) if f])
        good = [len(reduce(E + [f])) == len(E) for f in two]; ok &= all(good); print('   x7 (x7 + 2/3) = 0: %s;  (y + x7)(y + 2) = 0 with y = x10 - x11: %s' % tuple('follows from the constraint' if g else 'FAILED' for g in good))
    extra = normal_2A1(U, W, lf, eqs) if name == '2A1' else []
    todo = forms(name, multi); need = set(itertools.product(*[(0, 1) if z is None else (0, 1, 2) for _, z in multi])) - {(0,)*len(multi)} - ({(0, 1)} if name == 'A2' else set())
    print('   multiplets of l: %s; types of normal forms %s' % (', '.join('%s%s' % (c, '' if z is None else ' (weight zero: %d)' % z) for c, z in multi), sorted(need))); assert {kind_of(on, multi) for on, _, _ in todo} == need, 'normal forms of l are missing'
    for on, fix, lab in todo:
        E = list(eqs) + extra + [{**{(i,): c for i, c in enumerate(r) if c}, **({(): Fr(-1)} if k in on else {})} for k, r in enumerate(lf)] + [{(i,): Fr(1), **({(): -Fr(b)} if b else {})} for i, b in fix.items()]; out = []; solve(E, {}, out); seen = set(); scaled = empty = 0; tab = collections.Counter(); left = []
        for sol, res in out:
            free = [i for i in range(n) if i not in sol]; key = (tuple(free), str(sorted((a, show(b)) for a, b in sol.items() if b)), str([show(r) for r in res]))
            if key in seen: continue
            seen.add(key)
            if one_weight([W[a] for a, b in sol.items() if b] + [W[a] for a in free]): scaled += 1
            else: left.append((sol, res, free))
        for sol, res, free in left:
            k = 0
            for _ in range(20*points):
                c = sample(sol, res, n, rng)
                if c is None: continue
                if max(abs(int(x*int(np.lcm.reduce([y.denominator for y in c])))) for x in c) >= 10**6: continue      # numbers too large for the exact test in point_type: draw another point
                tab[point_type(U, X, c)] += 1; k += 1
                if k == points: break
            if k == 0:                                                              # no point found: the family has to be empty
                if contradiction(res): empty += 1
                else: ok = False; print('   FAILED: no point found and no contradiction derived; free x%s; equations %s' % (free, ' ; '.join(map(show, res))[:1500]))
        good = set(tab) <= {'in e6.Theta', 'dim g0 = 15, rank tr_27 = 15'}; ok &= good; print('   l = %-8s %-20s families %3d, scaled %3d, others %2d, %d of them empty (1 = 0 derived); random points of the others: %s (%.1f s)%s' % ('+'.join('e%d' % k for k in sorted(on)), lab, len(seen), scaled, len(left), empty, dict(tab) or '-', time.time() - T0, '' if good else '  FAILED'), flush=True)
    return ok
if __name__ == '__main__':
    r = [run(k) for k in sys.argv[1:]]; print('RESULT ALL CHECKS PASSED' if r and all(r) else 'RESULT NOT PASSED'); sys.exit(0 if r and all(r) else 1)
