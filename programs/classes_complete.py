"""Complete solution of the quadratic constraint on the sl2-invariant embedding tensors, class by class (Proposition 10 of the paper).
usage: python3 classes_complete.py CLASS [CLASS ...]      CLASS = A4, A3+A1, 2A2+A1, A2+2A1, 2A2, A2+A1, A2, 3A1, 2A1

For every normal form of the sl2-component of Theta the program goes through a finite decision tree.  At a node: a list of polynomial equations, a list of
polynomials known to be non-zero, and Theta itself as a vector of polynomials (up to a non-zero factor).  Steps: linear elimination, factorisation of an
equation (one branch for each factor), division by a coefficient (one branch where it is zero, one where it is not), and scaling: a coordinate that is
not zero is set to 1 with the torus of the centraliser and the overall factor, as long as its weight is independent of the weights used before (the program
checks that all polynomials of the node are homogeneous for the rest of the torus).  At a leaf no equation is left, and
Theta(p) depends on free parameters p.  A leaf is closed in one of four ways:
  empty  : the equations contradict each other or a non-vanishing condition;
  torus  : (tested at every node) one element h of the torus of the centraliser has weight 1 on every non-zero coordinate, so h.Theta = Theta;
  linear : the linear system h.Theta(p) = Theta(p) for h in the centraliser is solved by elimination, with further branches where a pivot vanishes and where
           a remaining right-hand side vanishes;
  sl4    : the E6-invariant I6(Theta) = d d K K K, K_MN = tr X_M X_N, is not zero.  Then the gauge algebra is sl(4) (Proposition 7 of the paper).
If a leaf can be closed in none of these ways the program prints FAILED.  All arithmetic is exact over Q.
For the classes 3A1 and A2 equations from the index rule are added (function index_rule).  For A2 with b = 0 the normal forms are refined (function b0_forms).
Only consequences of the constraint are used, so the result does not depend on their number."""
import itertools, sys, time, collections
import numpy as np
from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx, Ordering
import e6
from e6 import Sector, nodes_of_type, rref, d
sys.setrecursionlimit(10000); T0 = time.time()
TRIPLES = [t for t in itertools.product(range(27), repeat=3) if d[t]]; SORTED = [t for t in TRIPLES if t[0] < t[1] < t[2]]

class Solver:
    def __init__(self, sec):
        self.s = sec; self.n = n = sec.n; self.R = fmpq_mpoly_ctx.get(['x%d' % i for i in range(n)], Ordering.degrevlex); self.x = self.R.gens(); self.one = self.R.constant(1); self.zero = self.R.constant(0)
        self.act = [[[(j, c) for j, c in enumerate(r) if c != 0] for r in A] for A in sec.act]; self.tor = [k for k, c in enumerate(sec.ctype) if c == 't']
        self.count = collections.Counter(); self.failed = []; self.rng = np.random.default_rng(3); self.K = {}; self.fcache = {}; self.points = []
        self.wt = [self.weight(i) for i in range(n)]
        self.eqs = [sum((self.x[i]*self.x[j]*c for (i, j), c in e.items()), self.zero) for e in sec.eqs]
    def form(self, r): return sum((self.x[i]*c for i, c in enumerate(r) if c != 0), self.zero)
    def fac(self, f):                                                              # distinct irreducible factors (normalised)
        k = str(f)
        if k not in self.fcache: self.fcache[k] = [g for g, _ in f.factor()[1]]
        return self.fcache[k]
    # ---- substitution v = -r/c (c a non-zero constant or a product of polynomials known to be non-zero)
    def coeffs(self, f, v):
        out = {}
        for m, c in f.to_dict().items(): out.setdefault(m[v], {})[m[:v] + (0,) + m[v+1:]] = c
        return {k: self.R.from_dict(q) for k, q in out.items()}
    def subst(self, f, v, r, c, deg=None):
        k = self.coeffs(f, v); D = (max(k) if k else 0) if deg is None else deg
        if not k or (max(k) == 0 and D == 0): return f
        return sum((q*(-r)**i*c**(D - i) for i, q in k.items()), self.zero)
    def substitute(self, E, N, T, v, r, c):
        if c.is_constant(): r = r*(1/fmpq(c.leading_coefficient())); c = self.one
        E = [self.subst(f, v, r, c) for f in E]; dg = max([f.degrees()[v] for f in T if not f.is_zero()] + [0]); T = [self.subst(f, v, r, c, dg) if not f.is_zero() else f for f in T]; M = []
        for f in N:
            g = self.subst(f, v, r, c)
            if g.is_zero(): return None
            M += [h for h in self.fac(g) if h not in M]
        return [f for f in E if not f.is_zero()], M, T
    def reduce(self, E):                                                           # linear algebra on the equations, monomials as unknowns
        ds = [f.to_dict() for f in E]; ms = sorted({m for q in ds for m in q}, key=lambda m: (-sum(m), m)); ixm = {m: i for i, m in enumerate(ms)}; rows = []
        for q in ds:
            r = [fmpq(0)]*len(ms)
            for m, c in q.items(): r[ixm[m]] = c
            rows.append(r)
        return [self.R.from_dict({ms[i]: c for i, c in enumerate(r) if c != 0}) for r in rref(rows)[0]]
    # ---- the decision tree
    def node(self, E, N, T, M, depth=0):
        if depth > 400: self.fail('depth', N, T); return
        while True:
            E = [f for f in E if not f.is_zero()]
            if self.torus(T): self.count['torus'] += 1; return                      # closed whatever the remaining equations say
            i = next((i for i, f in enumerate(self.x) if f in N and len(rref(M + [self.weight(i)])[0]) > len(M)), None)
            if i is not None: self.homogeneous(E, N, T, M); M = M + [self.weight(i)]; E, N, T = self.substitute(E, N, T, i, -self.one, self.one); continue       # torus and overall factor: x_i = 1
            if not E: return self.leaf(N, T, M, depth)
            low = [f for f in E if f.total_degree() <= 1]                            # linear equations first, then linear algebra on all equations
            if low: E = [f for f in E if f.total_degree() > 1] + self.reduce(low)
            else: E = self.reduce(E)
            lin = [f for f in E if f.total_degree() <= 1]
            if lin:                                                                # all linear equations at once; they are reduced, so the pivots do not occur in the others
                if any(f.is_constant() for f in lin): self.count['empty'] += 1; return
                im = list(self.x)
                for f in lin: v = max(i for i, k in enumerate(f.degrees()) if k); c = f.to_dict()[tuple(int(i == v) for i in range(self.n))]; im[v] = self.x[v] - f*(1/c)
                put = lambda f: f if f.is_zero() or f.is_constant() else f.compose(*im); E = [g for g in map(put, E) if not g.is_zero()]; T = [put(f) for f in T]; N = [put(f) for f in N]
                if any(f.is_zero() for f in N): self.count['empty'] += 1; return
                M_ = []
                for f in N: M_ += [g for g in self.fac(f) if g not in M_]
                N = M_; continue
            F = []
            for f in E:
                fs = [g for g in self.fac(f) if g not in N]
                if not fs: self.count['empty'] += 1; return
                F.append(fs)
            best = None                                                            # an equation with one factor, linear in a variable with invertible coefficient
            for fs in F:
                if len(fs) == 1:
                    f = fs[0]
                    for v, k in enumerate(f.degrees()):
                        if k == 1:
                            q = self.coeffs(f, v); c = q[1]; new = [] if c.is_constant() else [g for g in self.fac(c) if g not in N]; key = (len(new), len(f.to_dict()), sum(g.total_degree() for g in new), c.total_degree())
                            if best is None or key < best[0]: best = (key, v, q.get(0, self.zero), c, new)
            if best and best[0][0] == 0:
                st = self.substitute([g for fs in F for g in [self.prod(fs)]], N, T, best[1], best[2], best[3])
                if st is None: self.count['empty'] += 1; return
                E, N, T = st; continue
            E = [self.prod(fs) for fs in F]; multi = [fs for fs in F if len(fs) > 1]
            if multi:
                fs = min(multi, key=lambda fs: (len(fs), sum(g.total_degree() for g in fs), sum(len(g.to_dict()) for g in fs))); f = min(fs, key=lambda g: (g.total_degree(), len(g.to_dict())))
            elif best: f = min(best[4], key=lambda g: (g.total_degree(), len(g.to_dict())))
            else:                                                                  # no equation is linear in any variable: add a resultant of two of them
                f = self.eliminate(E, N)
                if f is None: self.fail('no linear variable: ' + '; '.join(map(str, E[:5])), N, T); return
                E = E + [f]; continue
            self.node(E + [f], N, T, M, depth + 1); N = N + [f]; depth += 1           # branch f = 0, then go on with f != 0
    def eliminate(self, E, N):
        """A resultant of two equations that has a factor in fewer variables; it vanishes on all common zeros."""
        size = lambda f, g: (sum(1 for a, b in zip(f.degrees(), g.degrees()) if a or b), f.total_degree()*g.total_degree(), len(f.to_dict()) + len(g.to_dict()))
        for f, g in sorted(itertools.combinations(E, 2), key=lambda t: size(*t))[:12]:
            for v in range(self.n):
                if f.degrees()[v] and g.degrees()[v]:
                    r = f.resultant(g, v)
                    if r.is_zero(): continue
                    r = self.prod([h for h in self.fac(r) if h not in N])
                    if len(self.reduce(E + [r])) > len(E): return r                # only if it is new
        return None
    def used(self, eq):
        """Weights of the coordinates that the normal form sets to 1; they have to be independent."""
        out = []
        for f in eq:
            q = f.to_dict()
            if q.get((0,)*self.n, 0) != 0: w = {tuple(self.weight(next(i for i in range(self.n) if m[i]))) for m in q if any(m)}; assert len(w) == 1; out.append(list(w.pop()))
        assert len(rref(out)[0]) == len(out); return out
    def homogeneous(self, E, N, T, M):
        """The part of the torus (with the overall factor) that keeps the coordinates already set to 1 has to preserve the case: every polynomial in E and N is
        homogeneous, and Theta(x) is covariant up to a factor.  Weights are compared modulo the span of M."""
        R, piv = rref(M) if M else ([], [])
        def mod(w):
            for r, p in zip(R, piv):
                if w[p] != 0: c = w[p]; w = [a - c*b for a, b in zip(w, r)]
            return tuple(w)
        def weights(f, shift=None):
            out = set()
            for m in f.to_dict():
                w = [fmpq(0)]*(len(self.tor) + 1) if shift is None else [-a for a in shift]
                for i, k in enumerate(m):
                    if k: w = [a + int(k)*b for a, b in zip(w, self.wt[i])]
                out.add(mod(w))
            return out
        assert all(len(weights(f)) == 1 for f in E + N), 'not homogeneous'
        assert len(set().union(*(weights(f, self.wt[i]) for i, f in enumerate(T) if not f.is_zero()))) == 1, 'Theta not covariant'
    def prod(self, fs):
        f = self.one
        for g in fs: f = f*g
        return f
    def fail(self, why, N, T): self.count['FAILED'] += 1; self.failed.append((why, [str(f) for f in N], {i: str(f) for i, f in enumerate(T) if not f.is_zero()}))
    # ---- leaves
    def weight(self, i): return [self.s.act[k][i][i] for k in self.tor] + [fmpq(1)]
    def torus(self, T):
        S = [i for i, f in enumerate(T) if not f.is_zero()]; R = rref([self.weight(i) for i in S])[1]; return len(self.tor) not in R
    def matrix(self, T): return [[sum((T[j]*c for j, c in A[i]), T[0]*0) for A in self.act] for i in range(self.n)]
    def value(self, N, T):
        while True:
            p = [fmpq(int(a)) for a in self.rng.choice([-7, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 7], self.n)]
            if all(f(*p) != 0 for f in N): return [f(*p) if not f.is_zero() else fmpq(0) for f in T]
    def inside(self, c):
        A = [[sum((c[j]*q for j, q in B[i]), fmpq(0)) for B in self.act] + [c[i]] for i in range(self.n)]; return len(self.act) not in rref(A)[1]
    def I6(self, T):
        S = [i for i, f in enumerate(T) if not f.is_zero()]; K = [[None]*27 for _ in range(27)]; X = self.s.X; G = {}
        for a, i in enumerate(S):
            for j in S[a:]:
                k = np.einsum('mab,nba->mn', X[i], X[j]) if (i, j) not in self.K else self.K[i, j]; self.K[i, j] = k; G[i, j] = T[i]*T[j]
                k = k + k.T if i != j else k
                for m, n in np.argwhere(k): K[m][n] = (K[m][n] if K[m][n] is not None else self.zero) + G[i, j]*int(k[m, n])
        out = self.zero
        for a, b, c in SORTED:
            for e, f, g in TRIPLES:
                if K[a][e] is not None and K[b][f] is not None and K[c][g] is not None: out += K[a][e]*K[b][f]*K[c][g]*int(d[a, b, c]*d[e, f, g])
        return out
    def leaf(self, N, T, M, depth):
        if all(f.is_zero() for f in T): self.fail('Theta = 0', N, T); return
        val = self.value(N, T)
        if not self.inside(val):
            I = self.I6(T)
            if I.is_zero(): self.fail('outside, I6 = 0', N, T); return
            new = [] if I.is_constant() else [g for g in self.fac(I) if g not in N]
            if not new: self.count['sl4'] += 1; self.points.append(val); return
            f = min(new, key=lambda g: (g.total_degree(), len(g.to_dict()))); self.node([f], N, T, M, depth + 1); return self.node([], N + [f], T, M, depth + 1)
        A = [r + [t] for r, t in zip(self.matrix(T), T)]; m = len(self.act); A = [r for r in A if any(not f.is_zero() for f in r)]
        while True:
            best = None
            for i, r in enumerate(A):
                for j in range(m):
                    f = r[j]
                    if f.is_zero(): continue
                    new = [] if f.is_constant() else [g for g in self.fac(f) if g not in N]; key = (len(new), sum(g.total_degree() for g in new), f.total_degree(), len(f.to_dict()), sum(1 for g in r if not g.is_zero()))
                    if best is None or key < best[0]: best = (key, i, j, new)
                    if key[2] == 0 and key[4] <= 2: break
                if best and best[0][2] == 0 and best[0][4] <= 2: break
            if best is None: break
            _, i, j, new = best
            for g in new: self.node([g], N, T, M, depth + 1); N = N + [g]
            r = A.pop(i); B = []
            for q in A:
                if not q[j].is_zero(): q = [r[j]*a - q[j]*b for a, b in zip(q, r)]
                if any(not f.is_zero() for f in q): B.append(self.primitive(q, N))
            A = B
        if A:                                                                      # the remaining rows read 0 = f with f not the zero polynomial: a solution h exists only where all these f vanish
            fs = min(([g for g in self.fac(r[m]) if g not in N] for r in A), key=lambda fs: (len(fs), sum(g.total_degree() for g in fs)))
            if not fs: self.fail('h.Theta = Theta has no solution', N, T); return
            for g in fs: self.node([g], N, T, M, depth + 1); N = N + [g]            # f = 0, one branch for each factor
            return self.leaf(N, T, M, depth)                                       # f not 0: now every point is outside, and I6 decides
        self.count['linear'] += 1
    def primitive(self, q, N):                                                     # divide a row by a common factor that is known to be non-zero
        g = None
        for f in q:
            if not f.is_zero():
                g = f if g is None else g.gcd(f)
                if g.is_constant(): return q
        for h in self.fac(g):
            while h in N and all(f.is_zero() or divides(h, f) for f in q): q = [f if f.is_zero() else f/h for f in q]
        return q

def divides(h, f):
    try: f/h; return True
    except Exception: return False

# ---- normal forms
def graph_components(m, linked):
    left = set(range(m)); out = []
    while left:
        c = [left.pop()]
        for i in c: new = [j for j in left if linked(i, j) or linked(j, i)]; c += new; left -= set(new)
        out.append(sorted(c))
    return sorted(out)

def l_components(s, lead):
    """The space of l as a module of the centraliser: indices of the linear forms, grouped into irreducible multiplets."""
    act = [[[sum((r[i]*A[i][j] for i in range(s.n) if r[i] != 0), fmpq(0)) for j in lead] for r in s.lforms] for A, t in zip(s.act, s.ctype) if t == 'r']
    return graph_components(len(lead), lambda i, j: any(m[i][j] != 0 for m in act)), act

def coroot_values(s):
    """For each root of the centraliser: (index of the root vector, value of its coroot on every coordinate of U)."""
    out = []
    for k, g in enumerate(s.cent):
        if s.ctype[k] != 'r': continue
        q = next(j for j in range(len(s.cent)) if s.ctype[j] == 'r' and tuple(-x for x in s.cw[j]) == s.cw[k]); h = g@s.cent[q] - s.cent[q]@g; c = h@g - g@h; a, b = np.argwhere(g)[0]; l = fmpq(int(c[a, b]), int(g[a, b]))
        assert l != 0 and (c*int(l.q) == int(l.p)*g).all() and (h == np.diag(np.diag(h))).all(); hm = s.matrix(h); out.append((k, [2*hm[i][i]/l for i in range(s.n)]))
    return out

def normal_forms(s, V):
    """All cases (label, list of polynomials that are set to zero).  Up to the centraliser and an overall factor they cover every Theta with l != 0."""
    x = V.x; l = s.lforms; lead = [next(i for i, c in enumerate(r) if c != 0) for r in l]; f = [V.form(r) for r in l]; comp, lact = l_components(s, lead)
    choices = []; cv = coroot_values(s); zw = {k for k in range(len(l)) if all(v[lead[k]] == 0 for _, v in cv)}                  # zw: weight zero under the semisimple part
    for c in comp:                                                                 # c: an irreducible multiplet of the centraliser inside the space of l
        z = [k for k in c if k in zw] if len(c) > 1 else []; nz = [k for k in c if k not in z]; nr = sum(1 for m in lact if any(m[i][j] != 0 for i in c for j in c))
        # singlet; triplet of sl3 (one orbit); adjoint of sl2 and 7 of G2 (two orbits up to a factor: null and not null)
        assert (len(c), len(z), nr) in ((1, 0, 0), (3, 0, 6), (3, 1, 2), (7, 1, 12)); choices.append([None, nz[0]] + z)
    out = []
    for q in itertools.product(*choices):
        on = [k for k in q if k is not None]
        if on: out.append(('l = ' + ' + '.join('e%d%s' % (k, next('' if len(c) == 1 or not any(j in zw for j in c) else ' (not null)' if k in zw else ' (null)' for c in comp if k in c)) for k in on), on, [f[k] - (1 if k in on else 0) for k in range(len(l))]))
    if s.type != 'A2': return [(a, c) for a, _, c in out]
    # A2: the centraliser is sl3 + sl3.  If l lies in one of the two triplets, b (Sym^2 of a triplet of the other sl3) is brought to diagonal form.
    res = []
    for lab, on, eq in out:
        if len(on) == 2: res.append((lab, eq)); continue
        i0 = lead[on[0]]; c0 = next(c for c in comp if on[0] in c); rootn = [k for k, t in enumerate(s.ctype) if t == 'r']; R1 = [k for k, m in zip(rootn, lact) if any(m[i][j] != 0 for i in c0 for j in c0)]; val = dict(cv); R2 = [k for k in val if k not in R1]; assert len(R1) == len(R2) == 6
        ext = [i for i in range(s.n) if s.W.count(s.W[i]) == 1 and all(val[k][i] == -val[k][i0] for k in R1) and any(abs(val[k][i]) == 2 for k in R2)]; assert len(ext) == 3
        off = [r for r in rref([s.act[k][i] for i in ext for k in R2])[0]]; assert len(off) == 3 and all(r[i] == 0 for r in off for i in ext)
        for rk in range(4):
            q = eq + [V.form(r) for r in off] + [x[i] - (1 if m < rk else 0) for m, i in enumerate(ext)]
            if rk: res.append(('%s, rank b = %d' % (lab, rk), q))
            else: res += [('%s, b = 0, %s' % (lab, t), q + z) for t, z in b0_forms(s, V, q)]
    return res

def skew_form(s, V):
    """Class A2.  The restriction of Z to the six triplets of the sl2 is (metric of the triplet) x (skew form w on the six-dimensional multiplicity space).
    Returns w (linear forms in the coordinates) and the two halves of the multiplicity space, the triplets of the two sl3 of the centraliser."""
    h = np.diag(s.H); p, q = np.nonzero(h == 2)[0], np.nonzero(h == -2)[0]; assert len(p) == len(q) == 6
    Li = fmpq_mat([[fmpq(int(x)) for x in r] for r in (s.F@s.F)[np.ix_(q, p)]]).transpose().inv(); om = [fmpq_mat([[fmpq(int(x)) for x in r] for r in Z[np.ix_(p, q)]])*Li for Z in s.U]
    assert all(m[i, j] == -m[j, i] for m in om for i in range(6) for j in range(6))
    rv = [g for g, t in zip(s.cent, s.ctype) if t == 'r']; halves = graph_components(6, lambda i, j: any(g[p[i], p[j]] for g in rv)); assert [len(c) for c in halves] == [3, 3]
    # each sl3 acts on its own half only, with its six roots: a triplet
    assert all(sum(1 for g in rv if g[np.ix_(p[c], p[c])].any()) == 6 for c in halves) and not any(all(g[np.ix_(p[c], p[c])].any() for c in halves) for g in rv)
    return (lambda i, j: V.form([m[i, j] for m in om])), halves

def settle(V, E, targets):
    """Solves all linear equations that the span of E contains, again and again; the targets go through the same substitutions.  Returns the reduced list E and the targets."""
    while True:
        E = V.reduce([f for f in E if not f.is_zero()]); lin = [f for f in E if f.total_degree() <= 1]
        if not lin: return E, targets
        assert not any(f.is_constant() for f in lin); im = list(V.x)
        for f in lin: v = max(i for i, k in enumerate(f.degrees()) if k); c = f.to_dict()[tuple(int(i == v) for i in range(V.n))]; im[v] = V.x[v] - f*(1/c)
        put = lambda f: f if f.is_zero() or f.is_constant() else f.compose(*im); E = [put(f) for f in E]; targets = [put(f) for f in targets]
def in_span(V, E, fs): fs = [f for f in fs if not f.is_zero()]; return not fs or len(V.reduce(E + fs)) == len(E)

def b0_forms(s, V, eq):
    """Class A2, l = a1 ^ a2 in one half P of the multiplicity space, b = 0 (both are part of eq).  Q is the other half.  H = SL(P) x SL(Q), SL(2) acts on a1, a2.
    xi = w(a, b), a in P, b in Q.  f = the coordinates f_a^{bc} = f_a^{cb}, a = a1, a2, with the weight of xi(a, b') plus the weight of a symmetric tensor of Q.
    Step 1 (checked): the Pfaffians give w(a3, .) = 0 and rank xi <= 1.  SL(2) x SL(Q) fixes l and b = 0 and acts on xi as on 2 x 3: xi = 0, or xi(a1, q1) = 1 and all others 0.
    Step 2, xi = 0 (checked): the 15 minors of the 2 x 6 matrix f follow from the constraint, so f_a = u_a f; SL(2) x SL(Q) and the torus give f_{a2} = 0, f_{a1} = diag(1..1,0..0).
    Step 3, xi(a1, q1) = 1 (checked): f_a^{q1 c} = 0 follows from the constraint.  SL(2) of q2, q3 and the torus make f_{a2} = diag(1,1), diag(1,0) or 0 on q2, q3.  If it is not 0, the
    unipotent element a2 -> a2 + t a1, which fixes l and xi, removes f_{a1}^{q2 q2}.  If it is 0, f_{a1} is 0 or diag(1, free)."""
    n = V.n; w, halves = skew_form(s, V); val = dict(coroot_values(s)); xs = lambda f: [i for i, k in enumerate(f.degrees()) if k]
    pairs = lambda c: list(itertools.combinations(c, 2)); tg = [w(*t) for c in halves for t in pairs(c)]; _, tg = settle(V, eq, tg); hit = [k for k, f in enumerate(tg) if not f.is_zero()]
    assert len(hit) == 1 and tg[hit[0]].is_constant(); P, Q = halves if hit[0] < 3 else halves[::-1]; a1, a2 = pairs(P)[hit[0] % 3]; a3 = next(i for i in P if i not in (a1, a2)); q1, q2, q3 = Q
    xi = [w(a, b) for a in P for b in Q]; mi = [w(a1, b)*w(a2, c) - w(a1, c)*w(a2, b) for b, c in pairs(Q)]
    E, t = settle(V, eq + index_rule(s, V), [w(a3, b) for b in Q] + mi); assert in_span(V, E, t), 'step 1'
    # the coordinates f as linear forms (rows): diagonal entries have a weight that occurs once; the others are obtained with root vectors
    mul = lambda r, k: [sum((r[i]*s.act[k][i][j] for i in range(n) if r[i] != 0 and s.act[k][i][j] != 0), fmpq(0)) for j in range(n)]
    ws = lambda r: {s.W[j] for j in range(n) if r[j] != 0}; wx = lambda a, b: s.W[xs(w(a, b))[0]]
    onP = [k for k in val if all(val[k][xs(w(a1, b))[0]] == val[k][xs(w(a1, q1))[0]] for b in Q)]; onQ = [k for k in val if k not in onP]; assert len(onP) == len(onQ) == 6
    def diag(b):
        j = xs(w(a1, b))[0]; c = [i for i in range(n) if s.W.count(s.W[i]) == 1 and all(val[k][i] == val[k][j] for k in onP) and all(val[k][i] == -2*val[k][j] for k in onQ)]; assert len(c) == 1
        return [fmpq(int(i == c[0])) for i in range(n)]
    f1 = {(b, b): diag(b) for b in Q}
    for b, c in pairs(Q): e = next(e for e in Q if e not in (b, c)); f1[b, c] = next(r for r in (mul(f1[b, b], k) for k in onQ) if ws(r) == {wx(a1, e)})
    d2 = lambda k: mul(f1[q1, q1], k); k2 = [k for k in onP if ws(d2(k)) and next(iter(ws(d2(k)))) == tuple(x - y + z for x, y, z in zip(wx(a2, q1), wx(a1, q1), next(iter(ws(f1[q1, q1])))))]; assert len(k2) == 1
    F1 = {b: V.form(r) for b, r in f1.items()}; F2 = {b: V.form(mul(r, k2[0])) for b, r in f1.items()}; assert not any(f.is_zero() for f in F2.values()); keys = list(F1); dg = [(b, b) for b in Q]; off = pairs(Q); out = []
    # step 2
    E, t = settle(V, V.eqs + eq + xi, [F1[u]*F2[v] - F1[v]*F2[u] for u, v in pairs(keys)]); assert in_span(V, E, t), 'step 2'
    for r in range(4): out.append(('xi = 0, rank f = %d' % r, xi + [F2[u] for u in keys] + [F1[u] for u in off] + [F1[u] - (1 if k < r else 0) for k, u in enumerate(dg)]))
    # step 3
    x1 = [f - (1 if k == 0 else 0) for k, f in enumerate([w(a1, q1)] + [w(a, b) for a in P for b in Q if (a, b) != (a1, q1)])]; zero = [G[u] for G in (F1, F2) for u in keys if q1 in u]; assert len(zero) == 6
    E, t = settle(V, V.eqs + eq + x1, zero); assert in_span(V, E, t), 'step 3'
    u, v, o = (q2, q2), (q3, q3), (q2, q3); x1 = x1 + zero
    out.append(('xi = 1, f2 = 0, f1 = 0', x1 + [F2[u], F2[v], F2[o], F1[u], F1[v], F1[o]])); out.append(('xi = 1, f2 = 0, f1 = diag(1, x)', x1 + [F2[u], F2[v], F2[o], F1[u] - 1, F1[o]]))
    for r in (1, 2): out.append(('xi = 1, rank f2 = %d' % r, x1 + [F2[u] - 1, F2[v] - (r - 1), F2[o], F1[u]]))
    return out

def index_rule(s, V):
    """Further equations from the index rule (Lemma 5 of the paper), for the two classes where the program uses it.
    3A1: W contains all doublets of the sl2, and Theta(W) = 0, so Theta vanishes on them (linear equations).
    A2 : W contains exactly two triplets, so the skew form on the six-dimensional multiplicity space of the triplets has rank 2: its 4x4 Pfaffians vanish."""
    h = np.diag(s.H)
    if s.type == '3A1':
        cas = s.H@s.H + 2*(s.E@s.F + s.F@s.E) - 3*np.eye(27, dtype=np.int64); D2 = np.array(e6.nullspace(cas.tolist(), 27)[0]); assert len(D2) == 12
        return [V.form(r) for r in rref(np.unique(np.einsum('kM,iMab->ikab', D2, s.X).reshape(s.n, -1).T, axis=0).tolist())[0]]
    if s.type == 'A2':
        w, _ = skew_form(s, V)
        return [w(a, b)*w(c, e) - w(a, c)*w(b, e) + w(a, e)*w(b, c) for a, b, c, e in itertools.combinations(range(6), 4)]
    return []

def lie3(s, V):
    """Class 2A1.  The centraliser is so(7) + C.  Returns the equations of the normal form of the three-form F, after two checks (see the paper, class 2A1):
    (a) with l = 1 the constraint makes the seven coordinates xi vanish;  (b) then it contains the 35 Jacobi identities of F and sum F^2 = const, const != 0."""
    n = s.n; roots = [k for k in range(len(s.cent)) if s.ctype[k] == 'r']; assert len(roots) == 18
    lead = [next(i for i, c in enumerate(s.lforms[0]) if c != 0)]
    # the charge is the element of the torus that commutes with all root vectors
    M = rref([[fmpq(x) for x in s.cw[k]] for k in roots])[0]; ch = e6.nullspace(M, len(s.W[0]))[0]; assert len(ch) == 1; charge = [sum(a*b for a, b in zip(ch[0], w)) for w in s.W]
    c0 = charge[lead[0]]; up = [i for i in range(n) if charge[i] == c0]; dn = [i for i in range(n) if charge[i] != c0]; assert len(up) == 43 and len(dn) == 21 and {charge[i] for i in dn} == {-2*c0}
    # irreducible parts 1 + 7 + 35 of the charge c0 part, from the action: 7 and 35 as cyclic modules of highest weight vectors
    h = np.random.default_rng(5).integers(1, 50, size=len(s.W[0])); posr = [k for k in roots if np.dot(h, s.cw[k]) > 0]; negr = [k for k in roots if k not in posr]
    A = [fmpq_mat(m) for m in s.act]; hw = e6.nullspace([r for k in posr for r in s.act[k]] + [[fmpq(int(i == j)) for j in range(n)] for i in dn], n)[0]; assert len(hw) == 3
    def cyclic(v):
        B = [fmpq_mat([[fmpq(x)] for x in v])]; W = [()]; todo = [0]; L = [[B[0][i, 0] for i in range(n)]]
        while todo:
            q = todo.pop(0)
            for k in negr:
                w = A[k]*B[q]; r = [w[i, 0] for i in range(n)]
                if any(x != 0 for x in r) and len(rref(L + [r])[0]) == len(L) + 1: L.append(r); B.append(w); W.append(W[q] + (k,)); todo.append(len(B) - 1)
        return L, W
    mods = sorted((cyclic(v) for v in hw), key=lambda q: len(q[0])); assert [len(q[0]) for q in mods] == [1, 7, 35]
    P = fmpq_mat([r for q in mods for r in q[0]] + [[fmpq(int(i == j)) for j in range(n)] for i in dn]).transpose().inv()          # coordinates with respect to 1 + 7 + 35 + 21
    coord = lambda a: V.form([P[a, i] for i in range(n)]); xi = [coord(a) for a in range(1, 8)]; F = [coord(a) for a in range(8, 43)]; lone = V.form(s.lforms[0]) - 1
    E = V.reduce([V.subst(f, lead[0], V.form(s.lforms[0]) - 1 - V.x[lead[0]]*s.lforms[0][lead[0]], V.one*s.lforms[0][lead[0]]) for f in V.eqs]); L = [f for f in E if f.total_degree() == 1]
    row = lambda f: [f.to_dict().get(tuple(int(i == j) for i in range(n)), fmpq(0)) for j in range(n)]
    Lr = [row(f) for f in L]; Xr = [row(f) for f in xi]; assert not any(f.to_dict().get((0,)*n, 0) for f in L) and len(rref(Lr)[0]) == len(rref(Lr + Xr)[0]), '(a)'
    # the vector representation of so(7): sl2-invariant vectors of the 27
    N = [np.array(v) for v in e6.nullspace(np.concatenate([s.E, s.F]).tolist(), 27)[0]]; assert len(N) == 8
    B8 = np.array(N).T; pin = [next(i for i in range(27) if B8[i, k] and not any(B8[i, q] for q in range(8) if q != k)) for k in range(8)]
    r8 = {k: [[fmpq(int((s.cent[k]@B8)[pin[i], j]), int(B8[pin[i], i])) for j in range(8)] for i in range(8)] for k in roots}; seven = [i for i in range(8) if any(r8[k][i][j] != 0 or r8[k][j][i] != 0 for k in roots for j in range(8))]; assert len(seven) == 7
    r7 = {k: [[r8[k][i][j] for j in seven] for i in seven] for k in roots}; tr = list(itertools.combinations(range(7), 3)); pos3 = {q: i for i, q in enumerate(tr)}
    def lower(k, v):                                                               # action on a three-form v = {triple: coefficient}
        o = collections.defaultdict(lambda: fmpq(0))
        for q, c in v.items():
            for a in range(3):
                for i in range(7):
                    y = r7[k][i][q[a]]
                    if y != 0:
                        t = list(q); t[a] = i
                        if len(set(t)) == 3: sg = 1 if sum(t[u] > t[w] for u in range(3) for w in range(u + 1, 3)) % 2 == 0 else -1; o[tuple(sorted(t))] += c*y*sg
        return {q: c for q, c in o.items() if c != 0}
    top = [v for v in e6.nullspace([[lower(k, {q: fmpq(1)}).get(t, fmpq(0)) for q in tr] for k in posr for t in tr], 35)[0]]; assert len(top) == 1; img = []
    for w in mods[2][1]:
        v = {q: fmpq(c) for q, c in zip(tr, top[0]) if c}
        for k in w: v = lower(k, v)
        img.append(v)
    f3 = {q: sum((F[a]*img[a][q] for a in range(35) if q in img[a]), V.zero) for q in tr}                                             # F as a three-form with components f3
    form = lambda *t: V.zero if len(set(t)) < 3 else f3[tuple(sorted(t))]*(1 if sum(t[u] > t[w] for u in range(3) for w in range(u + 1, 3)) % 2 == 0 else -1)
    # invariant metric of the seven
    g_ = e6.nullspace([[sum((r7[k][c][a] for c in (i,) if j == b), fmpq(0)) + (r7[k][j][b] if i == a else fmpq(0)) for i in range(7) for j in range(7)] for k in roots for a in range(7) for b in range(7)], 49)[0]; assert len(g_) == 1
    # g_ solves sum_c r[c][a] g[c][b] + r[c][b] g[a][c] = 0
    G = fmpq_mat([[fmpq(g_[0][7*i + j]) for j in range(7)] for i in range(7)]); Gi = G.inv()
    up1 = {}
    for a, b in itertools.combinations(range(7), 2):
        for e in range(7): up1[a, b, e] = sum((form(a, b, c)*G[c, e] for c in range(7) if G[c, e] != 0), V.zero)       # F^{ab}_e
    U1 = lambda a, b, e: V.zero if a == b else up1[a, b, e] if a < b else -up1[b, a, e]
    jac = [sum((U1(a, b, e)*form(e, c, q) + U1(b, c, e)*form(e, a, q) + U1(c, a, e)*form(e, b, q) for e in range(7)), V.zero) for a, b, c, q in itertools.combinations(range(7), 4)]
    sq = sum((U1(a, b, e)*sum((U1(a2, b2, e2)*G[a, a2]*G[b, b2]*Gi[e, e2] for a2 in range(7) for b2 in range(7) for e2 in range(7) if G[a, a2] != 0 and G[b, b2] != 0 and Gi[e, e2] != 0), V.zero) for a in range(7) for b in range(7) for e in range(7)), V.zero)
    # reduce modulo l = 1 and the linear equations, then compare with the span of the constraint
    def red(fs):
        st = [f for f in fs]
        for e in [None] + L:
            if e is None: st = [V.subst(f, lead[0], lone - V.x[lead[0]]*s.lforms[0][lead[0]], V.one*s.lforms[0][lead[0]]) for f in st]; continue
            v = max(i for i, k in enumerate(e.degrees()) if k)                     # the pivot of the reduced equation
            q = V.coeffs(e, v); st = [V.subst(f, v, q.get(0, V.zero), q[1]) for f in st]
        return st
    L = V.reduce(L); span = V.reduce([f for f in red(E) if not f.is_zero()]); base = len(span); J = [f for f in red(jac) if not f.is_zero()]; assert len(J) > 0 and len(V.reduce(span + J)) == base, '(b) Jacobi'
    S = red([sq])[0]      # S is not in the span, but S and 1 are dependent modulo the span: S = constant, not zero
    assert len(V.reduce(span + [S])) == base + 1 and len(V.reduce(span + [V.one])) == base + 1 and len(V.reduce(span + [S, V.one])) == base + 1, '(b) sum F^2'
    print('   2A1: xi = 0 follows from the linear equations; the constraint contains the Jacobi identity of F and fixes sum F^2 to a non-zero number (%.1f s)' % (time.time() - T0), flush=True)
    # normal form: the sl2 of a short root of so(7) annihilates F
    sq7 = {k: (fmpq_mat(r7[k])*fmpq_mat(r7[k])).rank() for k in roots}; short = next(k for k in roots if sq7[k] == 1); opp = next(k for k in roots if s.cw[k] == tuple(-x for x in s.cw[short]))
    vec = [fmpq_mat([[P[a, i] if 8 <= a < 43 else fmpq(0) for i in range(n)] for a in range(n)])]; back = fmpq_mat([r for q in mods for r in q[0]] + [[fmpq(int(i == j)) for j in range(n)] for i in dn]).transpose(); pr35 = back*vec[0]
    cond = []
    for k in (short, opp): Q = A[k]*pr35; cond += [[Q[i, j] for j in range(n)] for i in range(n)]
    cond = rref([r for r in cond if any(c != 0 for c in r)])[0]; assert len(cond) == 35 - 5
    return [('l = 1, F = a E3 + F\' on E4', [lone] + [V.form(r) for r in cond])]

CASES = {'2A1': 1, '3A1': 1, 'A2': 23, 'A2+A1': 3, 'A2+2A1': 2, '2A2': 2, '2A2+A1': 2, 'A3+A1': 1, 'A4': 1}      # number of normal forms (Table 1 of the paper; A2: 11 + 11 + 1)
def run(name, nodes=None, rule=True):
    s = Sector(nodes_of_type(name) if nodes is None else nodes)
    if s.type != name: print('CASE %s: node set %s has type %s: FAILED' % (name, s.nodes, s.type)); return False
    V = Solver(s); ok = True; print('CASE %s: nodes %s of type %s, dim U = %d, dim of the centraliser %d, %d equations, %d component(s) of l  (%.1f s)' % (name, s.nodes, s.type, s.n, len(s.cent), len(s.eqs), len(s.lforms), time.time() - T0), flush=True)
    extra = index_rule(s, V) if rule else []
    if extra: print('   with %d equations from the index rule' % len(extra), flush=True)
    cases = lie3(s, V) if name == '2A1' else normal_forms(s, V); hh = np.diag(s.H); want = (int((hh == 2).sum() - (hh == 4).sum()), CASES[name])      # multiplicity of the 3 in the 27, number of normal forms
    if (len(s.lforms), len(cases)) != want: print('   %d components of l and %d normal forms instead of %d and %d: FAILED' % ((len(s.lforms), len(cases)) + want)); return False
    for lab, eq in cases:
        V.count.clear(); V.failed = []; V.points = []; V.node(V.eqs + extra + eq, [], list(V.x), V.used(eq)); bad = V.count['FAILED']
        for c in V.points[:3]:                                                     # check on examples: full constraint, dim g0 = rank of tr_27 = 15
            Z, X = s.tensor(c); bad += bool(np.tensordot(Z, X, ([1], [0])).any()); L = X.reshape(27, 729); g = len(rref(np.unique(L, axis=1).tolist())[0]); k = len(rref(np.einsum('mab,nba->mn', X, X).tolist())[0]); bad += (g, k) != (15, 15)
        ok &= not bad; print('   %-46s %s  (%.1f s)%s' % (lab, ', '.join('%s %d' % (k, V.count[k]) for k in ('empty', 'torus', 'linear', 'sl4', 'FAILED') if V.count[k]), time.time() - T0, '   FAILED' if bad else ''), flush=True)
        for f in V.failed[:3]: print('      ', str(f)[:1500])
    return ok

if __name__ == '__main__':
    res = [run(k) for k in sys.argv[1:]]
    print('classes %s, %.1f s' % (' '.join(sys.argv[1:]), time.time() - T0)); print('RESULT ALL CHECKS PASSED' if res and all(res) else 'RESULT NOT PASSED',)
    sys.exit(0 if res and all(res) else 1)
