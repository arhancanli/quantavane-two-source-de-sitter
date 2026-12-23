"""Which sl2 subalgebras can occur (Lemma 8 of the paper).  Integers only.
Part 1.  All 3^6 labelled diagrams of E6 with labels 0, 1, 2.  By Dynkin and Kostant every sl2 in E6 has such a diagram, and the diagram determines it up to
         conjugation.  A diagram survives if the dimensions of the eigenspaces of H on the 27 and on E6 are those of an sl2 module, if the 27 contains a 3,
         and if the index rule of Lemma 7 can be satisfied: 27 = 3 + R + W + trivial, W symplectic, index W = 2j, index R = 4j - 4 (6j = index of the 27).
Part 2.  The diagrams of the principal sl2 of all 63 Levi subalgebras given by subsets of the simple roots.  The survivors of part 1 are exactly nine of them.
Part 3.  Simple Lie algebras s of rank > 1 with ad(s) in the 27: the index rule leaves j = 2 for sl3, so5, sl4 and nothing else."""
import collections, itertools
import numpy as np
import e6
C = e6.CARTAN; ind = lambda n: n*(n*n - 1)//6                                      # index of the n-dimensional irreducible module of sl2 (doublet = 1)
adj3 = np.rint(3*np.linalg.inv(C)).astype(int); assert (adj3@C == 3*np.eye(6)).all()
lam = np.array([np.diag(h) for h in e6.HS]).T                                      # weights of the 27: values of the simple coroots
wt3 = lam@adj3                                                                     # 3 x coefficients in simple roots;  H with labels a: eigenvalue wt3.a/3
R = []                                                                             # roots as coefficients in simple roots
for r, t in e6.ROOT.items():
    a, b = np.argwhere(t)[0]; v = (lam[a] - lam[b])@adj3; assert (v % 3 == 0).all(); R.append(v//3)
R = np.array(R); assert all((v >= 0).all() or (v <= 0).all() for v in R)

def module(ev):
    c = collections.Counter(ev); p = {}
    if any(c[k] != c[-k] for k in list(c)): return None
    for k in range(max(c) + 1):
        m = c[k] - c[k + 2]
        if m < 0: return None
        if m: p[k + 1] = m
    return p

def index_rule(p, j):
    """All symplectic W in 27 - 3 with index 2j; the rest R then has index 6j - 4 - 2j = 4j - 4 automatically."""
    r = dict(p); r[3] -= 1; ns = [n for n in sorted(r) if n > 1 and r[n] > 0]; out = []
    for w in itertools.product(*[range(0, r[n] + 1, 1 if n % 2 == 0 else 2) for n in ns]):     # an odd (orthogonal) module occurs an even number of times in W
        if sum(ind(n)*m for n, m in zip(ns, w)) == 2*j: out.append({n: m for n, m in zip(ns, w) if m})
    return out

surv = {}; cand = 0; with3 = 0
for a in itertools.product(range(3), repeat=6):
    if not any(a): continue
    v = wt3@np.array(a)
    if (v % 3).any(): continue
    p = module((v//3).tolist()); q = module((R@np.array(a)).tolist() + [0]*6)
    if not p or not q: continue
    cand += 1; tot = sum(ind(n)*m for n, m in p.items()); assert tot % 6 == 0; j = tot//6
    if 3 not in p: continue
    with3 += 1; sol = index_rule(p, j)
    if sol: surv[a] = (j, p, sol)
print('labelled diagrams that pass the dimension test: %d; with a 3 in the 27: %d; and with the index rule: %d' % (cand, with3, len(surv)))

levi = collections.defaultdict(set)
for k in range(1, 7):
    for nodes in itertools.combinations(range(6), k):
        H = e6.principal_sl2(list(nodes))[2]; h = np.array([int(np.trace(H@x))//6 for x in e6.HS])        # values of the simple roots on H
        while (h < 0).any():                                                       # to the dominant chamber
            i = int(np.nonzero(h < 0)[0][0]); h = h - h[i]*C[:, i]
        levi[tuple(int(x) for x in h)].add(e6.dynkin_type(nodes))
assert all(len(v) == 1 for v in levi.values())
print('principal sl2 of Levi subalgebras: %d diagrams, one for each type: %s' % (len(levi), ', '.join(sorted(next(iter(v)) for v in levi.values()))))
print('%-8s %-4s %-28s %-34s %s' % ('class', 'j', '27 = sum of n^multiplicity', 'possible W', 'labels'))
names = {}
for a, (j, p, sol) in sorted(surv.items(), key=lambda t: t[1][0]):
    names[a] = next(iter(levi[a])) if a in levi else 'NOT A LEVI TYPE'
    f = lambda q: ' '.join('%d^%d' % (n, m) for n, m in sorted(q.items(), reverse=True)); print('%-8s %-4d %-28s %-34s %s' % (names[a], j, f(p), ' or '.join(map(f, sol)), ''.join(map(str, a))))
nine = {'2A1': 2, '3A1': 3, 'A2': 4, 'A2+A1': 5, 'A2+2A1': 6, '2A2': 8, '2A2+A1': 9, 'A3+A1': 11, 'A4': 20}
ok = {names[a]: v[0] for a, v in surv.items()} == nine; print('the survivors are the nine classes of the paper:', ok)
out3 = [next(iter(v)) for a, v in levi.items() if a not in surv]; print('Levi types that are excluded:', ', '.join(sorted(out3)))

# part 3: (dimension, index, kind) of the irreducible modules with dimension <= 24, one from each pair (R, dual R); kind o = orthogonal, s = symplectic, c = complex
simple = {'sl3': (8, 6, [(3, 1, 'c'), (6, 5, 'c'), (8, 6, 'o'), (10, 15, 'c'), (15, 20, 'c'), (15, 35, 'c')]),   # sl3 dims <= 19
          'so5': (10, 6, [(4, 1, 's'), (5, 2, 'o'), (10, 6, 'o'), (14, 14, 'o'), (16, 12, 's')]), 'g2': (14, 8, [(7, 2, 'o')]),
          'sl4': (15, 8, [(4, 1, 'c'), (6, 2, 'o'), (10, 6, 'c')]), 'so7': (21, 10, []), 'sp6': (21, 8, [(6, 1, 's')]), 'sl5': (24, 10, [])}
good = {}
for s, (dim, ia, irr) in simple.items():
    room = 27 - dim; res = set()
    Wb = [(2*D, 2*I) if k in 'oc' else (D, I) for D, I, k in irr]; Rb = [(D, I) for D, I, k in irr]
    def sums(blocks, left):
        S = {(0, 0)}; todo = [(0, 0)]
        while todo:
            x = todo.pop()
            for b in blocks:
                y = (x[0] + b[0], x[1] + b[1])
                if y[0] <= left and y not in S: S.add(y); todo.append(y)
        return S
    for dw, iw in sums(Wb, room):
        for dr, ir in sums(Rb, room - dw):
            if iw % 2 == 0 and iw > 0 and ir == 2*iw - ia: res.add(iw//2)
    good[s] = sorted(res)
print('simple algebras of rank > 1 and the values of j that the index rule allows:', good); ok2 = good == {'sl3': [2], 'so5': [2], 'sl4': [2], 'g2': [], 'so7': [], 'sp6': [], 'sl5': []}
print('RESULT ALL CHECKS PASSED' if ok and ok2 else 'RESULT NOT PASSED'); raise SystemExit(0 if ok and ok2 else 1)
