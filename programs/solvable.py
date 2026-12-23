"""Exact checks for solvable gauge algebras (Proposition 8 of the paper).  usage: solvable.py [singular] [rank2] [rank3] [control]
Coordinate covectors e^k of the 27 are singular.  For a set F of covectors L_F = {Theta in the 351 : g(X[x] y) = 0 for all g in F, all x, y}.
singular : F = coordinate singular subspaces of dimension 1, 2, 3.  V_F = 5 sum_{k in F} tr X[k]^2 + sum_M |X[M]|^2 is positive semidefinite on L_F (exact LDL^t);
           all weights of L_F under the grading element H_F have one sign, and so have all levels of the matrices X[M]  (no cross terms).
rank2    : for the covector g = e^a + e^b, d_{ab.} not 0, every X[v], v = e_a + e_b, with Theta in L_g is nilpotent.   rank3 : L_g = 0 for g of rank 3.
control  : the potential itself, F = all 27 covectors on the whole 351, is NOT positive semidefinite."""
import collections, itertools, sys, time
import numpy as np
from flint import fmpq
import e6
from e6 import d, WT, X_of, nullspace, rref, rank_mod
T0 = time.time(); part = sys.argv[1:] or ['singular', 'rank2', 'rank3', 'control']; ok = []
def say(t, c): ok.append(bool(c)); print('%s: %s  (%.1f s)' % (t, 'yes' if c else 'FAILED', time.time() - T0), flush=True)
PAIRS = list(itertools.combinations(range(27), 2)); XB = []
for a, b in PAIRS: Z = np.zeros((27, 27), np.int64); Z[a, b] = 1; Z[b, a] = -1; XB.append(X_of(Z))
XB = np.array(XB)                                                                  # XB[i, M, P, N] = X[M]^P_N of the i-th basis tensor
bl = collections.defaultdict(list)
for i, (a, b) in enumerate(PAIRS): bl[tuple(WT[:, a] + WT[:, b])].append(i)

def subspace(F):
    out, W = [], []
    for w, idx in bl.items():
        M = np.unique(np.array([XB[i][:, F, :].ravel() for i in idx]).T, axis=0)
        for v in nullspace(M.tolist(), len(idx))[0] if len(F) else np.eye(len(idx), dtype=int).tolist(): out.append(sum(x*XB[i] for x, i in zip(v, idx))); W.append((v, idx, w))
    return np.array(out), W

def ldl(M):
    """(positive pivots, zeros) if the symmetric integer matrix M is positive semidefinite, else None."""
    A = [[fmpq(int(x)) for x in r] for r in M]; act = list(range(len(A))); pos = 0
    while act:
        i = next((k for k in act if A[k][k] != 0), None)
        if i is None: return (pos, len(act)) if all(A[a][b] == 0 for a in act for b in act) else None
        if A[i][i] < 0: return None
        pos += 1; act.remove(i)
        for a in act:
            if A[a][i] != 0:
                q = A[a][i]/A[i][i]
                for b in act: A[a][b] -= q*A[i][b]
    return pos, 0

def form(L, F):
    n = len(L); f = L.reshape(n, -1).astype(float); G = np.rint(f@f.T).astype(np.int64)
    for k in F: G += 5*np.rint(L[:, k].reshape(n, -1).astype(float)@L[:, k].transpose(0, 2, 1).reshape(n, -1).astype(float).T).astype(np.int64)
    assert (G == G.T).all(); return G

def blocks(G):
    left = set(range(len(G))); out = []
    while left:
        c = [left.pop()]
        for i in c: new = [j for j in np.nonzero(G[i])[0].tolist() if j in left]; c += new; left -= set(new)
        out.append(sorted(c))
    return out

F3 = next(list(t) for t in itertools.combinations(range(27), 3) if not d[t[0], t[1]].any() and not d[t[0], t[2]].any() and not d[t[1], t[2]].any())
if 'singular' in part:
    for f, dim in ((1, 189), (2, 113), (3, 72)):
        F = F3[:f]; L, W = subspace(F); G = form(L, F); r = [ldl(G[np.ix_(c, c)]) for c in blocks(G)]; h = sum(WT[k] for k in F)      # H_F = sum of the Cartan elements dual to the weights of F
        fw = {int(h[k]) for k in F}; lw = collections.Counter(int(h[PAIRS[w[1][0]][0]] + h[PAIRS[w[1][0]][1]]) for w in W); _, _, P, N = np.nonzero(L); lev = sorted({int(x) for x in np.unique(h[P] - h[N])})
        say('f = %d: dim L_F = %d, V_F positive semidefinite, %d zero directions' % (f, len(L), sum(x[1] for x in r if x)), len(L) == dim and all(x is not None for x in r))
        say('       one value %s of H_F on F; weights of L_F %s and levels of X %s of one sign' % (sorted(fw), sorted(lw), lev), len(fw) == 1 and (max(lw) < 0 or min(lw) > 0) and (lev[0] >= 0 or lev[-1] <= 0))
a, b = next((a, b) for a, b in PAIRS if d[a, b].any()); c = int(np.nonzero(d[a, b])[0][0])
if 'rank2' in part:
    rows = np.unique((XB[:, :, a, :] + XB[:, :, b, :]).reshape(351, -1).T, axis=0); vs = nullspace(rows.tolist(), 351)[0]; Xv = np.tensordot(np.array(vs), XB[:, a] + XB[:, b], 1)
    lv = np.array([4 if k == c else -2 if d[c, k].any() else 1 for k in range(27)]); assert collections.Counter(lv.tolist()) == {4: 1, -2: 10, 1: 16}; _, P, N = np.nonzero(Xv); lev = sorted({int(x) for x in lv[P] - lv[N]})
    say('rank 2: dim L_g = %d over Q; the matrices X[v] have only levels %s in the grading 1 + 10 + 16, so they are nilpotent' % (len(vs), lev), len(vs) == 100 and (lev[0] > 0 or lev[-1] < 0))
if 'rank3' in part:
    g = np.zeros(27, np.int64); g[a] = 1; g[b] = 2; g[c] = 3; M = np.einsum('imkn,k->imn', XB, g).reshape(351, -1)@np.random.default_rng(5).integers(-3, 4, size=(729, 380)); r = rank_mod(M); say('rank 3: the conditions have rank %d = 351, so L_g = 0' % r, r == 351)
if 'control' in part:
    L, W = subspace([]); G = form(L, range(27)); r = [ldl(G[np.ix_(c_, c_)]) for c_ in blocks(G)]; say('control: the potential itself (F = all covectors, whole 351) is not positive semidefinite', len(L) == 351 and any(x is None for x in r))
print('RESULT ALL CHECKS PASSED' if ok and all(ok) else 'RESULT NOT PASSED'); raise SystemExit(0 if ok and all(ok) else 1)
