"""Exact checks of the general facts used in sections 2 and 3 of the paper.
(a) proj18/18 is the orthogonal projection on a Lie algebra of dimension 78 that preserves the cubic form;   (b) X[M] lies in e6 and
X[v] = -(3/2) P(x -> X[x] v) for all 351 basis tensors and all 27 vectors (Lemma 3);   (c) tr h^4 = (tr h^2)^2/12 on the Cartan subalgebra;
(d) an sl(4) point: constraint, dim g0 = rank tr_27 = 15, I6 not zero, and the constraint variety has dimension 61 = dim E6/(SL4 x SL2) + 1 there."""
import itertools, time
import numpy as np
from flint import fmpq_mpoly_ctx, Ordering
import e6, classes_complete as cc
from e6 import d, rank_mod, X_of, proj18, in_e6
T0 = time.time(); ok = []
def say(t, c): ok.append(bool(c)); print('%s: %s  (%.1f s)' % (t, 'yes' if c else 'FAILED', time.time() - T0), flush=True)
B = np.eye(729, dtype=np.int64).reshape(729, 27, 27); PR = np.array([proj18(b) for b in B]).reshape(729, 729)
say('(a) projection: P^2 = P, P symmetric, trace P = 78', (PR@PR == 18*PR).all() and (PR == PR.T).all() and np.trace(PR) == 18*78)
rng = np.random.default_rng(1); say('    the image preserves the cubic form', all(in_e6(proj18(b)) for b in B[::7]) and all(in_e6(proj18(rng.integers(-9, 9, size=(27, 27)))) for _ in range(20)))
Zs = []
for a, b in itertools.combinations(range(27), 2): Z = np.zeros((27, 27), np.int64); Z[a, b] = 1; Z[b, a] = -1; Zs.append(Z)
Zs = np.array(Zs); X = np.array([X_of(Z) for Z in Zs]); f = X.reshape(-1, 729).astype(float)            # X[i, M, P, N]
say('(b) X[M] lies in e6 for all 351 x 27 cases', (np.rint(f@PR.astype(float)) == 18*X.reshape(-1, 729)).all())
R = X.transpose(0, 3, 2, 1).reshape(-1, 729).astype(float)                                                # R_v[P, x] = X[x]^P_v
say('    18 P(R_v) = -12 X[v] for all 351 x 27 cases', (np.rint(R@PR.astype(float)) == -12*X.reshape(-1, 729)).all())
ctx = fmpq_mpoly_ctx.get(['h%d' % i for i in range(6)], Ordering.degrevlex); h = ctx.gens(); lam = np.array([np.diag(x) for x in e6.HS]); ev = [sum(h[i]*int(lam[i, a]) for i in range(6)) for a in range(27)]
say('(c) 12 tr h^4 = (tr h^2)^2', 12*sum(x**4 for x in ev) == sum(x**2 for x in ev)**2)
# the class A4 as in classes_complete.run: the normal form sets one coordinate to 1, so its weight is the first entry of the list of used weights
s = e6.Sector(e6.nodes_of_type('A4')); V = cc.Solver(s); eq = cc.normal_forms(s, V)[0][1]; V.node(V.eqs + eq, [], list(V.x), V.used(eq)); Z0, X0 = s.tensor(V.points[0]); K = np.einsum('mab,nba->mn', X0, X0)
say('(d) constraint, dim g0 = 15, rank of tr_27 = 15', not np.tensordot(Z0, X0, ([1], [0])).any() and len(e6.rref(np.unique(X0.reshape(27, 729), axis=1).tolist())[0]) == 15 and len(e6.rref(K.tolist())[0]) == 15)
dK = np.einsum('ae,bf,abc->efc', K, K, d); I6 = int((np.einsum('efc,cg->efg', dK, K)*d).sum()); say('    I6 = %d is not zero' % I6, I6 != 0)
p1 = rng.integers(-4, 5, size=(729, 40)); p2 = rng.integers(-4, 5, size=(1080, 340)); X0p = X0.reshape(27, 729)@p1; Xp = (X.reshape(-1, 729)@p1).reshape(351, 27, 40)
L = (np.einsum('mn,ina->ima', Z0, Xp) + np.einsum('imn,na->ima', Zs, X0p)).reshape(351, -1)@p2; r = rank_mod(L)
O = np.array([(t@Z0 + Z0@t.T)[np.triu_indices(27, 1)] for t in list(e6.ROOT.values()) + e6.HS] + [Z0[np.triu_indices(27, 1)]]); r2 = rank_mod(O)
say('    linearised constraint has rank >= %d, so its kernel has dimension <= %d; orbit and scaling give >= %d' % (r, 351 - r, r2), r == 290 and r2 == 61)
print('RESULT ALL CHECKS PASSED' if all(ok) else 'RESULT NOT PASSED'); raise SystemExit(0 if all(ok) else 1)
