"""The potential.  V = 5 sum_M tr X[M]^2 + sum_M |X[M]|^2 (up to a positive factor) is compared with the known potential of the SO(p,q) and CSO(p,q,r)
theories on the diagonal scalars of SL(6)/SO(6), V = const (2 tr Y^2 - (tr Y)^2), const > 0, where Y is the symmetric 6x6 matrix that defines the theory.
This fixes the coefficient 5.  Integers only.  Control: with 4 or 6 instead of 5 the comparison fails."""
import itertools
import numpy as np
from second_solver import X_of, ib
def parts(y):
    Z = np.zeros((27, 27), np.int64)
    for i in range(6): Z[ib(i, 0), ib(i, 1)] = y[i]; Z[ib(i, 1), ib(i, 0)] = -y[i]
    x = X_of(Z); assert not np.tensordot(Z, x, ([1], [0])).any(); return int(np.einsum('mnp,mpn->', x, x)), int((x*x).sum())
ys = [y for y in itertools.product((-1, 0, 1, 2), repeat=6) if list(y) == sorted(y)] + [(1, 1, 1, 1, 1, 3), (1, 2, 3, 4, 5, 6), (-3, -1, 0, 2, 5, 7)]; data = [(parts(y), 2*sum(a*a for a in y) - sum(y)**2) for y in ys]
def fits(c):
    v = [(c*a + b, w) for (a, b), w in data]; k = next((x, w) for x, w in v if w); return k[0]*k[1] > 0 and all(x*k[1] == k[0]*w for x, w in v)
ok = fits(5) and not fits(4) and not fits(6); print('%d matrices Y; coefficient 5 reproduces 2 tr Y^2 - (tr Y)^2: %s; controls with 4 and 6 fail: %s' % (len(ys), fits(5), not fits(4) and not fits(6)))
print('V at Y = 1 (anti-de Sitter point of SO(6)): %d;  at Y = (1,1,1,-1,-1,-1) (de Sitter point of SO(3,3)): %d' % tuple(5*a + b for a, b in map(parts, ((1,)*6, (1, 1, 1, -1, -1, -1))))); print('RESULT ALL CHECKS PASSED' if ok else 'RESULT NOT PASSED'); raise SystemExit(0 if ok else 1)
