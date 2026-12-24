# Test of the arithmetic of both programs: results of operations on random elements against exact rational numbers.
# usage: arithmetic.py FILE    FILE = output of arithmetic.cpp. The distance (sum of |coefficients|, with everything that is cut) must be at most the printed bound.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Q
import numpy as np, second as s
IJ = [(i, j) for i in range(6) for j in range(8 - i)]; bad = num = 0; worst = {}
def times(a, b):
    o = {}
    for x, u in a.items():
        for y, v in b.items(): k = (x[0] + y[0], x[1] + y[1]); o[k] = o.get(k, 0) + u * v
    return o
def comb(*t):
    o = {}
    for x, a in t:
        for k, v in a.items(): o[k] = o.get(k, 0) + x * v
    return o
def dist(a, b): d = comb((1, a), (-1, b)); return sum(abs(v) for v in d.values())
def judge(name, exact, got, r, want=True):
    global bad, num
    d = dist(exact, got); ok = d <= Q(float(r)); num += 1
    if want: worst[name] = max(worst.get(name, 0.0), float(d / Q(float(r))))
    if ok != want: bad += 1; print('WRONG', name, float(d), float(r))
def allops(tag, A, op):                    # A: exact a, b, d; op: name -> (value, bound)
    a, b, d = A; one = {(0, 0): Q(1)}
    judge(tag + ' a*b', times(a, b), *op['a*b']); judge(tag + ' sum', comb((1, times(a, b)), (1, times(b, d)), (-5, d)), *op['a*b+b*d-5d']); judge(tag + ' a+b', comb((1, a), (1, b)), *op['a+b']); judge(tag + ' a-b', comb((1, a), (-1, b)), *op['a-b'])
    judge(tag + ' 3b', comb((3, b)), *op['3b']); judge(tag + ' b/7', comb((Q(1, 7), b)), *op['b/7'])
    if op['1/a'][0] != one:                # |1/a - p| <= r is tested in the form |1 - a p| <= r (|a| - r'), without division: |1-ap| <= |a| r must hold
        p, r = op['1/a']; judge(tag + ' 1/a', comb((1, one), (-1, times(a, p))), {}, float(r) * float(sum(abs(v) for v in a.values())) * (1 + 1e-9))
def read(line): w = line.split(); v = [float.fromhex(x) for x in w[2:]]; return w[0], ({k: Q(v[2 * n]) + Q(v[2 * n + 1]) for n, k in enumerate(IJ)}, float.fromhex(w[1])), v
rows = [read(x) for x in open(sys.argv[1]) if x.strip()]; sets = [rows[i:i + 10] for i in range(0, len(rows), 10)]
def elem(v): c = np.array([v[::2]]); e = np.array([[v[2 * n + 1] for n in s.LO]]); return s.El(c, np.zeros(1), None, e)
def val(e): return {k: Q(float(e.c[0, n])) + (Q(float(e.e[0, s.LO.index(n)])) if n in s.LO else 0) for n, k in enumerate(IJ)}, e.r[0]
assert list(s.IJ) == IJ
for S in sets:
    op = {n: x for n, x, _ in S}; A = [op[k][0] for k in 'abd']; none = op['1/a'][1] == 0          # no inverse was computed for this set
    if none: op['1/a'] = ({(0, 0): Q(1)}, 0.0)
    allops('first ', A, op)
    a, b, d = [elem(v) for n, _, v in S if n in 'abd']; X, Y = s.Ser(1), s.Ser(1, True); X.put(0, a); X.put(1, b); X.put(2, d); Y.put(2, b); Y.put(1, d); Y.put(0, s.const(-5.0, 1))
    o2 = {'a*b': s.mul(a, b), 'a*b+b*d-5d': s.con(X, Y, 2), 'a+b': s.lin((1.0, a), (1.0, b)), 'a-b': s.lin((1.0, a), (-1.0, b)), '3b': s.lin((3.0, b)), 'b/7': s.lin((1.0, b), div=7), '1/a': None if none else s.inv(a)}
    o2 = {k: val(x) if x is not None else ({(0, 0): Q(1)}, 0.0) for k, x in o2.items()}
    allops('second', A, o2)
    if max(abs(float(v)) for k, v in A[1].items() if sum(k) > 2) < 1e-10:       # low parts left out: must be recognized as wrong
        for t, o in (('first ', op), ('second', o2)):
            p, r = o['a*b']; judge(t + ' without the low parts', times(A[0], A[1]), {k: Q(float(v)) for k, v in p.items()}, r, False)
for k in sorted(worst): print('  %-12s largest distance / bound %.3g' % (k, worst[k]))
print('RESULT arithmetic %s (%d comparisons, %d wrong)' % ('OPEN' if bad or num < 200 else 'PASSED', num, bad)); sys.exit(1 if bad or num < 200 else 0)
