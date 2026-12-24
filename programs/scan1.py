"""one-parameter scans, to see which way Q goes"""
from fivefold import *
t0 = time.time(); D = (0.05, 0.025)
for m in (3, 5, 7, 9):
    set_parties(m); r = evaluate({}, L=6, k=4, deltas=D); show({}, r, "m=%d static" % m)
set_parties(5)
base = evaluate({}, L=5, k=3, n=2, deltas=D, more=True); show({}, base, "static, coarse")
for par in ({"e0": 0.6}, {"e0": 0.9}, {"e1": 0.6}, {"e1": 0.9}, {"e2": 0.6}, {"m0": 0.15}, {"m0": 0.25}, {"m1": 0.15}, {"m1": 0.3}, {"m0": 0.2, "e0": 0.6}, {"m0": 0.2, "e0": -0.6}, {"k0": 0.4}, {"k0": -0.4}, {"k0": 0.7}, {"k0": -0.7},
            {"a1": 0.5}, {"a1": 1.0}, {"a1": 1.0, "e0": 0.6}, {"a1": 1.0, "e1": 0.6}, {"k1": 0.4}, {"m1": 0.2, "e0": 0.6}, {"m1": 0.2, "e1": 0.6}, {"a1": 1.0, "m1": 0.2}, {"a1": 1.0, "m1": -0.2}):
    r = evaluate(par, L=5, k=3, n=2, deltas=D, more=True); show(par, r)
print("time %.1f" % (time.time() - t0))
