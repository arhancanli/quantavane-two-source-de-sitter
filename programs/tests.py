"""Exact controls for both solvers; ends with RESULT line, exit code 1 on failure"""
from gen import *
import fivefold as ff
from compare import q_b
from solver_b import SurfB
ok = True; t0 = time.time()
def line(name, val, exact, tol):
    global ok; good = abs(val - exact) < tol; ok &= good; print("%s %-44s %.7f exact %.7f diff %.1e (allowed %.0e)" % ("ok  " if good else "BAD ", name, val, exact, val - exact, tol), flush=True)
circ = lambda u: (np.cos(2 * np.pi * u), np.sin(2 * np.pi * u), 0 * u)
def cone(R): return lambda u: (R(2 * np.pi * u) * np.cos(2 * np.pi * u), R(2 * np.pi * u) * np.sin(2 * np.pi * u), R(2 * np.pi * u))
m, s, t = region([(circ, (False, False))], (0.3, 0.1, 0), 2, 0.4, 4, n=4, psmin=0.1); line("A circle", area(m, solve(m, s, t)[0], (0.3, 0.1, 0), [], [None])[0], -2 * np.pi, 1e-7)
f = cone(lambda p: 1 + 0.25 * np.cos(3 * p)); m, s, t = region([(f, (False, False))], (0.1, 0, 1), 2, 0.4, 5, n=10, psmin=0.05); line("A cut of the light cone, slope 0.75", area(m, solve(m, s, t)[0], (0.1, 0, 1), [], [None])[0], -2 * np.pi, 2e-5)
def kink(j):
    def g(u): a = 2 * np.pi * (j + u) / 3; r = 1 + 0.5 * u * (1 - u); return r * np.cos(a), r * np.sin(a), r
    return g
m, s, t = region([(kink(j), (True, True)) for j in range(3)], (0.1, 0, 1), 7, 0.4, 4, n=2); line("A cut of the light cone with kinks", area(m, solve(m, s, t)[0], (0.1, 0, 1), [], [None])[0], -2 * np.pi, 2e-5)
Z = lambda l: 0 * l
g, _ = Gp(Z, Z, p0=(0, 0.45), deltas=(0.0125,)); line("A G'(pi), static half disc", g[0], -0.736290, 2e-4)
ff.set_parties(5)
for eps, n, tol in ((4e-3, 40, 2e-2), (2e-3, 60, 1e-2)):
    u = np.arange(2 * n) / (2 * n); c = np.array(cone(lambda p: 1 + 0.25 * np.cos(3 * p))(u)); b = SurfB(c, (0.1, 0, 1.0), eps, 10); r = b.solve(); line("B cut of the light cone, eps %.0e" % eps, b.area([], [None])[0] if r else np.nan, -2 * np.pi, tol)
print("time %.1f" % (time.time() - t0)); print("RESULT ALL CONTROLS PASSED" if ok else "RESULT FAILED"); sys.exit(0 if ok else 1)
