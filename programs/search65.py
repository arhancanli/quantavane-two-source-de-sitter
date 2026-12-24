"""search65.py SEED HOURS VMAX M    least margin over twisted AND time-dependent edges.
margin = E(s)/(2s), s = pi/M (cyclic inequality for M equal wedges; M = 0: M -> infinity, 1 + G'(pi)).  Below 0 = violation.
Search: fluxes at the middle of (0,s) (two surfaces, coarse grid).  Best point of each run: fluxes at three nodes on two finer grids, then the difference of areas (second way).
A = (1-l)(a1+a2 l+a3 l^2+a4 l^3), T' = tanh(w), |w| <= VMAX, |A| <= 5.  For the best point of each run: two finer grids, the second way, and condition (Z) for the angle pi.  Exit code 1 if no converged value was found."""
from two_ways import *
from cma import cma
from nodal65 import count, text, fails
import os
SC = np.array([3, 3, 3, 3, 1, 1, 1, 1.0]); LL = np.linspace(0, 1, 201)
def fam(y): return family(y[4:], y[:4])
def margin(y, M, L, k, n, npsi, step0, ng=1):
    if M == 0: S = surface(np.pi, fam(y), L=L, k=k, n=n, npsi=npsi, step0=step0); f, sp = flux(S) if S else (np.nan, 1); return 1 + f if sp < 0.03 else np.nan
    e, d = way2(np.pi / M, fam(y), L, k, n, npsi, z0=(0.01,), ng=ng, step0=step0); return e / (2 * np.pi / M) if d < 0.05 else np.nan
if __name__ == "__main__":
    seed, hours, vmax, M = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); Tend = time.time() + 3600 * hours; os.makedirs("out", exist_ok=True); fn = "out/s_%d_%g_%d.txt" % (M, vmax, seed); cnt = [0, 0]
    old = [l for l in open(fn) if l.startswith("RUN")] if os.path.exists(fn) else []; run = len(old); best = min([float(l.split("least")[1].split()[0]) for l in old if " OK " in l] + [np.inf]); zf = sum("Z-FAILS" in l for l in old); out = open(fn, "a")
    def feasible(x):
        y = SC * x; b = bends(y[4:]); A = (1 - LL) * np.polynomial.polynomial.polyval(LL, y[:4]); return abs(A).max() < 5 and (b is None or b.wmax < vmax)
    def value(x, *G):
        try:
            with np.errstate(all="ignore"): v = margin(SC * x, M, *(G or (4, 3, 2, 1, 1.0)))
        except (np.linalg.LinAlgError, ValueError, TypeError, IndexError): v = np.nan
        cnt[0] += 1; cnt[1] += not np.isfinite(v); return v if np.isfinite(v) else np.inf
    while time.time() < Tend - 60:
        rng = np.random.default_rng([seed, run, M]); x0 = np.full(8, 99.0)
        while not feasible(x0): x0 = rng.standard_normal(8) * rng.choice([0.3, 0.7, 1.2, 2.0])
        f, x = cma(value, x0, 0.3, Tend, rng, maxgen=30, feasible=feasible)
        if not np.isfinite(f): run += 1; continue
        g = [value(x, 5, 4, 2, 1, 0.5, 3), value(x, 6, 4, 3, 2, 0.5, 3)]; z = "Z not computed"; w = np.nan
        try:
            with np.errstate(all="ignore"):
                SS = [surface(np.pi, fam(SC * x), L=L, k=5, n=2, npsi=2, step0=0.35) for L in (5, 6)]      # (Z) counts as failed only if both meshes say so: a coarse mesh alone reports noise
                if all(SS): c = [count(S) for S in SS]; z = " | ".join(map(text, c)); bad = all(map(fails, c)); z += " Z-FAILS" if bad else ""; zf += bad
                if M: w = way1(np.pi / M, fam(SC * x), 6, 4, 3, 2)[0] / (2 * np.pi / M)
        except Exception as e: z = "Z " + repr(e)[:60]
        good = np.isfinite(g).all() and abs(g[0] - g[1]) < 1e-2; print("RUN", run, "coarse %.5f finer %.5f %.5f second way %.5f least %.5f" % (f, *g, w, max(g)), "OK" if good else "NOT-CONVERGED", "evals", cnt, [round(float(y), 5) for y in SC * x], z, "VIOLATION CANDIDATE" if good and max(g) < 0 else "", file=out, flush=True)
        if good: best = min(best, max(g))
        run += 1
    print("RESULT search M %d vmax %g seed %d runs %d evals %s least converged margin %.6f, profiles where (Z) fails for both null parts %d" % (M, vmax, seed, run, cnt, best, zf), file=out, flush=True); print(open(fn).read()[-1500:]); sys.exit(0 if np.isfinite(best) else 1)
