"""search_g.py SEED HOURS VMAX TWIST(0|1) [quick]     least G'(pi) over edges  dT/dl = tanh(v(l) + v0),  v = cosine series, |v| <= VMAX (tanh 3 = 0.995),
azimuth A(l) = (1-l)(a1 + a2 l + a3 l^2).  Criterion: G'(pi) < -1 refutes the cyclic law for all large m.  Resumable: out/g_*.txt"""
from gen import *
from search import cma
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
import os, json
X = np.linspace(0, 1, 4001)
def profile(v):
    w = sum(c * np.cos((j + 1) * np.pi * X) for j, c in enumerate(v)); f = lambda s: np.tanh(w + s).mean() - 0.5 * (np.tanh(w[0] + s) + np.tanh(w[-1] + s)) / len(X)
    s = brentq(f, -abs(w).max() - 1, abs(w).max() + 1, xtol=1e-14); I = CubicSpline(X, np.tanh(w + s)).antiderivative(); e = I(1.0)
    return (lambda l: I(l) - e * l), abs(w + s).max()
def twist(a): return lambda l: (1 - l) * sum(c * l ** j for j, c in enumerate(a))
if __name__ == "__main__":
    seed, hours, vmax, tw = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); quick = "quick" in sys.argv
    T0 = time.time(); Tend = T0 + 3600 * hours; os.makedirs("out", exist_ok=True); fn = "out/g_%g_%d_%d.txt" % (vmax, tw, seed)
    done = sum(1 for l in open(fn) if l.startswith("RUN")) if os.path.exists(fn) else 0; out = open(fn, "a"); cnt = [0, 0]; nv = 5; n = nv + 3 * tw
    sc = np.array([1.0] * nv + [1.0, 1.0, 1.0][:3 * tw])
    def feasible(x): return profile(x[:nv])[1] < vmax and (abs(x[nv:]) < 8).all()
    def fun(x, L=5, k=3, nn=2, deltas=(0.05,), more=False):
        try: r = Gp(twist(x[nv:]) if tw else (lambda l: 0 * l), profile(x[:nv])[0], L=L, k=k, n=nn, deltas=deltas, p0=None if tw else (0, 0.45))
        except (np.linalg.LinAlgError, ValueError): r = None, "error"
        cnt[0] += 1; cnt[1] += r[0] is None
        return r if more else (np.inf if r[0] is None or not np.isfinite(r[0]).all() else r[0][-1])
    run = done
    while time.time() < Tend - 60:
        rng = np.random.default_rng([seed, run, tw]); x0 = np.full(n, 99.0)
        while not feasible(x0): x0 = rng.standard_normal(n) * rng.choice([0.2, 0.5, 1.0]) * vmax / 2
        f, x = cma(fun, x0, 0.3, Tend, rng, feasible, maxgen=40); print("RUN", run, "obj %.6f" % f, "evals", cnt, "t %.0f" % (time.time() - T0), json.dumps([round(float(y), 6) for y in x]), file=out, flush=True)
        if np.isfinite(f) and not quick:
            for L, k, nn in ((6, 4, 2), (7, 4, 4)):
                r = fun(x, L, k, nn, (0.1, 0.05, 0.025), True); print("  CHECK L%d k%d n%d" % (L, k, nn), r, file=out, flush=True)
        run += 1
    print("RESULT seed", seed, "runs", run, "evals", cnt, file=out, flush=True)
