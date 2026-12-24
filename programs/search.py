"""search.py SEED HOURS OBJECTIVE(q|ratio) SMAX [names...]   evolution strategy (CMA) with restarts, resumable: appends to out/search_SEED.txt"""
from fivefold import *
import os, json
def cma(fun, x0, sig, T, rng, feasible, maxgen=60):
    n = len(x0); lam = 4 + int(3 * np.log(n)); mu = lam // 2; w = np.log(mu + 0.5) - np.log(np.arange(1, mu + 1)); w /= w.sum(); me = 1 / (w ** 2).sum()
    cs = (me + 2) / (n + me + 5); cc = (4 + me / n) / (n + 4 + 2 * me / n); c1 = 2 / ((n + 1.3) ** 2 + me); cm = min(1 - c1, 2 * (me - 2 + 1 / me) / ((n + 2) ** 2 + me))
    ds = 1 + cs + 2 * max(0, np.sqrt((me - 1) / (n + 1)) - 1); ch = np.sqrt(n) * (1 - 1 / (4 * n) + 1 / (21 * n * n))
    m, C, ps, pc = np.array(x0, float), np.eye(n), np.zeros(n), np.zeros(n); best = (np.inf, m)
    for g in range(maxgen):
        d, B = np.linalg.eigh(C); d = np.sqrt(np.maximum(d, 1e-20)); X, f = [], []
        while len(X) < lam:
            if time.time() > T: return best
            for _ in range(200):
                x = m + sig * B @ (d * rng.standard_normal(n)); 
                if feasible(x): break
            else: sig /= 2; continue
            X.append(x); f.append(fun(x))
        X, f = np.array(X), np.array(f); o = np.argsort(f); X, f = X[o], f[o]
        if f[0] < best[0]: best = (f[0], X[0].copy())
        if not np.isfinite(f[:mu]).all(): sig *= 0.7; 
        old = m; m = w @ X[:mu]; y = (m - old) / sig
        ps = (1 - cs) * ps + np.sqrt(cs * (2 - cs) * me) * (B @ ((B.T @ y) / d)); hs = np.linalg.norm(ps) < (1.4 + 2 / (n + 1)) * ch * np.sqrt(1 - (1 - cs) ** (2 * g + 2))
        pc = (1 - cc) * pc + hs * np.sqrt(cc * (2 - cc) * me) * y; Z = (X[:mu] - old) / sig
        C = (1 - c1 - cm) * C + c1 * np.outer(pc, pc) + cm * (Z.T * w) @ Z; sig *= np.exp(cs / ds * (np.linalg.norm(ps) / ch - 1))
        if sig * d.max() < 2e-4: break
    return best
if __name__ == "__main__":
    seed, hours, obj, smax = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3], float(sys.argv[4]); names = sys.argv[5:] or NAMES
    T = time.time() + 3600 * hours; os.makedirs("out", exist_ok=True); fn = "out/search_%s_%g_%d.txt" % (obj, smax, seed)
    done = sum(1 for l in open(fn) if l.startswith("RUN")) if os.path.exists(fn) else 0; out = open(fn, "a"); count = [0, 0]
    scale = np.array([dict(a1=0.5, a2=0.5, e0=1.0, e1=1.0, e2=1.0, k0=0.4, k1=0.4, k2=0.4, m0=0.3, m1=0.3, m2=0.3)[x] for x in names])
    full = lambda x: dict(zip(names, scale * x))
    def feasible(x): return (abs(x) < 6).all() and Config(full(x)).slope() < smax
    def fun(x):
        try: r = evaluate(full(x), more=obj == "ratio", smax=smax)
        except (np.linalg.LinAlgError, ValueError): r = dict(ok=False)
        count[0] += 1; count[1] += not r["ok"]
        if not r["ok"] or not np.isfinite(r["Q"]).all(): return np.inf
        return r["Q"][0] if obj == "q" else r["Q"][0] / r["mono"][0]
    run = done
    while time.time() < T - 60:
        rng = np.random.default_rng([seed, run])
        while True:
            x0 = rng.standard_normal(len(names)) * (0 if run == 0 else rng.choice([0.1, 0.3, 0.6]))
            if feasible(x0): break
        f, x = cma(fun, x0, 0.2, T, rng, feasible); par = full(x)
        print("RUN", run, "obj %.6f" % f, "evals %d fails %d" % tuple(count), json.dumps({a: round(float(b), 7) for a, b in par.items()}), file=out, flush=True)
        if np.isfinite(f):
            for L, k, n in ((6, 4, 2), (7, 4, 4)):
                r = evaluate(par, L=L, k=k, n=n, deltas=(0.1, 0.05, 0.025), more=True)
                if r["ok"]: print("  CHECK L%d k%d" % (L, k), "Q", " ".join("%.7f" % q for q in r["Q"]), "-I3 %.6f ratio %.6f slope %.4f D %.3f %.3f %.3f" % (r["mono"][-1], r["Q"][-1] / r["mono"][-1], r["slope"], r["D_O"], r["D_lo"], r["D_hi"]), file=out, flush=True)
                else: print("  CHECK L%d k%d FAIL" % (L, k), r["why"], file=out, flush=True)
        run += 1
    print("RESULT seed", seed, "runs", run, "evals", count, file=out, flush=True)
