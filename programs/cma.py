"""evolution strategy with covariance adaptation; fun returns inf for failures"""
import numpy as np, time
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
