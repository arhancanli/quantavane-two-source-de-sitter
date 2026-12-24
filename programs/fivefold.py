"""Five wedges A1..A5 around the origin, purifier O outside, five-fold symmetry.  Q = 5 F(A1A2A3) - 5 F(A1A2) - F(O).  (m wedges: m F_{mu+1} - m F_mu - F(O).)
Gauge: centre = (0,0,0), vertices V_j at r = 1, t = 0, azimuth 72 j degrees.
E_0(l), l in [0,1]:  r = l, azimuth a1 (1-l) + a2 l(1-l),  t = l(1-l) (e0 + e1 (2l-1) + e2 (2l-1)^2)
C_0(u), u in [0,1]:  azimuth 72 u,  log r = 4u(1-u)(k0 + k1 (2u-1) + k2 (2u-1)^2),  t = 4u(1-u)(m0 + m1 (2u-1) + m2 (2u-1)^2)
"""
import sys, time, numpy as np
from solver_a import *
NP = 5                                    # number of wedges, odd; set_parties changes it
def set_parties(m):
    global NP; NP = m
def AL(): return 2 * np.pi / NP
NAMES = ["a1", "a2", "e0", "e1", "e2", "k0", "k1", "k2", "m0", "m1", "m2"]

class Config:
    def __init__(self, par, ts=1.0):
        d = dict.fromkeys(NAMES, 0.0); d.update(par if isinstance(par, dict) else dict(zip(NAMES, par))); self.__dict__.update(d); self.par = d
        self.ts = ts
    def E(self, j):
        def f(l):
            w = 2 * l - 1; az = AL() * j + self.a1 * (1 - l) + self.a2 * l * (1 - l)
            return l * np.cos(az), l * np.sin(az), self.ts * l * (1 - l) * (self.e0 + w * (self.e1 + w * self.e2))
        return f
    def C(self, j):
        def f(u):
            w = 2 * u - 1; b = 4 * u * (1 - u); r = np.exp(b * (self.k0 + w * (self.k1 + w * self.k2))); az = AL() * (j + u)
            return r * np.cos(az), r * np.sin(az), self.ts * b * (self.m0 + w * (self.m1 + w * self.m2))
        return f
    def slope(self, n=48):
        """largest |dt|/|dx| over all pairs of points of the net (below 1 = spacelike)"""
        l = (np.arange(n) + 0.5) / n; l = np.sort(np.concatenate([l, l[0] * np.array([0.02, 0.2]), 1 - l[0] * np.array([0.02, 0.2])]))
        P = np.concatenate([np.array(self.E(0)(l)), np.array(self.C(0)(l))], 1)
        A = np.concatenate([np.concatenate([np.array(self.E(j)(l)), np.array(self.C(j)(l))], 1) for j in range(NP)] + [np.zeros((3, 1))], 1)
        dx = np.hypot(P[0][:, None] - A[0], P[1][:, None] - A[1]); dt = abs(P[2][:, None] - A[2])
        ok = dx > 1e-12
        # local slopes from fine differences
        h = 1e-5; loc = 0
        for f in (self.E(0), self.C(0)):
            x, y = np.array(f(np.linspace(0, 1 - h, 400))), np.array(f(np.linspace(h, 1, 400))); loc = max(loc, (abs(x[2] - y[2]) / np.hypot(x[0] - y[0], x[1] - y[1])).max())
        return max((dt[ok] / dx[ok]).max(), loc)
    def corners(self):
        return [(0, 0, 0)] + [(np.cos(AL() * j), np.sin(AL() * j), 0) for j in range(NP)]
    def segments(self, which):
        rev = lambda f: (lambda l: f(1 - l))
        n = int(which[1:])
        return [self.E(0)] + [self.C(j) for j in range(n)] + [rev(self.E(n))]

def centre(cfg, segs, n=36):
    """point p from which the curve is best seen (largest least sine between ray and curve), tp in the middle of the allowed times"""
    l = np.linspace(0, 1, 61); h = 1e-6; X, T = [], []
    for f in segs:
        a, b = np.array(f(np.clip(l - h, 0, 1))), np.array(f(np.clip(l + h, 0, 1))); X.append((a + b) / 2); T.append((b - a)[:2])
    X, T = np.concatenate(X, 1), np.concatenate(T, 1); T = T / np.hypot(*T)
    def quality(p):
        d = X[:2][:, None, :] - p[:, :, None]
        r = np.sqrt((d ** 2).sum(0)); return ((d[0] * T[1] - d[1] * T[0]) / r).min(-1)
    lo, hi = X[:2].min(1), X[:2].max(1); best = None
    for _ in range(4):
        gx, gy = np.meshgrid(np.linspace(lo[0], hi[0], n), np.linspace(lo[1], hi[1], n)); P = np.stack([gx.ravel(), gy.ravel()])
        q = np.array([quality(P[:, i:i + 200]) for i in range(0, P.shape[1], 200)], dtype=object); q = np.concatenate(list(q))
        i = q.argmax(); best = P[:, i], q[i]; w = (hi - lo) / 8; lo, hi = P[:, i] - w, P[:, i] + w
    p = best[0]; r = np.hypot(X[0] - p[0], X[1] - p[1])
    return np.array([p[0], p[1], ((X[2] - r).max() + (X[2] + r).min()) / 2]), best[1]

def evaluate(par, L=5, k=3, q=0.4, deltas=(0.05,), n=2, more=False, smax=0.9999):
    """returns dict Q (one value per delta), F's, ok"""
    from gen import solve_path
    full = Config(par); sl = full.slope(); vk = any(full.par[x] for x in NAMES[5:])
    if sl >= smax: return dict(ok=False, why="not spacelike", slope=sl)
    out = dict(slope=sl, ok=True); F = {}; lo, hi = "S%d" % (NP // 2), "S%d" % (NP // 2 + 1); more = more and NP == 5; V = full.corners()
    for which in ("O", lo, hi) + (("S1", "S4") if more else ()):
        if which == "O":
            r = solve_path(lambda ts: [Config(par, ts).C(0)], None, L, k, q, n if vk else 4, sl, [(vk, vk)], AL(), None if vk else 0.12); cs = V[1:]
        else:
            nw = int(which[1:]); p, qual = centre(full, full.segments(which))
            if qual < 0.03: return dict(ok=False, why="%s not star-shaped" % which, slope=sl)
            ends = [(True, True)] + ([(True, True)] if nw == 1 else [(True, vk)] + [(vk, vk)] * (nw - 2) + [(vk, True)]) + [(True, True)]
            r = solve_path(lambda ts: Config(par, ts).segments(which), p[:2], L, k, q, n, sl, ends); cs = V if vk else [V[0], V[1], V[1 + nw]]
        if r is None: return dict(ok=False, why="no surface " + which, slope=sl)
        m, U, p, i = r
        A = np.repeat(-2 * np.pi, len(deltas)) if which == "O" and not vk else area(m, U, p, cs, deltas) * (NP if which == "O" else 1)
        F[which] = A; out["D_" + which] = i["least"]
    out.update(F); out["Q"] = NP * (F[hi] - F[lo]) - F["O"]; out["D_lo"], out["D_hi"] = out["D_" + lo], out["D_" + hi]
    if more:
        out["mono"] = 2 * F["S3"] + F["S4"] - F["S1"] - 2 * F["S2"] - F["O"]            # -I3(4:23:51)
        out["ssa"] = 2 * F["S2"] - F["S3"] - F["S1"]                                     # I(1:3|2)
    return out

def show(par, r, tag=""):
    ps = " ".join("%s=%.6g" % (a, b) for a, b in (par if isinstance(par, dict) else dict(zip(NAMES, par))).items() if b)
    if not r["ok"]: print("FAIL", tag, ps, r["why"], "slope %.4f" % r.get("slope", 0), flush=True); return
    print("Q", tag, "[" + ps + "]", " ".join("%.7f" % x for x in r["Q"]), "slope %.4f least D %.3f %.3f %.3f" % (r["slope"], r["D_O"], r["D_lo"], r["D_hi"]), "-I3 %.6f ratio %.6f ssa %.5f" % (r["mono"][-1], r["Q"][-1] / r["mono"][-1], r["ssa"][-1]) if "mono" in r else "", flush=True)
