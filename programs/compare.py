"""Q of one configuration by solver B (three grids, extrapolation) next to solver A.   compare.py '{"e0":0.5}' [grids]"""
from fivefold import *
from solver_b import SurfB
def curve_points(cfg, which, p, eps, n):
    """2n points per half segment, graded geometrically to the ends of every segment down to eps"""
    segs = [cfg.C(j) for j in range(NP)] if which == "O" else cfg.segments(which)
    g = 0.5 * np.concatenate([[0], np.geomspace(eps, 1, 2 * n)]); u = np.concatenate([g, 1 - g[::-1][1:]])   # 4n+1 points: even number of steps
    return np.concatenate([np.array(f(u[:-1])) for f in segs], 1)
def q_b(par, eps, n, npsi, deltas, verbose=False):
    cfg = Config(par); F = {}
    for which in ("O", "S%d" % (NP // 2), "S%d" % (NP // 2 + 1)):
        p = np.zeros(3) if which == "O" else centre(cfg, cfg.segments(which))[0]
        steps = max(1, int(np.ceil(cfg.slope() / 0.35))); old = None
        for st in range(1, steps + 1):
            c = Config(par, st / steps); s = SurfB(curve_points(c, which, p, eps, n), p * np.array([1, 1, st / steps]), eps, npsi)
            if old is not None:
                w = np.repeat(np.sin(np.linspace(0, 1, s.J + 1)[:-1] * np.pi / 2), s.nt); s.sig[s.nt:] = old.sig[s.nt:]; s.t[s.nt:] = old.t[s.nt:] * st / (st - 1)
            if not s.solve(verbose=verbose): return None
            old = s
        F[which] = s.area(cfg.corners(), deltas) * 1.0
    return NP * (F["S%d" % (NP // 2 + 1)] - F["S%d" % (NP // 2)]) - F["O"], F
if __name__ == "__main__":
    import json
    par = json.loads(sys.argv[1]) if len(sys.argv) > 1 else {}; D = (0.2, 0.1, 0.05)
    r = evaluate(par, L=6, k=4, deltas=D); show(par, r, "A")
    for eps, n, npsi in ((4e-3, 6, 5), (4e-3, 9, 8), (2e-3, 10, 9), (1e-3, 11, 10)):
        t = time.time(); b = q_b(par, eps, n, npsi, D)
        print("B eps %.0e n %d %d" % (eps, n, npsi), b if b is None else b[0], "t %.1f" % (time.time() - t), flush=True)
