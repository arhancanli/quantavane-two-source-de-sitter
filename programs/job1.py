"""One surface, first answers (minutes): controls, line f = c(r-r0) to the light-like limit, bends, twists; solver B for some of them.  Prints RESULT lines."""
from gen import *
from search_g import profile, twist
from solver_b import SurfB
Z = lambda l: 0 * l; best = (0, "")
def one(name, A, T, p0=None, grids=((6, 4, 2), (7, 4, 4))):
    global best
    v = []
    for L, k, n in grids:
        t = time.time()
        try: g, i = Gp(A, T, L=L, k=k, n=n, p0=p0, deltas=(0.1, 0.05, 0.025, 0.0125))
        except Exception as e: g, i = None, repr(e)[:60]
        print("G", name, "L%d k%d n%d" % (L, k, n), None if g is None else np.round(g, 6), i if g is None else "least D %.4f" % i, "t %.0f" % (time.time() - t), flush=True); v.append(None if g is None else g[-1])
    if v[-1] is not None and v[0] is not None:
        print("RESULT %s G'(pi) %.6f grid difference %.1e margin %.6f" % (name, v[-1], abs(v[0] - v[1]), v[-1] + 1), flush=True)
        if v[-1] < best[0]: best = (v[-1], name)
def bcurve(A, T, th, eps, n):
    g = 0.5 * np.concatenate([[0], np.geomspace(eps, 1, 2 * n)]); u = np.concatenate([g, 1 - g[::-1][1:]]); return np.concatenate([np.array(f(u[:-1])) for f in segs(A, T, th, 1.0)], 1)
def GB(A, T, p0, eps, n, npsi, h=0.05, deltas=(0.1, 0.05)):
    F = []; S = pairslope(A, T); st = max(1, int(np.ceil(S / 0.3)))
    for sg in (1, -1):
        th = np.pi + sg * h; a = sg * h / 2; p2 = np.array([np.cos(a) * p0[0] - np.sin(a) * p0[1], np.sin(a) * p0[0] + np.cos(a) * p0[1]]); old = None
        for j in range(1, st + 1):
            Tj = lambda l: j / st * T(l); p = np.array([p2[0], p2[1], middle(segs(A, Tj, th, 1.0), p2)]); b = SurfB(bcurve(A, Tj, th, eps, n), p, eps, npsi)
            if old is not None: b.sig[b.nt:], b.t[b.nt:] = old.sig[b.nt:], old.t[b.nt:] * (j / (j - 1) if j > 1 else 1)
            if not b.solve(): return None
            old = b
        F.append(b.area([(0, 0, 0), (1.0, 0, 0), (np.cos(th), np.sin(th), 0)], deltas))
    return (F[0] - F[1]) / (2 * h)
if __name__ == "__main__":
    t0 = time.time(); P = (0, 0.45); one("static", Z, Z, P)
    def cT(c):                                            # f = c (r - r0) as T(r')
        l = np.concatenate([[0], np.geomspace(1e-9, 1, 6000)]); p = c * (1 - l); r, t = l / (1 - p * p), l * p / (1 - p * p)
        from scipy.interpolate import PchipInterpolator, CubicSpline
        x = np.log(r[1:]); S = CubicSpline(x, t[1:] / r[1:]); return lambda q: q * S(np.log(np.clip(q, r[1], 1)))
    for c in (0.6, 0.9, 0.97, 0.99, 0.997): one("line c=%.3f" % c, Z, cT(c), P, ((7, 4, 2), (9, 4, 4)))
    for v in ([2.0], [0, 2.0], [0, 0, 2.0], [0, 0, 0, 2.0], [3.0], [0, 3.0], [0, 0, 3.0], [0, 0, 0, 3.0]): one("bends tanh %s" % v, Z, profile(v)[0], P)
    for a in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0): one("static twist %.1f" % a, twist([a]), Z)
    for a in (1.0, 2.0, 3.0):
        for v in ([2.0], [0, 2.0], [-2.0], [0, -2.0], [0, 0, 2.0]): one("twist %.1f tanh %s" % (a, v), twist([a]), profile(v)[0])
    for name, A, T, p0 in (("static", Z, Z, P), ("line c=0.600", Z, cT(0.6), P), ("bends tanh [0, 2.0]", Z, profile([0, 2.0])[0], P)):
        for eps, n, npsi in ((4e-3, 8, 8), (2e-3, 12, 12), (1e-3, 18, 18)):
            t = time.time(); print("SOLVER-B", name, "eps %.0e n %d" % (eps, n), GB(A, T, p0, eps, n, npsi), "t %.0f" % (time.time() - t), flush=True)
    print("RESULT least G'(pi) of this list %.6f (%s); criterion: below -1 = violation for large m.  time %.0f s" % (best + (time.time() - t0,)))
