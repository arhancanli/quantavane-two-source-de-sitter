"""G'(pi) for a general edge  r = l, azimuth A(l), time T(l)  (T(0)=T(1)=0, A(1)=0), O = outside of the unit circle at t=0; adaptive path from the static edge"""
from fivefold import centre
from solver_a import *
import time, sys
def edge(A, T, az, ts):
    def f(l):
        a = az + A(l); return l * np.cos(a), l * np.sin(a), ts * T(l)
    return f
def pairslope(A, T, n=160):
    """largest |dt|/|dx| over pairs of points of ALL rotated edges (any rotation angle): |T(l)-T(l')| <= least distance = |l-l'|, and along the edge"""
    l = np.linspace(0, 1, 4001); return (abs(np.diff(T(l))) / np.diff(l)).max()
def segs(A, T, th, ts):
    E0, E1 = edge(A, T, 0.0, ts), edge(A, T, th, ts); C = lambda u: (np.cos(th * u), np.sin(th * u), 0 * u)
    return [E0, C, lambda l: E1(1 - l)]
class Bare:                                       # for centre()
    pass
def middle(sg, p):
    l = np.concatenate([np.linspace(0, 1, 300)]); X = np.concatenate([np.array(f(l)) for f in sg], 1); r = np.hypot(X[0] - p[0], X[1] - p[1])
    return ((X[2] - r).max() + (X[2] + r).min()) / 2
def solve_path(segments, p2, L, k, q, n, S, ends=None, period=2 * np.pi, psmin=None, ds=0.34, verbose=False):
    """segments(ts) = list of curves with the times multiplied by ts; path ts = 0 ... 1 with adaptive steps; p2 = pole (plane); S = largest slope"""
    s, step, U, info = 0.0, 1.0, None, None
    if S > 0: step = min(1.0, ds / S)
    first = True; good = None
    while True:
        s1 = 0.0 if first else min(1.0, s + step); sg = segments(s1); p = np.array([p2[0], p2[1], middle(sg, p2)]) if period > 6 else np.zeros(3)
        r = region([(f, e) for f, e in zip(sg, ends or [(True, True)] * len(sg))], p, L, q, k, n=n, period=period, psmin=psmin)
        if r is None: return None
        m, s0, t0 = r; U1 = U
        if good is not None and len(good) == 2 and good[1][0] > good[0][0]:                     # extrapolated start
            (x0, V0), (x1, V1) = good; U1 = V1 + (V1 - V0) * (s1 - x1) / (x1 - x0)
        with np.errstate(all="ignore"): V, i = solve(m, s0, t0, U1, maxit=12)
        if not i["ok"] and U1 is not U and U is not None:
            with np.errstate(all="ignore"): V, i = solve(m, s0, t0, U, maxit=12)
        if i["ok"]:
            U, s = V, s1; good = ((good or []) + [(s, V)])[-2:]; info = i; first = False
            if verbose: print("    s %.4f least D %.4f it %d" % (s, i["least"], i["it"]))
            if s >= 1 or S == 0: return m, U, p, info
        else:
            step /= 2
            if first or step < 0.004: return None
def solve_theta(A, T, th, p0, L, k, q, n, ds=0.34, verbose=False):
    """p0 = pole for th = pi (plane); returns mesh, surface, pole, info"""
    a = (th - np.pi) / 2; p2 = np.array([np.cos(a) * p0[0] - np.sin(a) * p0[1], np.sin(a) * p0[0] + np.cos(a) * p0[1]])
    return solve_path(lambda ts: segs(A, T, th, ts), p2, L, k, q, n, pairslope(A, T), ds=ds, verbose=verbose)
def Gp(A, T, L=6, k=4, q=0.4, n=1, h=0.02, deltas=(0.05, 0.025), p0=None, verbose=False):
    if p0 is None:
        p0, qual = centre(None, segs(A, T, np.pi, 0.0)); p0 = p0[:2]
        if qual < 0.03: return None, "star"
    F = []
    for sg in (1, -1):
        th = np.pi + sg * h; r = solve_theta(A, T, th, p0, L, k, q, n, verbose=verbose and sg == 1)
        if r is None: return None, "solve"
        m, U, p, i = r; F.append(area(m, U, p, [(0, 0, 0), (1.0, 0, 0), (np.cos(th), np.sin(th), 0)], deltas))
    return (F[0] - F[1]) / (2 * h), i["least"]
if __name__ == "__main__":
    t0 = time.time(); O = lambda l: 0 * l
    for a in (0.0, 0.5, 1.0, 1.5, 2.0, 3.0):
        t = time.time(); print("STATIC twist a(1-l) a=%.1f" % a, Gp(lambda l: a * (1 - l), O, n=2), "t %.1f" % (time.time() - t), flush=True)
    for nn in (3, 5):
        for n in (2, 4):
            for amp in (0.5, 0.8): t = time.time(); print("WIGGLE sin%d amp %.1f n=%d" % (nn, amp, n), Gp(O, lambda l: amp * np.sin(nn * np.pi * l) / nn / np.pi, n=n, p0=(0, 0.45)), "t %.1f" % (time.time() - t), flush=True)
    for amp in (0.8, 0.95):
        t = time.time(); print("sin1 amp %.2f" % amp, Gp(O, lambda l: amp * np.sin(np.pi * l) / np.pi, n=2, p0=(0, 0.45)), "t %.1f" % (time.time() - t), flush=True)
    print("time %.1f" % (time.time() - t0))
