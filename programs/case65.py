"""case65.py M "b:..;t:.."    one profile, s = pi/M: E(s) in two ways on two grids; one RESULT line; exit code 1 if a value is missing or the values differ by more than 0.02"""
from two_ways import *
def parse(q):
    d = dict(p.split(":") for p in q.split(";") if p); return [[float(x) for x in d.get(c, "").split(",") if x] for c in "bt"]
def run(M, q, grids=((5, 4, 2, 1), (6, 4, 3, 2))):
    s = np.pi / M; fam = family(*parse(q)); v = []; t0 = time.time()
    for G in grids:
        with np.errstate(all="ignore"): a, da, _, _ = way1(s, fam, *G); b, db = way2(s, fam, *G)
        v += [a, b]; print("GRID %s M=%g L%d k%d n%d npsi%d  E by areas %.5f (corner weight %.0e)  E by fluxes %.5f (cut, lines %.0e)  %.0f s" % (q, M, *G, a, da, b, db, time.time() - t0), flush=True)
    good = np.isfinite(v).all() and np.ptp(v) < 0.02
    print("RESULT %s M=%g E %.5f margin E/(2s) %.5f spread of four values %.1e %s%s" % (q, M, v[-2], v[-2] / 2 / s, np.ptp(v), "OK" if good else "MISSING OR NOT CONVERGED", "  VIOLATION CANDIDATE" if np.isfinite(v).all() and max(v) < 0 else ""), flush=True); return good
if __name__ == "__main__": sys.exit(0 if all([run(float(sys.argv[1]), q) for q in sys.argv[2:]]) else 1)
