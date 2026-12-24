# Do the enclosures of both programs contain the solution? Every step of the enclosure of a box is compared in exact rational numbers with a reference solution of 60 digits (reference.py) at points of the box.
# usage: containment.py first|second [name of a set ...]
import sys, os, subprocess
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reference import Solution, dec
HERE = os.path.dirname(os.path.abspath(__file__))
IJ = [(i, j) for i in range(6) for j in range(8 - i)]; LO1 = [(i, j) for i in range(3) for j in range(3 - i)]
STRIPS = {}                                # strips of cells, as printed by the first program (CELL lines in strips.txt): r0 r1 curve w x1
for l in open(os.path.join(HERE, 'strips.txt')):
    w = l.split()
    if w and w[0] == 'CELL': STRIPS['strip%g' % float(w[1])] = [float(w[i]) for i in (1, 2, 4, 5, 6, 7, 8, 10, 12)]
P4 = [(Fr(a), Fr(b)) for a, b in ((-1, -1), (1, 1), (-1, 1), (Fr(1, 4), Fr(-3, 4)))]
# name: r0 r1 v0 v1 rc e0 e1 e2 e3, steps, x1, points
SETS = {'kappa1': ([1., 1., 0., 0., 1., 1., 0., 0., 0.], 12, 0., [(Fr(0), Fr(0))])}
for n, (r, dr, dv, e, sl, st) in {'box1': (1., .1, .05, .7, .1, 3), 'box2': (1., .05, .02, .75, .1, 8), 'box3': (6., .03, .01, 1.4, .14, 12), 'box4': (11.11, .01, 1e-5, 1.8251, .0245, 40)}.items(): SETS[n] = ([r - dr, r + dr, -dv, dv, r, e, sl, 0., 0.], st, 0., P4)
for n, g in STRIPS.items():
    r0, r1, w, x1 = g[0], g[1], g[7], g[8]; SETS[n] = ([r0, r1, -w / .9, w / .9] + g[2:7], 600, x1, P4); SETS[n.replace('strip', 'ring')] = ([r0, r1, -w, w, g[2], g[3] + 2 * w] + g[4:7], 600, 0.8 * x1, P4[:2])      # beside the strip: the centre line is moved, so that the box is symmetric as strips() needs it
    SETS[n.replace('strip', 'point')] = ([g[2], g[2], 0., 0.] + g[2:7], 600, x1, [(Fr(0), Fr(0))])
def poly(c, u): return sum((Fr(x) * u[0]**i * u[1]**j for (i, j), x in c if x), Fr(0))
def run_first(a, steps, x1):               # list of (kind, z or x1 exactly, 7 enclosures (coefficients, bound)) in the unit of the start
    out = subprocess.run([os.path.join(HERE, 'first'), 'trace'] + [float(x).hex() for x in a] + [str(steps), float(x1).hex()], capture_output=True, text=True).stdout.splitlines(); f = float.fromhex; z = Fr(0); R = []; note = []; n = 0
    while n < len(out):
        w = out[n].split(); n += 1
        if w[0] == 'BOX': geo = [Fr(f(x)) for x in w[1:5]]
        elif w[0] in ('STEP', 'AT'):
            un = Fr(f(w[2])); U = []
            for ex in (0, 1, -2, -1, 0, 2, 1): c, e, r = out[n].split('|'); n += 1; k = un**-ex; U.append(([(p, Fr(f(x)) * k) for p, x in zip(IJ, c.split()[1:])] + [(p, Fr(f(x)) * k) for p, x in zip(LO1, e.split())], Fr(f(r)) * k if f(r) < 1e300 else None))
            if w[0] == 'STEP': z += Fr(f(w[1])) * un; R.append(('z', z, U))
            else: R.append(('x', Fr(f(w[1])), U))
        else: note.append(' '.join(w))
    return geo, R, note
def run_second(a, steps, x1):
    import numpy as np, second as S
    F = S.Flow(*[np.array([x]) for x in a[:4]], np.array([a[4:9]]).T); rm, vm = .5 * (a[0] + a[1]), .5 * (a[2] + a[3]); R = []; note = []; z = Fr(0); geo = [Fr(rm), Fr(F.P['rho'].c[0, S.POS[1, 0]]), Fr(vm), Fr(F.hv[0])]
    def enc(Y, un): return [([(p, Fr(float(x)) * un**-S.WEIGHT[c]) for p, x in zip(S.IJ, Y[c].c[0])] + [(S.IJ[S.LO[m]], Fr(float(x)) * un**-S.WEIGHT[c]) for m, x in enumerate(Y[c].e[0])], Fr(float((Y[c].Ls[0] + Y[c].r[0]) * S.UP)) * un**-S.WEIGHT[c] if np.isfinite(Y[c].r[0]) else None) for c in S.NAMES]
    for k in range(steps):
        F.prepare(); un = Fr(float(F.unit[0]))
        if not F.good[0]: note.append('STOP step %d: no radius found' % k); break
        h = F.th * F.R; Y = F.at(h)
        if x1 > 0 and Y['t'].c[0, 0] > x1 * x1: break
        z += Fr(float(h[0])) * un; R.append(('z', z, enc(Y, un))); F.next(Y)
    if x1 > 0:
        S.DUMP = []; k5 = S.strips(np.array([a[0]]), np.array([a[1]]), np.array([.5 * (a[3] - a[2]) * .9]), np.array([a[4:9]]).T, np.array([x1]))[:, 0]; note.append('STRIP constants ' + ' '.join('%.6g' % x for x in k5))
        for t1, un, Y in S.DUMP: R.append(('x2', Fr(float(t1)), enc(Y, Fr(float(un)))))
    return geo, R, note
def second_unknowns(y):                    # t a X V b y v g from x s X X1 b g w
    x, s, X, V, b, g, w = y; a = s * x; return [x * x, a, X, V, b, X * g + w / a, 1 / a, g]
def crossing(S, kind, target):             # state of the reference solution at x = target (or x^2 = target): S stands before the crossing
    t = dec(target) if kind == 'x' else dec(target).sqrt(); lo = S.z; y = S.at(lo); z = dec(lo); from_z = lo
    for _ in range(12):
        x, s = y[0], y[1]; dz = (t - x) / (s * x * x); z = z + dz; y = S.at(Fr(z)) if Fr(z) >= S.z else S.value(Fr(z) - S.z)
        if abs(dz) < abs(z) * dec(Fr(1, 10**48)): break
    return y
def test(which, name):
    a, steps, x1, pts = SETS[name]; geo, R, note = (run_first if which == 'first' else run_second)(a, steps, x1); worst = 0.0; out = 0; num = 0; big = 0.0; where = ''; wrong = 0
    for u in pts:
        rho, v = geo[0] + geo[1] * u[0], geo[2] + geo[3] * u[1]; t = rho - Fr(a[4]); eta = Fr(a[5]) + t * (Fr(a[6]) + t * (Fr(a[7]) + t * Fr(a[8]))) + v; Q = Solution(rho, eta); seen = False
        for kind, z, U in R:
            y = Q.at(z) if kind == 'z' else crossing(Q, kind, z); names = 'x s X X1 b g w'.split() if which == 'first' else 't a X V b y v g'.split(); y = y if which == 'first' else second_unknowns(y)
            for n, (c, r), val in zip(names, U, y):
                if (kind, n) in (('x', 'x'), ('x2', 't')): continue
                num += 1; val = Fr(val)
                if r is None: out += 1; where = where or '%s infinite bound' % n; continue
                d = abs(poly(c, u) - val); q = float(d / r) if r else (0.0 if d == 0 else float('inf')); size = abs(val) or Fr(1); big = max(big, float(r / size))
                if q > 1: out += 1; where = where or '%s at step %d, %s = %.6g: distance %.3e, bound %.3e, value %.3e' % (n, len([1 for k in R if k[1] <= z]), kind, float(z), float(d), float(r), float(val))
                if q > worst: worst = q
                if r and abs(poly(c, (u[0], u[1] * Fr(4, 5))) - val) > r: seen = True      # the solution of another parameter must be outside at some step
        if geo[3] and not seen: wrong += 1
    if wrong: note.append('WRONG: another parameter value is not recognized')
    print('%-6s %-10s steps %3d, comparisons %5d, OUTSIDE %d, largest distance / bound %.3f, largest relative bound %.1e %s %s' % (which, name, len(R), num, out, worst, big, where, '; '.join(note)), flush=True); return out + (num == 0) + any(n.startswith(('STOP', 'WRONG')) for n in note)
if __name__ == '__main__':
    which = sys.argv[1]; names = sys.argv[2:] or list(SETS); bad = sum(test(which, n) > 0 for n in names); print('RESULT containment %s %s (%d sets, %d with something outside or no radius)' % (which, 'OPEN' if bad else 'PASSED', len(names), bad)); sys.exit(bad > 0)
