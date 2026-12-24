"""controls; exit code 1 on failure"""
from two_ways import *
from nodal65 import count, text
from cma import cma
import mirror65
ok = True
def line_(name, v, exact, tol):
    global ok; g = abs(v - exact) < tol; ok &= bool(g); print("%s %-70s %.6f expected %.6f (allowed %.0e)" % ("ok  " if g else "BAD ", name, v, exact, tol), flush=True)
static = family([], []); s = np.pi / 5
line_("static half disc, G'(pi), exact corner response", flux(surface(np.pi, static, L=6, k=4, n=3))[0], -0.736290, 5e-5)
a, b = way1(s, static, 5, 4, 2, 1)[0], way2(s, static, 5, 4, 2, 1)[0]; line_("static E(pi/5): areas against fluxes", a, b, 1e-3)
f, l, _ = mirror65.flux2(surface(np.pi, lambda x: Profile(), L=6, k=4, npsi=2), 0.002, 0.02); line_("static G'(pi) from the mirror curve", f, -0.736290, 1e-3)
fam = family([0, 1.5], [2.0]); a, b = way1(s, fam, 5, 4, 2, 1)[0], way2(s, fam, 5, 4, 2, 1)[0]; line_("twist 2, bend b2, E(pi/5): areas against fluxes", a, b, 3e-2)
m3 = way1(np.pi / 3, fam, 5, 4, 2, 1)[0]; print("%s monogamy (three wedges, a theorem): E(pi/3) = %.4f >= 0" % ("ok  " if m3 > 0 else "BAD ", m3)); ok &= bool(m3 > 0)
S = surface(np.pi, family([1.5], []), L=5, k=5, n=2, npsi=2, step0=0.35); c = count(S); g = all(v[1] == 0 and v[2] == 0 for v in c.values()); ok &= g; print("ok  " if g else "BAD ", "untwisted: one zero arc each:", text(c), flush=True)
# positive control: a planted ripple on the surface must be reported by the counter
q = S["U"].copy(); m = S["m"]; q[0] += 0.05 * np.cos(9 * m.thn)[:, None] * (np.arange(m.M + 1) > 0); S["U"] = q; c = count(S); g = any(v[1] + v[2] > 0 for v in c.values()); ok &= g; print("ok  " if g else "BAD ", "planted ripple is seen by the counter:", text(c), flush=True)
# positive control for the optimiser: a planted well of depth 1.0 below 0.5, width 1, eight variables
hit = 0
for r in range(6):
    rng = np.random.default_rng([7, r]); xs = rng.standard_normal(8) * 0.7; hit += cma(lambda x: 0.5 + 0.02 * (x @ x) - np.exp(-0.5 * ((x - xs) @ (x - xs)) / 2), rng.standard_normal(8) * 0.7, 0.3, time.time() + 60, rng, maxgen=30, feasible=lambda x: True)[0] < 0
g = hit >= 3; ok &= g; print("ok  " if g else "BAD ", "optimiser finds the planted violation in %d of 6 starts" % hit)
print("RESULT ALL CONTROLS PASSED" if ok else "RESULT CONTROLS FAILED"); sys.exit(0 if ok else 1)
