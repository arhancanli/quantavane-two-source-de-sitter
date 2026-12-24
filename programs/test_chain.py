"""Numerical test (high precision floating point, not a proof) of the steps in the proof of the explicit region, units r_+ = 1, l = 2, 3, 5, lambda up to 1/2.
Tested: b(r_b) <= 0 (Step 2), |b(r_a)| against its bound (Step 3, here called (7)), w(|J^U|+|J^D|) against its bound (Step 4, here called (8)). Every point is computed twice
(560 bits, 140 terms; 760 bits, 180 terms). Control: bound (7) times exp(-S) must fail somewhere."""
import sys, math, time, traceback
from radial_hp import *
HOLES = [(.95, 1., 2., 0.), (.95, 1., 2., .5), (.98, 1., 1.15, 0.), (.985, 1., 5., .05), (.945, 1., 1.6, 0.), (.999, 1., 1.2, 1.), (.9995, 1., 20., .005)]

def point(b, l, m, lam, prec, NT):
    ctx.prec = prec; wb = math.acosh(b.rho/b.q); wa = wb-.25; rb, ra = b.x0+b.q*math.cosh(wb), b.x0+b.q*math.cosh(wa)
    mu = math.sqrt(4/3)*rb**2; k0 = b.P0*b.q; n = math.sqrt((l*(l+1)+m*b.x0**2)/b.P0); nu = lam*n/mu; w = nu*k0
    s = Solver(b, w, l, m, NT); T, R, ((yb, db), (ya, da)) = s.exterior((rb, ra))
    bh = lambda y, d, r: (y.conjugate()*d).real*b.F(arb(r))
    J = s.fluxes(yb, db, wb); val = [abs(T)**2, bh(yb, db, rb), bh(ya, da, ra), abs(J[0])+abs(J[1])]
    if not all(x.is_finite() for x in val): raise ArithmeticError('not finite')
    sa = math.sinh(wa); S = n*(math.acosh(math.cosh(wa)/math.sqrt(1+lam*lam))-lam*math.atan(math.sqrt(sa**2-lam*lam)/(lam*math.cosh(wa))))
    h = b.rho*(4*b.x0+b.rho)/(b.d*(4*b.x0+b.d)); de = h/(1-h)+m*b.rho*(2*b.x0+b.rho)/(l*(l+1)+m*b.x0**2); eta = (lam/sa)**2
    b7 = 8*math.e**2*rb**4*w*nu*math.exp(-2*S); b8 = lambda x: 4/(1-eta)/n/math.tanh(wa)**2*math.exp(math.pi*n*(de+eta))*x
    return val, b7, b8, S, nu, n, n*(wa-math.pi/2*lam)

def main():
    t0 = time.time(); bad = pts = control = 0; drift = 0; r7 = []; r8 = []
    for a, p, c, m in HOLES:
        ctx.prec = 760; b = Hole(a, p, c); print('hole', a, p, c, 'm', m, 'k_c/k_-/(c+1/c) = %.3f (hypothesis: >= 2)' % (b.kc/b.km/(c+1/c)), flush=True)
        for l in (2, 3, 5):
            if l*(l+1) < 6*m*c*c: continue                      # outside the range l >= N(m) of the proof
            for lam in (.02, .1, .25, .5):
                v0 = point(b, l, m, lam, 560, 140)[0]; ctx.prec = 760; v, b7, b8, S, nu, n, S6 = point(b, l, m, lam, 760, 180)
                dr = max(f(abs(x-y)/abs(y)) for x, y in zip(v0, v)); drift = max(drift, dr)
                tau, Bb, Ba, Js = map(f, v); ok = Bb <= 0 and Ba <= 0 and -Ba <= b7 and Js <= b8(-Ba) and S >= S6-1e-9 and dr < 1e-6
                bad += not ok; pts += 1; control += -Ba > b7*math.exp(-S); r7.append(-b7/Ba); r8.append(b8(-Ba)/Js)
                print('  l %d lam %.2f n %.1f tau %.2e b(r_b) %.2e |b(r_a)| %.2e (7) %.2e  w(|JU|+|JD|) %.2e (8) %.2e  drift %.0e %s' % (l, lam, n, tau, Bb, -Ba, b7, Js, b8(-Ba), dr, 'ok' if ok else 'VIOLATION'), flush=True)
    print('points %d, violations %d, control failures (wanted > 0) %d, bound/value: (7) %.1f to %.1e, (8) %.1e to %.1e, largest drift %.0e, %.0f s' % (pts, bad, control, min(r7), max(r7), min(r8), max(r8), drift, time.time()-t0))
    return bad == 0 and control > 0, '%d points, %d violations, control %s' % (pts, bad, 'failed as it should' if control else 'DID NOT FAIL')

if __name__ == '__main__':
    try: ok, msg = main()
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT test_chain:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
