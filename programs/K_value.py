"""K with 256 bits and 160 series terms (floating point, no enclosure), from the published formula and from the identity, against the proved bound.
Error estimate = |12-node minus 8-node quadrature| + |published formula minus identity| + 3 |last term of the l-sum|.
Every mode must satisfy the exact conservation laws to 1e-12 (radial_hp.py).  Control: with 72 terms the check must fail at the hole
(49/50, 1, 2), l = 1, w = 6 k_c; with 72 terms I_1 at this hole is wrong by five orders of magnitude.
Time limit LIMIT seconds; when it is reached the program ends with RESULT FAIL.  Argument one: only the first hole, l = 0, 1 (short local run)."""
import sys, math, time, traceback
import numpy as np
from radial_hp import *
from constants_plain import lower_bound
LIMIT = 45*60; T0 = time.time()
HOLES = ((.95, 2., 0., 3), (.95, 2., .0025, 3), (.98, 2., 0., 3), (.98, 1.1, 0., 2))

def coth(x): e = (-2*x).exp(); return (1+e)/(1-e)
def csch(x): e = (-x).exp(); return 2*e/(1-e*e)
DEFECT = [0.0]
def modes(b, w, l, m, NT=160):
    """w n_l from the published formula, from the identity, with the wrong sign of the interference term, and w tau (c_c-c_+)"""
    s = Solver(b, w, l, m, NT, 0.4); wb = math.acosh(b.rho/b.q); T, R, ((y, d),) = s.exterior((b.x0+b.q*math.cosh(wb),)); T2, R2 = s.interior(); DEFECT[0] = max(DEFECT[0], s.defect)
    p = arb.pi()*arb(w); cc, cp, cm = coth(p/b.kcB), coth(p/b.kpB), coth(p/b.kmB); sp, sm = csch(p/b.kpB), csch(p/b.kmB)
    t, A, B, r = abs(T)**2, abs(T2)**2, abs(R2)**2, abs(R)**2; x = 2*sp*(R*T2*R2).real; J = s.fluxes(y, d, wb)
    n = t*A*cc+(r*A+B)*cp-cm; i = t*(A*cc-1-(cp-1)/2-(cm-1)/2)
    return [f(w*(n+x)), f(w*i+(J[0]-J[1])*sp*sm/4), f(w*(n-x)), f(w*t*(cc-cp))]

def panels(b, per, top=6):
    x, g = np.polynomial.legendre.leggauss(per); k = min(b.km, b.kp, b.kc); a, c, W = 0.0, k, top*max(b.km, b.kc)
    while a < W:
        c = min(c, W)
        for u, v in zip(x, g): yield float((c-a)/2*(u+1)+a), float((c-a)/2*v)
        a, c = c, 2*c

def control():
    b = Hole(.98, 1., 2.); w = 6*b.kc; good = Solver(b, w, 1, 0., 160, 0.4); good.exterior(); good.interior()
    try: bad = Solver(b, w, 1, 0., 72, 0.4); bad.exterior(); bad.interior()
    except Lost as e: print('control, 72 terms: detected (%s); 160 terms: defect %.1e' % (e, good.defect), flush=True); return True
    print('control, 72 terms: NOT DETECTED, defect %.1e' % bad.defect); return False

def main():
    ctx.prec = 256
    if not control(): return False, 'too few terms were not detected'
    bad = 0; one = sys.argv[1:] == ['one']; ratios = []
    for a, c, m, L in (((.95, 2., 0., 1),) if one else HOLES):
        b = Hole(a, 1., c); I = {}
        for per in ((8,) if one else (8, 12)):
            I[per] = []
            for l in range(L+1):
                S = np.zeros(4)
                for w, g in panels(b, per):
                    S += g*np.array(modes(b, w, l, m))
                    if time.time()-T0 > LIMIT: raise TimeoutError('time limit %d s' % LIMIT)
                I[per].append(S)
        fac = 1/(16*math.pi**2*a*a); K = {p: fac*sum((2*l+1)*v for l, v in enumerate(I[p])) for p in I}; hi = max(I)
        Kd, Ki, Kx, K0 = K[hi]; err = (abs(Ki-K[8][1]) if hi != 8 else 0)+abs(Kd-Ki)+3*fac*(2*L+1)*abs(I[hi][-1][1]); lo = lower_bound(a, c, m)
        ok = Ki-err >= lo > 0 and err < .1*Ki and abs(Kx-Ki) > 10*err; bad += not ok; ratios.append(Ki/lo)
        print('hole (%g, 1, %g) m %g: K = %.6e +- %.1e (estimate)  proved bound %.3e  ratio %.2f  published formula %.6e  wrong sign (control) %.3e  %s' % (a, c, m, Ki, err, lo, Ki/lo, Kd, Kx, 'ok' if ok else 'FAIL'), flush=True)
        print('    I_l', ['%.3e' % v[1] for v in I[hi]], ' int w tau_l (c_c-c_+)', ['%.3e' % v[3] for v in I[hi]], ' k_-^2/12 %.3e  %.0f s' % (b.km**2/12, time.time()-T0), flush=True)
    return bad == 0, '%d holes, K above the proved bound at %d, conservation laws to %.0e, control detected, ratios %s' % (len(ratios), len(ratios)-bad, DEFECT[0], ' '.join('%.2f' % r for r in ratios))

if __name__ == '__main__':
    try: ok, msg = main()
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT K_value:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
