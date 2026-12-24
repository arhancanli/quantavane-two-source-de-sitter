"""Table 1 of the paper with 200 bits and 160 series terms, on the quadrature nodes of scan.py (M = 1, Lam = 0.14).
usage: table_hp.py [0 | 1 | 2] [quick]   mass term 0, 2Lam/3, 20Lam/3 (default all); quick = only the last two charges.
K from the published formula and from the identity, K_0 = main term; every mode is tested with the conservation laws (radial_hp.py)."""
import math, sys, time, traceback
import numpy as np
from radial_hp import *
from K_value import coth, csch
LAM = 0.14; S = (0, .3, .5, .7, .8, .9, .95, .995)
# columns K and K_0 of Table 1 (version 1.1; version 1.0 had 1.470e-6 and 1.529e-6 at m = 0, s = 0.9 and 0.95, rounded twice)
T = {0: ((-1.832e-5, -9.464e-6, -4.695e-6, -1.089e-6, 2.138e-7, 1.134e-6, 1.424e-6, 1.526e-6), (0, 4.622e-7, 7.949e-7, 1.141e-6, 1.312e-6, 1.469e-6, 1.530e-6, 1.529e-6)),
     1: ((-2.512e-6, -1.131e-6, -4.165e-7, -1.542e-8, 6.510e-8, 8.490e-8, 8.115e-8, 7.321e-8), (0, 4.539e-8, 6.971e-8, 8.491e-8, 8.717e-8, 8.432e-8, 8.027e-8, 7.319e-8)),
     2: ((3.540e-6, 1.131e-6, 4.026e-7, 8.918e-8, 2.810e-8, 4.158e-9, 6.529e-10, 2.256e-12), (0, 7.882e-13, 8.724e-13, 7.755e-13, 6.961e-13, 6.057e-13, 5.546e-13, 4.925e-13))}

def extremal(L):
    r = 1.0
    for _ in range(200): r = 1/(1-2*L*r*r/3)
    return r*math.sqrt(1-L*r*r)
def charge(L, Q):
    r = sorted(np.roots([-L/3, 0, 1, -2, Q*Q]).real); g = lambda x: -L/3*x**4+x*x-2*x+Q*Q; h = lambda x: -4*L/3*x**3+2*x-2
    for _ in range(3): r = [x-g(x)/h(x) for x in r]
    return Hole(r[1], r[2], r[3])
def nodes(b, top=6, per=10):
    x, g = np.polynomial.legendre.leggauss(per); a, c, W = 0.0, min(b.km, b.kp, b.kc), top*max(b.km, b.kc)
    while a < W:
        c = min(c, W)
        for u, v in zip(x, g): yield float((c-a)/2*(u+1)+a), float((c-a)/2*v)
        a, c = c, 2*c

def main():
    ctx.prec = 200; t0 = time.time(); which = [int(x) for x in sys.argv[1:] if x in '012'] or [0, 1, 2]; bad = pts = 0; defect = 0.0; Qx = extremal(LAM); worst = 0.0
    for j in which:
        m = (0.0, 2*LAM/3, 20*LAM/3)[j]; lmax = 5 if j == 2 else 2
        for i, sc in enumerate(S):
            if 'quick' in sys.argv and i < 6: continue
            b = charge(LAM, 1+sc*(Qx-1)); K = np.zeros(3); fac = 1/(16*math.pi**2*b.rm**2)
            for w, g in nodes(b):
                p = arb.pi()*arb(w); cc, cp, cm = coth(p/b.kcB), coth(p/b.kpB), coth(p/b.kmB); sp, sm = csch(p/b.kpB), csch(p/b.kmB)
                for l in range(lmax+1):
                    s = Solver(b, w, l, m, 160, 0.4); wb = math.acosh(1+.3*min(b.rm, b.rc-b.rp)/b.q);     # from r_+ + e to r_- - e, e = 0.3 min(r_-, r_c-r_+)
                    T1, R, ((y, d),) = s.exterior((b.x0+b.q*math.cosh(wb),)); T2, R2 = s.interior(); defect = max(defect, s.defect)
                    t, A, B, r = abs(T1)**2, abs(T2)**2, abs(R2)**2, abs(R)**2; J = s.fluxes(y, d, wb); h = (2*l+1)*g*fac
                    K += h*np.array([f(w*(t*A*cc+(r*A+B)*cp-cm+2*sp*(R*T2*R2).real)), f(w*t*(A*cc-1-(cp-1)/2-(cm-1)/2)+(J[0]-J[1])*sp*sm/4), f(w*t*(cc-cp))])
            want = (T[j][0][i], T[j][1][i]); same = ['%.3e' % K[0] == '%.3e' % want[0], i == 0 or '%.3e' % K[2] == '%.3e' % want[1]]; e = abs(K[0]/K[1]-1); worst = max(worst, e)
            ok = all(same) and e < 1e-9; bad += not ok; pts += 1
            print('m %d s %.3f Q/M %.4f K %.8e (identity %.8e) printed %.3e  K_0 %.6e printed %.3e  %s  %.0f s' % (j, sc, 1+sc*(Qx-1), K[0], K[1], want[0], K[2], want[1], 'ok' if ok else 'DIFFERENT', time.time()-t0), flush=True)
    return bad == 0, '%d of %d entries agree in every printed digit, formulas agree to %.0e, conservation laws to %.0e' % (pts-bad, pts, worst, defect)

if __name__ == '__main__':
    try: ok, msg = main()
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT table_hp:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
