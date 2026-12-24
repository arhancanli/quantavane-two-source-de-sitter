"""Second program for the constants, no shared code with constants_arb.py: rational arithmetic (fractions) and mpmath intervals (iv, 40 digits).
The r_c axis is cut into 39 pieces instead of 7, and rho, r_b, q are bounded on each piece separately."""
from fractions import Fraction as Fr
import math, sys

def lower_bound(a, c, m):
    """right side of (2) with N = 3, floating point, r_+ = 1"""
    D = a*a+1+c*c+a+a*c+c; s = 1+a+c
    kc = (c+s)*(c-a)*(c-1)/(2*c*c*D); kp = (1+s)*(1-a)*(c-1)/(2*D); km = (a+s)*(1-a)*(c-a)/(2*a*a*D)
    B = 1-.9*math.sqrt(2*math.pi*m*(c-1)/kc)
    return ((2*c/(1+c*c))**2*(B*kc*kc-kp*kp)-10*km*km)/12/(16*math.pi**2*a*a)

def main():
    from mpmath import iv
    iv.dps = 40; R = lambda x: iv.mpf(x.numerator)/x.denominator
    def ach(x): return iv.log(x+iv.sqrt(x*x-1))
    # the explicit hole: exact rational numbers, only pi^2 is transcendental
    a, c = Fr(19, 20), Fr(2); D = a*a+1+c*c+a+a*c+c; s = 1+a+c
    kc = (c+s)*(c-a)*(c-1)/(2*c*c*D); kp = (1+s)*(1-a)*(c-1)/(2*D); km = (a+s)*(1-a)*(c-a)/(2*a*a*D)
    assert kc >= 2*(c+1/c)*km
    X = ((2*c/(1+c*c))**2*(kc**2-kp**2)-10*km**2)/(12*16*a*a); assert X > 0
    print('hole (19/20, 1, 2), m = 0: pi^2 K >= %s = %.6e, K >= %.6e' % (X, float(X), float(X)/math.pi**2))
    K0 = Fr(15, 16)**2+Fr(15, 16)+1+3*Fr(31, 32)**2
    cuts = [1+Fr(k, 20) for k in range(21)]+[2+Fr(k, 10) for k in range(1, 11)]+[Fr(k) for k in range(4, 12)]
    worst = 0; pieces = list(zip(cuts, cuts[1:]))+[(cuts[-1], None)]
    for lo, hi in pieces:
        Mlo = 2*lo*(lo*lo+1)*(lo+3)/(lo+1)                     # (r_c-1)/q >= M(r_c), M increasing
        qmax = min(Fr(1, 32), 1/(2*lo*(lo+3)))
        if hi: qmax = min(qmax, (hi-1)/Mlo)
        cosh = min((1+Mlo)/4, 1/(4*qmax)); wa = ach(R(cosh))-iv.mpf(1)/4; sh2 = ((iv.exp(wa)-iv.exp(-wa))/2)**2
        P = Fr(1)
        if hi: P = min(P, (hi+3)*Fr(9, 8)*(hi-1)/(hi*hi+Fr(31, 16)*hi+Fr(15, 16)**2+1+Fr(15, 16)), 1-K0/(hi*hi+2*hi+3))
        rho = min(Fr(1, 4), (hi-1+qmax)/4) if hi else Fr(1, 4)
        net = 2*wa-iv.pi*(iv.mpf(1)/3+R(rho*(2+rho)/(6*lo*lo))); s43 = iv.sqrt(iv.mpf(4)/3)
        th = lambda qq: (1-4*qq)/(1+min(Fr(1, 9), 1/(1+Mlo)))  # theta >= (1-4q)/(1+q/d), q/d <= 1/(1+M)
        ratio = None
        for k in range(64):
            q0, q1 = qmax*k/64, qmax*(k+1)/64; mu = s43*R(1-q0+rho)**2
            assert (mu*(1+1/(2*sh2))).b < (1+R(th(q1))).a, (lo, hi, k)
            v = (R(th(q1))/mu).a; ratio = v if ratio is None or v < ratio else ratio
        W = R(1+rho)**4*(1+1/sh2); eta = 1/(4*sh2); assert eta.b < .11
        tot = iv.mpf(0)
        for l in range(3, 120):
            n = iv.sqrt(l*(l+1)/R(P)); assert (n*net).a > 2; X1 = iv.pi*n*ratio
            A = 12*8*iv.exp(2)/(1-eta)*W/n*(((1+iv.pi*n/s43)**3-1)/(6*iv.pi**3))*iv.exp(-n*net)
            T = 6/iv.pi**2*(1+X1)*iv.exp(-X1)/(1-iv.exp(-X1)); tot += (2*l+1)*(A+T)
        assert net.a > 1 and (iv.pi*ratio).a > 1
        tot += iv.exp(-60)                                     # l >= 120: terms below 1000 l^4 exp(-l)
        worst = max(worst, float(tot.b))
    print('pieces', len(pieces), ' largest sum over l >= 3 in units k_-^2/12: %.4f' % worst); assert worst < 1

if __name__ == '__main__':
    import traceback
    try: main(); ok, msg = True, 'all inequalities hold'
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT constants_plain:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
