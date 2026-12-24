"""Ball arithmetic (python-flint, 200 bits) for the constants in the proof of the explicit region.  Units r_+ = 1, a = r_-, c = r_c,
delta = (1-a)/2.  Every inequality is asserted for balls, so a passed run proves these inequalities.  The program does not solve the wave
equation and does not enclose a value of K; the analytic steps are proved by hand in the paper.
Control: with the hypothesis k_c >= 1*gamma*k_- instead of 2*gamma*k_- the final sum must not come out below 1."""
import sys, traceback
from flint import arb, fmpq, ctx
ctx.prec = 200
pi = arb.pi(); Q = lambda a, b=1: arb(fmpq(a, b)); one = arb(1); r43 = Q(4, 3).sqrt()

def check(name, ok):
    print(('ok    ' if ok else 'FAIL  ')+name)
    if not ok: raise AssertionError(name)
def acosh(x): return (x+(x*x-1).sqrt()).log()
def M(c): return 2*c*(c*c+1)*(c+3)/(c+1)                 # lower bound of (c-1)/delta for the factor 2
def amin(a, b): return a if bool(a < b) else b

def hand():
    """inequalities quoted in Steps 0 to 5"""
    t = Q(3, 4); check('2 delta < 1/16: tangent of t^4+7t^3-14t+8 at 3/4 is above 1.144-t/2', bool(t**4+7*t**3-14*t+8+t/2 > Q(1144, 1000)) and (4*t**3+21*t**2-14).contains(Q(-1, 2)) and bool(Q(1144, 1000) > one))
    ya = acosh(Q(9, 4))-Q(1, 4); s1 = ya.sinh()**2; n2 = Q(6).sqrt()
    check('sinh y_b >= 1, lambda^2/sinh^2 y_a <= 0.11', bool(acosh(Q(9, 4)).sinh() > 1) and bool(1/(4*s1) < Q(11, 100)))
    check('y_a > 1.2005 and sqrt6 (1.2005-pi/4) > 1.016', bool(ya > Q(12005, 10000)) and bool(n2*(Q(12005, 10000)-pi/4) > Q(1016, 1000)))
    check('2.513: (3/2)/(1/4-1/81)', bool((Q(3, 2)/(Q(1, 4)-Q(1, 81))).sqrt() < Q(2513, 1000)) and bool(Q(2513, 1000)/8 < Q(315, 1000)))
    check('0.3 in U(r_8) >= omega_l^2', bool(Q(3, 16)*Q(9, 8)/4 < Q(3, 10)*Q(15*49, 8*64*8)))
    check('factor 0.9 at the cosmological horizon', bool((1-Q(2, 7)-Q(1, 15))*Q(49, 64)*Q(15, 16)*2 > Q(9, 10)))
    A, B = 2*arb(2).sqrt()*Q(64, 49), 2*arb(2).log()/Q(9, 10); e = arb(3).sqrt()*arb(2).log()
    check('b(t\') bound: 3.70 and 1.55 and 0.17', bool(A < Q(37, 10)) and bool(B < Q(155, 100)) and bool(Q(155, 100)/(8*r43) < Q(17, 100)) and bool(e > Q(12, 10)))
    check('sinh 1.2n > 3.70+0.17n for n >= sqrt6 (value and slope)', bool((Q(12, 10)*n2).sinh() > Q(37, 10)+Q(17, 100)*n2) and bool(Q(12, 10)*(Q(12, 10)*n2).cosh() > Q(17, 100)))
    check('m-part <= 0.0264 and pi(1/3+0.0264) < 1.131', bool(Q(9, 32)*Q(9, 4)/6/4 < Q(264, 10000)) and bool(pi*(Q(1, 3)+Q(264, 10000)) < Q(1131, 1000)))
    f = lambda y: r43*(1+1/(2*y.sinh()**2)); y65 = acosh((1+M(Q(6, 5)))/4)-Q(1, 4); y32 = acosh((1+M(Q(3, 2)))/4)-Q(1, 4); d = Q(1, 32)
    check('(i)   c <= 6/5       ', bool(f(ya)*Q(21, 20)**2 < Q(1553, 1000)) and bool(1+Q(7, 8)/Q(10, 9) > Q(1787, 1000)))
    check('(ii)  6/5 <= c <= 3/2', bool(f(y65)*Q(9, 8)**2 < Q(1613, 1000)))
    check('(iii) c >= 3/2, at delta = 0 and 1/32', bool(f(y32) < Q(12024, 10000)) and bool(Q(12024, 10000)*Q(25, 16) < 2) and bool(Q(12024, 10000)*(Q(5, 4)-d)**2 < 2-6*d))
    check('pi/beta <= 2.7207, 8/0.89 <= 9', bool(pi/r43 < Q(27207, 10000)) and bool(Q(800, 89) < 9))
    k = arb(0); N = 4000                                    # 1-e^{-x} <= 0.639 sqrt x: x <= 0.4 (left side <= x), x >= 2.5 (left side < 1), between by pieces
    ok = bool(Q(4, 10).sqrt() < Q(639, 1000)) and bool(Q(639, 1000)*Q(25, 10).sqrt() > 1)
    for j in range(N):
        lo, hi = Q(4, 10)+Q(21, 10)*j/N, Q(4, 10)+Q(21, 10)*(j+1)/N; ok &= bool(1-(-hi).exp() < Q(639, 1000)*lo.sqrt())
    check('1-exp(-x) <= 0.639 sqrt x', ok)
    check('B(s) >= 1-0.9 sqrt s', bool(6/pi**2*Q(3, 2).gamma()*Q(3, 2).zeta()*Q(639, 1000) < Q(9, 10))); check('B(s) >= 1.07 s^(3/4) exp(-2 sqrt s)', bool(6/pi**Q(3, 2) > Q(107, 100)))

CUTS = [(40+k, 40) for k in range(41)]+[(10+k, 5) for k in range(1, 6)]+[(7, 2), (4, 1), (5, 1), (6, 1), (8, 1), (12, 1), None]     # 52 pieces; 11 pieces are not enough
def chain(h, lmin, show=False):
    """largest value over c of sum_{l >= lmin} (2l+1)(T_l+T_l')/(k_-^2/12) under k_c >= h gamma k_-; None if a condition of the proof fails"""
    worst = 0.0; E2 = arb(2).exp(); LM = 80; g = Q(h, 2)
    for lo, hi in zip(CUTS, CUTS[1:]):
        c = Q(*lo); Mc = M(c)*g; dm = amin(Q(1, 32), 1/(2*c*(c+3)))/g; a = 1-2*Q(1, 32)/g; K0 = a*a+a+1+3*((1+a)/2)**2
        if not bool(1/(4*dm) > 1) or not bool((1+Mc)/4 > 1): return None
        ya = acosh(amin((1+Mc)/4, 1/(4*dm)))-Q(1, 4); net = 2*ya-Q(1131, 1000); P = one; rb = Q(5, 4)
        if hi:
            H = Q(*hi); rb = amin(rb, 1+(H-1)/4); P = amin(P, 1-K0/(H*H+2*H+3))
            if hi[0]/hi[1] <= 3: P = amin(P, (H+3)*(1+1/(8*g))*(H-1)/(H*H+(1+a)*H+a*a+1+a))
        beta = r43*rb**2; th = (1-4*dm)/(1+1/(1+Mc)); s2 = ya.sinh()**2; W = rb**4*(1+1/s2); nm = (Q(lmin*(lmin+1))/P).sqrt()
        if not (bool(beta*(1+1/(2*s2)) < 1+th) or h == 2) or not bool(net > 1) or not bool(nm*net > 2) or not bool(pi*th/beta > 1): return None
        s = [arb(0), arb(0)]
        for l in range(lmin, LM):
            n = (Q(l*(l+1))/P).sqrt(); X = pi*n*th/beta
            s[0] += (2*l+1)*108*E2/(6*pi**3)*W/n*(1+Q(27207, 10000)*n)**3*(-n*net).exp(); s[1] += (2*l+1)*6/pi**2*(1+X)*(-X).exp()/(1-(-X).exp())
        tot = s[0]+s[1]+4000*arb(LM)**4*(-arb(LM)).exp()    # l >= LM: n >= l, terms below 1000 l^4 e^{-l}
        if show and float(tot.upper()) > .25: print('   c in %s..%s: P_0 <= %s  y_a >= %s  Delta >= %s  T %s  T\' %s  sum %s' % (lo, hi, P.str(4, radius=False), ya.str(5, radius=False), net.str(4, radius=False), s[0].str(4, radius=False), s[1].str(4, radius=False), tot.str(4, radius=False)))
        worst = max(worst, float(tot.upper())*(1+1e-12))
    return worst

def hole(a, c):
    D = a*a+1+c*c+a+a*c+c; s = 1+a+c
    return D, (c+s)*(c-a)*(c-1)/(2*c*c*D), (1+s)*(1-a)*(c-1)/(2*D), (a+s)*(1-a)*(c-a)/(2*a*a*D)
def holes():
    q = lambda *x: fmpq(*x); conf = lambda a, c: 2/hole(a, c)[0]
    L = [(q(19, 20), q(2), q(0), (141, 8)), (q(19, 20), q(2), q(1, 400), (584, 9)), (q(19, 20), q(2), q(1, 200), (242, 9)), (q(49, 50), q(2), q(0), (164, 8)), (q(99, 100), q(4), q(0), (126, 8)), (q(49, 50), q(11, 10), q(0), (384, 11)),
         (q(399, 400), q(2), conf(q(399, 400), q(2)), (296, 11)), (q(999, 1000), q(2), conf(q(999, 1000), q(2)), (374, 11)), (q(1999, 2000), q(4), conf(q(1999, 2000), q(4)), (608, 11))]
    for a, c, m, (num, ex) in L:
        D, kc, kp, km = hole(a, c); N = 2
        while N*(N+1) < 6*m*c*c: N += 1
        s = 2*pi*arb(m)*(arb(c)-1)/arb(kc); B = one if m == 0 else 1-Q(9, 10)*s.sqrt()
        if m != 0 and bool(Q(107, 100)*s**Q(3, 4)*(-2*s.sqrt()).exp() > B): B = Q(107, 100)*s**Q(3, 4)*(-2*s.sqrt()).exp()
        K = (arb(4*c*c/(1+c*c)**2)*(B*arb(kc*kc)-arb(kp*kp))-(N*N+1)*arb(km*km))/12/(16*pi**2*arb(a*a)); want = Q(num, 10**ex)
        print('   hole (%s, 1, %s) m = %s: k_c/k_- = %s, 2 gamma = %s, N = %d, K >= %s' % (a, c, m, arb(kc/km).str(5, radius=False), arb(2*(c+1/c)).str(5, radius=False), N, K.str(6, radius=False)))
        check('   hypothesis holds and K >= %de-%d' % (num, ex), kc >= 2*(c+1/c)*km and bool(K > want))

def main():
    hand(); print('largest contributions to the sum over l (pieces with more than 0.25):'); w = chain(2, 2, True); check('sum over l >= 2 in units k_-^2/12, largest over c: %.4f < 0.41' % w, w is not None and w < .41)
    v = chain(1, 2); check('control: the factor 1 instead of 2 does not pass (%s)' % ('a condition fails' if v is None else '%.3g' % v), v is None or v >= 1); holes()

if __name__ == '__main__':
    try: main(); ok, msg = True, 'all inequalities hold, control fails as it should'
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT constants_arb:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
