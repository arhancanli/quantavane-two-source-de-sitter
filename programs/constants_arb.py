"""Ball arithmetic (python-flint, 200 bits) for the constants in the proof of Theorems 1 and 2.  Units r_+ = 1.
Every inequality is asserted for balls, so a passed run is a proof of these inequalities."""
from flint import arb, fmpq, ctx
import sys
ctx.prec = 200
pi = arb.pi(); Q = lambda a, b=1: arb(fmpq(a, b)); one = arb(1)
def check(name, ok):
    print(('ok    ' if ok else 'FAIL  ')+name)
    if not ok: raise AssertionError(name)
def acosh(x): return (x+(x*x-1).sqrt()).log()
def M(c): return 2*c*(c*c+1)*(c+3)/(c+1)                 # lower bound of (r_c - r_+)/q
K0 = Q(15,16)**2+Q(15,16)+1+3*Q(31,32)**2                # a^2+a+1+3 x0^2 at a = 15/16
def P0max(c):                                            # upper bound of P_0 for r_c <= c; both forms increase in c
    u = (c+3)*Q(9,8)*(c-1)/(c*c+(1+Q(15,16))*c+K0-3*Q(31,32)**2); v = 1-K0/(c*c+2*c+3)
    return min(float(u.upper()), float(v.upper()))*(1+1e-12)
def main():
    # step 0: eps < 1/16
    t0 = Q(3,4); check('eps < 1/16', bool(4*t0**3+21*t0**2-14 < 0) and bool(8-3*t0**4-14*t0**3 > (14-4*t0**3-21*t0**2)*2) )
    # gamma <= 0
    wb1 = acosh(Q(9,4)); wa1 = wb1-Q(1,4); s1 = wa1.sinh()**2
    mu1 = Q(4,3).sqrt()*Q(9,8)**2
    check('case I : mu(1+1/(2 sinh^2 w_a)) < 1+theta', bool(mu1*(1+1/(2*s1)) < 1+Q(7,8)/Q(10,9)))
    wa2 = acosh((1+M(Q(3,2)))/4)-Q(1,4); s2 = wa2.sinh()**2
    f = Q(4,3).sqrt()*(1+1/(2*s2)); q = Q(1,32)
    check('case II: the same for all 0 < q <= 1/32', bool(f*Q(25,16) < 2) and bool(f*(Q(5,4)-q)**2 < 2-6*q))   # convex minus linear: end points suffice
    check('sinh w_b >= 1, 1-eta >= 0.89', bool(wb1.sinh() > 1) and bool(1-1/(4*s1) > Q(89,100)))
    nmin = Q(12).sqrt()
    check('S >= 1', bool(nmin*(wa1-pi/4) > 1))
    check('m-part of delta < 0.0264', bool(Q(9,32)*Q(9,4)/6/4 < Q(264,10000)))
    netloss = pi*(Q(1,3)+Q(264,10000)); check('pi delta < 1.131', bool(netloss < Q(1131,1000)))
    beta0 = arb(2).sqrt()*2*Q(64,49)
    fac = (1-Q(2,7)-Q(1,15))*Q(49,64)*Q(15,16)*2
    check('step R: factor >= 0.9', bool(fac > Q(9,10)))
    b1 = 2*arb(2).log()/Q(9,10)
    g = lambda n: beta0+b1*n/(8*Q(4,3).sqrt())
    check('step R: sinh(sqrt3 ln2 n) > beta_c at n = sqrt 12, and slope', bool((arb(3).sqrt()*arb(2).log()*nmin).sinh() > g(nmin)) and bool(arb(3).sqrt()*arb(2).log()*(arb(3).sqrt()*arb(2).log()*nmin).cosh() > b1/9))
    # the sum
    E2 = arb(2).exp(); c0 = 2*pi/(2*Q(4,3).sqrt())           # 2 pi nu_A <= c0 n
    W1 = Q(9,8)**4*(1+1/s1); W2 = Q(5,4)**4*(1+1/s2); W = arb(max(float(W1.upper()), float(W2.upper())))*(1+Q(1,10**9))
    rows = [((1,1),(11,10)), ((11,10),(6,5)), ((6,5),(13,10)), ((13,10),(3,2)), ((3,2),(2,1)), ((2,1),(3,1)), ((3,1),None)]
    worst = arb(0)
    for lo, hi in rows:
        cl = Q(*lo); inf = hi is None
        cosh = arb(9) if inf else (1+M(cl))/4 if bool((1+M(cl))/4 < 8) else arb(8)
        wa = acosh(cosh)-Q(1,4); net = 2*wa-netloss; P = 1.0 if inf else P0max(Q(*hi))
        if hi and hi[0]/hi[1] <= 1.5: ratio = Q(7,8)/Q(10,9)/mu1
        elif inf: ratio = (1-Q(9,2)/36)/(Q(4,3).sqrt()*(Q(5,4)-Q(1,36))**2)
        else: ratio = (1-6*q)/(Q(4,3).sqrt()*(Q(5,4)-q)**2)
        n3 = (Q(12)/arb(P)).sqrt(); check('row %s: n > 2/net'%str(lo), bool(n3*net > 2))
        sA = sB = arb(0); LM = 80
        for l in range(3, LM):
            n = (Q(l*(l+1))/arb(P)).sqrt(); X = pi*n*ratio
            sA += (2*l+1)*108*E2/(6*pi**3)*W/n*((1+c0*n)**3)*(-n*net).exp()
            sB += (2*l+1)*6/pi**2*(1+X)*(-X).exp()/(1-(-X).exp())
        # l >= LM: n >= l, terms below 1000 l^4 exp(-l), sum below 2000*LM^4*exp(-LM)
        check('row %s: tail'%str(lo), bool(net > 1) and bool(pi*ratio > 1))
        rest = 2000*arb(LM)**4*(-arb(LM)).exp()
        tot = sA+sB+2*rest; print('   r_c in %s..%s: P0<=%.4f net>=%s n_3>=%s  s_A=%s s_B=%s total=%s'%(lo, hi, P, net.str(5), n3.str(5), sA.str(5), sB.str(5), tot.str(6)))
        check('row %s: total < 1'%str(lo), bool(tot < 1))
    # explicit holes
    def hole(a, c, m):
        D = a*a+1+c*c+a+a*c+c; s = 1+a+c
        kc = (c+s)*(c-a)*(c-1)/(2*c*c*D); kp = (1+s)*(1-a)*(c-1)/(2*D); km = (a+s)*(1-a)*(c-a)/(2*a*a*D)
        return D, kc, kp, km
    def cert(a, c, m):
        A, C, m = fmpq(*a), fmpq(*c), fmpq(*m); D, kc, kp, km = hole(A, C, m)
        H = kc/km >= 2*(C+1/C); assert m*C*C <= 2
        s = 2*pi*arb(m)*(arb(C)-1)/arb(kc); Bs = [1-Q(9,10)*s.sqrt()] if m else [one]
        if m: Bs.append(Q(107,100)*s**Q(3,4)*(-2*s.sqrt()).exp())
        out = []
        for B in Bs:
            v = (arb(4*C*C/(1+C*C)**2)*(B*arb(kc*kc)-arb(kp*kp))-10*arb(km*km))/12/(16*pi**2*arb(A*A)); out.append(v)
        v = max(out, key=lambda x: float(x.lower()))
        print('   hole r_-=%s r_+=1 r_c=%s m=%s: k_c/k_- = %s >= 2(c+1/c) = %s: %s;  K >= %s'%(A, C, m, arb(kc/km).str(6), arb(2*(C+1/C)).str(6), H, v.str(8)))
        return H and bool(v > 0)
    check('constant 0.9', bool(Q(6)/pi**2*arb(3).__truediv__(2).gamma()*arb(3).__truediv__(2).zeta()*Q(639,1000) < Q(9,10)))
    check('constant 1.07', bool(6/pi**Q(3,2) > Q(107,100)))
    for a, c, m in (((19,20),(2,1),(0,1)), ((19,20),(2,1),(1,400)), ((49,50),(2,1),(0,1)), ((99,100),(4,1),(0,1)), ((49,50),(11,10),(0,1))): check('certified', cert(a, c, m))
    # conformal coupling m = 2 Lam/3 = 2/D
    for a, c in (((999,1000),(2,1)), ((399,400),(2,1)), ((1999,2000),(4,1))):
        A, C = fmpq(*a), fmpq(*c); D = A*A+1+C*C+A+A*C+C; mm = 2/D; check('conformal coupling', cert(a, c, (mm.p, mm.q)))

if __name__ == '__main__':
    import traceback
    try: main(); ok, msg = True, 'all inequalities hold'
    except BaseException as e: traceback.print_exc(); ok, msg = False, repr(e)
    print('RESULT constants_arb:', 'PASS' if ok else 'FAIL', msg); sys.exit(0 if ok else 1)
