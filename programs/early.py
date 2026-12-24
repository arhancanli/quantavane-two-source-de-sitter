# Theorem 2, numbers: rational upper/lower bounds on kappa-intervals of width 1/300, 2/3 <= kappa <= 1, e <= 9/100, z <= Z. Exit 1 on failure.
from fractions import Fraction as F
import sys
e=F(9,100); n=100; worst=None
for i in range(n):
    a=F(2,3)+F(i,3*n); b=F(2,3)+F(i+1,3*n); best=None
    for Z in (F(1,10),F(3,20),F(1,5)):
        p6hi=lambda: max(b*(3*b-2),0)+e*(1-a)+F(1,100)          # bound for |p|/6 on [0,Z] (p>=p(0)-0.05 Z)
        P6=p6hi(); rr=1/(1-b*Z)                                  # r/r_h
        if 6*a-6*P6*Z<2 or 1-(6*b-2)*Z<=0: continue
        X=1-(3*b-1)*Z                                            # X>=X z ; X<=z
        L=P6/2+b*b*rr*rr/2                                       # sig >= kappa - L z
        s=a-L*Z                                                  # lower bound of sig
        T=3*e*rr/X**2                                            # rA/X^2 <= T b0
        if e*rr*rr*T*(1-a)>F(5,100): continue                    # |p'|<=0.05 (b0=1-kappa<=1-a)
        lam=24*s*(1-b*Z)**2-T*(e*rr*rr/s+2+P6/s**2); D0=6*e/a
        if lam<=0: continue
        c=X*(s/(rr))/b                                           # X sig/r >= c kappa z/r_h  (sig/r>=s/(r_h rr))
        z0=D0/lam
        if z0>=Z: continue
        v=D0*z0**2/2-lam*z0**3/3-c*(lam*(Z**3-z0**3)/3-D0*(Z**2-z0**2)/2)
        # B<=b0 at exit: d ln E <= T e rr^2/6 dz (6E'=X' r^2|Q|/X, E>=e b0), d ln r = sig dz >= s dz
        ok2=T*rr*rr/6<2*s
        if v<0 and ok2 and (best is None or v<best): best=v
    if best is None: print("kappa",float(a),"OPEN"); sys.exit(1)
    worst=best if worst is None else max(worst,best)
print("RESULT early exit PASSED, 100 intervals, largest value of the bound %.2e < 0"%float(worst))
