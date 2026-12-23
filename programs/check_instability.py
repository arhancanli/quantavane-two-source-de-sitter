"""Program 6 (exact rational arithmetic, Python standard library only): Theorem C on examples.
Horizon S^p x S^q with Ric = (n-1) g, n = p+q, lambda > 0.  The first eigenvalue of the factor S^p gives m = k^2 - n = q/(p-1).
A growing scalar mode exists if J < 0 (Section 7), in particular if 2m < (n+1)(n-2) x on the whole interval r_h <= r <= r_c;
x = 2M/r^(n-1) is smallest at r_c, so one exact comparison is enough.  r_h = 1 and r_c = rho rational give rational lambda and M.
Control: for the round sphere (l = 2, m = n+2) the same criterion must fail for every hole tested, and for S^2 x S^2 (m = n-2) as well."""
from fractions import Fraction as F
def hole(n,rho):                                   # f(1) = f(rho) = 0 with f = 1 - lam r^2 - 2M/r^(n-1)
    w=F(1)/rho**(n-1); lam=(1-w)/(rho*rho-w); M2=1-lam
    assert 1-lam-M2==0 and 1-lam*rho**2-M2*w==0 and lam>0 and M2>0
    for j in range(1,20):                          # f > 0 between the horizons
        r=1+(rho-1)*F(j,20); assert 1-lam*r*r-M2/r**(n-1)>0
    return lam,M2,M2*w                             # lambda, 2M, x at r_c
def negative_everywhere(n,m,rho): return 2*m<(n+1)*(n-2)*hole(n,rho)[2]
tested=0
for p in range(3,8):
    for q in range(2,8):
        n=p+q; k2=F(p*(n-1),p-1); m=k2-n; assert m==F(q,p-1) and 0<m<n-2
        rho=F(3,2)
        while not negative_everywhere(n,m,rho): rho=1+(rho-1)*F(9,10)
        tested+=1
        if (p,q)==(3,2): lam,M2,xc=hole(n,rho); print('S^3 x S^2, r_c/r_h =',rho,': lambda =',lam,' 2M =',M2,' x(r_c) =',xc,'> 1/9')
        if (p,q)==(3,2): assert rho==F(3,2) and xc>F(1,9)
ctl=0
for n in range(3,14):
    for rho in (F(101,100),F(11,10),F(3,2),F(3)): assert not negative_everywhere(n,F(n+2),rho); ctl+=1
for rho in (F(101,100),F(11,10),F(3,2),F(3)): assert not negative_everywhere(4,F(2),rho); ctl+=1
print('growing scalar mode for',tested,'products S^p x S^q, 3 <= p <= 7, 2 <= q <= 7, and a suitable hole in each case')
print('control: the criterion fails in all',ctl,'cases with a round sphere (l = 2) or S^2 x S^2')
print('RESULT ALL CHECKS PASSED')
