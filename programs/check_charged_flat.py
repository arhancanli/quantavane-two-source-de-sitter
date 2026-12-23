"""Program 5 (exact rational arithmetic, Python standard library only): charged holes, lambda = 0, K = 1, every dimension.
Printed Kodama-Ishibashi potential V_S- (hep-th/0308128, (5.60)-(5.63); 1103.6148, (6.24)) at lambda = 0 and the closed form
  S = f h'/h + l (1 - s)/r ,  h = r^(n/2-1) H_- ,  s = (r_h/r)^(n-1).
Tested: V_S- + f S' - S^2 = f C/r^2 with the closed C, C >= 0, and C = 0 identically at extremality.
Controls: V_S- itself is negative somewhere, and at extremality a change of l(1-s) by +1 or -1 percent makes the
deformed potential negative."""
from fractions import Fraction as F
import random, sys
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 3); neg=0; cnt=0; ext=0; bad=0
def isq(z):                                   # exact square root of a rational square or None
    from math import isqrt
    a,b=isqrt(z.numerator),isqrt(z.denominator); return F(a,b) if a*a==z.numerator and b*b==z.denominator else None
for n in range(2,14):
    N=n-1; c=F(n*(n+1),2); done=0; tries=0
    while done<40 and tries<4000:
        tries+=1
        # parametrise so that delta is rational: choose l, D = m*delta >= 0 ; then 4 m q2/((n+1)^2 (1+q2)^2) = D(1+D), solve for rational q2 in [0,1]
        extremal=done%5==0
        if extremal: l=F(rnd.choice([2,3,4,5,8,30])+rnd.choice([0,0,F(1,2)])); q2=F(1)
        else:
            q2=F(rnd.randint(0,30),30); L=F(rnd.randint(1,400),rnd.randint(1,40)); j=F(rnd.randint(1,60),rnd.randint(1,30))
            a=4*q2/((n+1)**2*(1+q2)**2)     # (1+2 m delta)^2 = 1 + 4 a m, a = Q^2/((n+1)^2 M^2); l is chosen so that this is a rational square
            if j*j==4*a: continue
            T=(4*a*(n+1)-2*j)/(j*j-4*a)
            if q2==0: T=L
            if T<=0: continue
            l=1+T
        m=(l-1)*(l+n); k2=l*(l+N); a=4*q2/((n+1)**2*(1+q2)**2); w=isq(1+4*a*m); assert w is not None
        d=(w-1)/(2*m)                                         # delta
        s=F(rnd.randint(1,99),100) if rnd.random()<.8 else 1-F(1,10**5); rN=1/s     # r_h = 1, r^N = 1/s ; use D = r d/dr acting on functions of s: D s = -N s
        x=(1+q2)*s; f=(1-s)*(1-q2*s); Df=N*s*((1-q2*s)+q2*(1-s)); b=1+m*d; H=m+c*b*x; K=1; y=0
        U=(-n**3*(3*n-2)*(n+1)**4*d*b**3*x**4-4*n*n*(n+1)**2*b*b*((n+1)*(3*n-2)*m*d-n*n)*x**3
           +4*(n+1)*b*(m*(n-2)*(n-4)*(n+1)*(m+n*n)*d+4*n*(2*n*n-3*n+4)*m+n*n*(n-2)*(n-4)*(n+1))*x*x
           -16*m*((n+1)*m*(3*n*n*(n-2)-4*m)*d+3*n*(n-4)*m+3*n*n*(n+1)*(n-2))*x+64*m**3+16*n*(n+2)*m*m)
        V=f*U/(64*H*H)                                        # r^2 V_S-
        g=F(n,2)-1-N*c*b*x/H; Dg=N*N*c*b*x/H-N*(c*b*x/H)**2*N  # r h'/h and its D
        rS=f*g+l*(1-s); DrS=Df*g+f*Dg+l*N*s
        Vt=V+f*(DrS-rS)-rS**2                                # r^2 (V + f S' - S^2), since r^2 S' = D(rS) - rS
        om=c*b*x/H; C=l*(l*s*(1-q2)/(1-q2*s)+2*N*s-2*N*om*((l-1)/n+s)) if s<1 else None
        assert Vt==f*C,(n,l,q2,s); assert C>=0; assert (C==0)==(q2==1),(n,l,q2); cnt+=1; ext+=q2==1; neg+=V<0; done+=1
        if q2==1:                                             # control: change the second part of S by 1 percent
            chg=lambda z:V+f*(Df*g+f*Dg+z*l*N*s-f*g-z*l*(1-s))-(f*g+z*l*(1-s))**2
            assert chg(1)==0; bad+=min(chg(F(99,100)),chg(F(101,100)))<0
assert neg>0 and bad==ext>0
print('identity and sign exact at',cnt,'points, n=2..13;',ext,'extremal points with C = 0')
print('controls: V_S- itself is negative at',neg,'points; with l(1-s) changed by +1 or -1 percent the sign fails at',bad,'of',ext,'extremal points')
print('RESULT ALL CHECKS PASSED')
