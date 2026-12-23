"""Program 4 (exact rational arithmetic, Python standard library only): the formulas between the metric and the master variable.
u = r^(n/2-1) H Phi, time dependence e^(sig t).  At random rational data the gauge-invariant variables built from
Om = r u (covariant formulas of Kodama-Ishibashi, themselves verified in check_einstein.py) are compared with
  2H r^(n-2) F            = k^2 u/(n r) + f u'
  2H r^(n-2) (F^t_t - 2F) = -{ (2 sig^2 r/f + k^2/r + r V1/f) u + f u' [n+2 - r f'/f + 2 r h'/h] }
  2H r^(n-2) (F^r_r - 2F) = +{ (2 sig^2 r/f - k^2/r + r V1/f) u + f u' [2-n - r f'/f + 2 r h'/h] }
  H r^(n-2) F_rt          = sig { u (1 - r f'/(2f)) + r u' }
and the bracket [n+2 - r f'/f + 2 r h'/h] is checked to tend to 2(n-1) at infinity (AdS).
Then the inversion formula (Lemma 2)
  k^2 u = n^2 r^(n-1) [ f F^r_r - 2 r f F' + (2H/n) F ]
is tested, with F' computed from the master equation.  Control: the formula with H/n in place of 2H/n must fail."""
from fractions import Fraction as F
import random
rnd=random.Random(5); q=lambda:F(rnd.randint(1,60),rnd.randint(1,25)); cnt=0; bad=0
def data(n,K,lam,M2,k2,r):
    x=M2/r**(n-1); f=K-lam*r*r-x; rf=-2*lam*r*r+(n-1)*x; m=k2-n*K; c=F(n*(n+1),2); H=m+c*x; rh=F(n,2)-1-(n-1)*c*x/H
    return x,f,rf,H,rh,f*k2*(2*m-(n+1)*(n-2)*x)/(2*r*r*H)
for n in range(2,14):
    for K in (1,0,-1):
        for _ in range(8):
            lam=q()*rnd.choice([1,-1]); M2=q(); k2=n+q(); r=q(); sg=q(); u=q(); u1=-q(); x,f,rf,H,rh,V1=data(n,K,lam,M2,k2,r)
            if f==0 or H==0: continue
            u2=((V1+sg*sg)*u/f-rf/r*u1+2*f*rh/r*u1)/f
            Om,O1,O2=r*u,u+r*u1,2*u1+r*u2
            Ft=((2*H-n*rf)*Om+2*n*r*f*O1)/(4*n*r*r*H); Ttt=-(sg*sg*Om/f+f*O2)/2
            Ftt=Ttt/H-(n-2)*Ft; Frr=-Ttt/H-(n-2)*Ft; Frt=sg*(O1-rf/(2*r*f)*Om)/H
            assert 2*H*Ft==k2*u/(n*r)+f*u1
            assert 2*H*(Ftt-2*Ft)==-((2*sg*sg*r/f+k2/r+r*V1/f)*u+f*u1*(n+2-rf/f+2*rh))
            assert 2*H*(Frr-2*Ft)==((2*sg*sg*r/f-k2/r+r*V1/f)*u+f*u1*(2-n-rf/f+2*rh))
            assert H*Frt==sg*(u*(1-rf/(2*f))+r*u1); cnt+=1
            # Ft = r^(n-2) F; Z = 2 H Ft = k2 u/(n r) + f u1; r H' = -(n-1) c x
            Z=2*H*Ft; Z1=k2*u1/(n*r)-k2*u/(n*r*r)+rf/r*u1+f*u2; Hp=-(n-1)*F(n*(n+1),2)*x/r
            Ft1=(Z1-2*Hp*Ft)/(2*H); rF1=r*Ft1-(n-2)*Ft          # r^(n-2) r F'
            inv=lambda c:f*Frr-2*f*rF1+c*H/n*Ft                    # r^(n-2) times the bracket
            assert k2*u==n*n*r*inv(2); bad+=k2*u!=n*n*r*inv(1)
    r=F(10**9); x,f,rf,H,rh,V1=data(n,1,F(-1),F(3),F(3*n),r); assert abs(n+2-rf/f+2*rh-2*(n-1))<F(1,10**6)
assert bad==cnt
print('formulas for F, F_ab and the inversion formula exact at',cnt,'random data sets, n=2..13; the limit 2(n-1) is confirmed')
print('control: the changed inversion formula fails at',bad,'of',cnt)
print('RESULT ALL CHECKS PASSED')
