"""Exact check (rational arithmetic, no rounding) of the algebraic identities used in the proof that l = 2 decides.
At a point r0 = 1/t^... every function is replaced by its value and its logarithmic derivative r d/dr, so each identity is one
between rational numbers; it is tested at random rational values of all parameters.  A wrong sign in one term is tested too (control)."""
from fractions import Fraction as F
import random, sys
random.seed(20261224)
def rnd(a=1,b=50): return F(random.randint(a,b),random.randint(a,b))
def one(control=False):
    n=random.randint(5,14); N=n-1; lp=random.randint(3,12); de=lp-2
    s=F(random.randint(1,98),99); B=1+rnd(); Bp=B/(1+rnd()); w=B*s/(1+B*s); wp=Bp*s/(1+Bp*s); j=1/(1+B*s)
    x,q=rnd(),rnd(); L=rnd()                       # L = lambda r^2 at the point; r d/dr L = 2 L, r d/dr s = -N s
    f=1-L-x*s+q*s*s; rf=-2*L+N*x*s-2*N*q*s*s
    if f==0: return True
    p,dp=rnd(),rnd()-1                             # p and r p' at the point, arbitrary
    ka=F(2*(n+1),n); kp=F(lp*(lp+N),n)
    def C(kappa,ww,P,rP): return kappa*(n-2*N*ww)+rP-N*P+2*N*ww*P-P*P/f
    Y=n+1-n*p; calE=C(ka,w,2*p,2*dp)/2
    beta=(B/Bp-1)/de; bh=beta*rnd(1,9)/10          # any number bh
    T0=beta*Y*j-1; T=bh*Y*j-1
    dj=j*N*B*s*j                                   # r d/dr j
    dT=bh*(-n*dp*j+Y*dj)
    G=T/(lp+N); dG=dT/(lp+N); D=1+de*G
    Pt=lp*p/D; dPt=lp*dp/D-lp*p*de*dG/D**2
    lhs=C(kp,wp,Pt,dPt)/lp
    g=bh*j; e1=p*p/f
    S2=g*((n+1)**2*(1-p)-N*j*p*Y+2*(n+1)*e1)-(n+3)*e1
    SA=(g*Y)**2-e1
    if control: S2+=e1/1000
    rhs=F(de,1)/(D*D*(lp+N))*(S2+de*SA+(n+1)*calE*(g+F(1,de)))+2*N*wp/n*de/D*(T0-T)
    ok=lhs==rhs
    # the barrier f/zeta with b=N/(n+1)
    b=F(N,n+1); c=rnd()-1; ze=1-b*L-c*s; dz=-2*b*L+N*c*s
    if ze!=0:
        pb=f/ze; dpb=rf/ze-f*dz/ze**2
        E2=C(ka,w,2*pb,2*dpb)/2
        D0=2*n*x-(n+1)*c
        Z=-F(2*N*(n+1),n)*B*ze**2+2*N*B*f*ze+(1+B*s)*ze*(D0-(3*n-1)*q*s)-(n+1)*c*(1+B*s)*f
        ok=ok and E2==s*Z*j/ze**2
        co=[2*N*B*b/n, None]
    # T_hat as a deviation: S2 = T{4+N(1-pj)} + (e1-1)K - N(1-bh)pj
    K=2*(n+1)*g-(n+3)
    ok=ok and S2-(F(1,1000)*e1 if control else 0)==T*(4+N*(1-p*j))+(e1-1)*K-N*(1-bh)*p*j
    # equation for T along solutions (calE=0)
    dps=dp-calE
    ok=ok and bh*(-n*dps*j+Y*dj)==N*j*(T+1-bh)-2*n*g*(e1-1)
    return ok
good=sum(one() for _ in range(400)); bad=sum(one(True) for _ in range(50))
print("identities true at",good,"of 400 random rational points; control with one altered term true at",bad,"of 50")
if good!=400 or bad>2: print("RESULT identities FAILED"); sys.exit(1)
print("RESULT identities OK")
