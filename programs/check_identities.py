# exact check of the identities of README.md at random rational points, with a control
from fractions import Fraction as F
import random, sys
random.seed(3)
def r(a=1,b=40): return F(random.randint(a,b),random.randint(7,45))
def run(bad=0):
    ok=0
    for _ in range(200):
        n=F(random.randint(5,60)); N=n-1; be=r(); de=r()-r(); s=r(); L=r(); c=r()-r(); d=r()-r(); t=r()-r(); tp=r()-r()
        th=2/((n+1)*be); x=2*be-de*th; q=be**2+de; la=(1-be)**2+de*(1+th); b=N/(n+1); f=1-L-x*s+q*s**2
        A=2*(n+2)*be; e1=A*A-(n+1)*x*A-4*(n+2)*q; e2=la-(1+q-x)
        sg=1+n*be*s; h=1-be*s; j=1/sg; w=n*be*s/sg; p=h-sg*t/n
        e3=(h*h-f)-(L-de*s*(th+s))
        # r p' from r t' = tp : r s' = -N s
        rp=N*be*s+N*be*s*t-sg*tp/n
        C2=(n+1)/n*(n-2*N*w)+rp-N*p+2*N*w*p-2*p*p/f
        e4=n*C2+(sg*tp-N*t+2*n*(p*p/f-1))
        E=p*p/f; bh=r(); g=bh*j; i=1/bh-1
        S2=g*((n+1)**2*(1-p)-N*j*p*(n+1-n*p)+2*(n+1)*E)-(n+3)*E
        e5=n*sg*S2/bh-(t*((n*n+4*n-1)*sg-(n*n-1))+N*sg*t*t+(E-1)*(2*n*(n+1)-n*(n+3)*sg)-n*(n+3)*sg*i*E)
        e6=g*g*(n+1-n*p)**2-bh*bh*(1+t)**2
        y=1-b*L; z=y-c*s-d*s*s; rf=-2*L+N*x*s-2*N*q*s*s; rz=-2*b*L+N*c*s+2*N*d*s*s
        W=(n+1)*(1-(n-2)*be*s)*z*z+sg*(rf*z-f*rz-N*f*z-2*f)+2*N*n*be*s*f*z
        P=f/z; CP=(n+1)/n*(n-2*N*w)+(rf*z-f*rz)/z**2-N*P+2*N*w*P-2*P*P/f
        e7=W-sg*z*z*CP
        W1=2*(-c*(n+1-n*L)+y*(n*x-N*be*(1+L)))
        W2=(n+1)*c*c-N*c*x+2*be*c*((3*n-2)*L-2)+y*(2*n*be*x-(3*n-1)*q)-d*((3*n+1)-(3*n-1)*L)
        W3=2*(n+1)*c*d-(n+1)*(n-2)*be*c*c+2*N*q*c+n*N*be*c*x-n*(n+1)*be*q*y+be*d*((n*n+5*n-4)*L-(n*n-n+4))
        W4=(n+1)*d*d-2*(n+1)*(n-2)*be*c*d+N*q*d+2*n*N*be*x*d
        W5=-(n+1)*(n-2)*be*d*d-n*N*be*q*d+bad
        e8=W-s*(W1+s*(W2+s*(W3+s*(W4+s*W5))))
        ok+=all(v==0 for v in (e1,e2,e3,e4,e5,e6,e7,e8))
    return ok
a,b=run(),run(1)
print("identities hold at",a,"of 200 points; with one coefficient changed at",b)
print("RESULT identities","OK" if a==200 and b==0 else "FAILED"); sys.exit(0 if a==200 and b==0 else 1)
