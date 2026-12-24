# exact check of (1)-(4), (6) and of the g-identity at random rational points
from fractions import Fraction as F
import random, sys
random.seed(4); ok=True
def r_(): return F(random.randint(-40,40),random.randint(1,17))
for _ in range(400):
    # data: r, X, X', r' (s>0), q ; p from e3
    r=abs(r_())+F(1,7); X=abs(r_())+F(1,5); X1=r_(); r1=abs(r_())+F(1,9); q=r_()
    if X1==0: continue
    H,H1=-X,-X1
    p=(6*(H1*r*r1+3*H*r1**2+r**2)+q*q/2-2*q)/H1
    r2=(q*r/6-X1*r1)/X; X2=2-q; q2=6*(r*r2-2*r1**2)          # e2, definition, e1
    sg=r1/r; h=r*r*X; f=X*r1**2/r**2; G=(2*r*r1*X+r*r*X1)/r**2; xi=sg*G; Q=q-6*xi; B=1-f-xi; N=3*f-1+B; y=p/sg+q; z_=xi/f
    # derivatives along z
    df=X1*r1**2/r**2+2*X*r1*r2/r**2-2*X*r1**3/r**3; sg1=r2/r-r1**2/r**2
    G1=2*(r1*r1*X+r*r2*X+r*r1*X1)/r**2-4*r1**2*X/r**2+X2; xi1=sg1*G+sg*G1; Q1=p-6*xi1; B1=-df-xi1; y1=q2/sg-p*sg1/sg**2+p
    c=[N==-X1*sg, df/sg==1-f-B+Q/3, B1/sg==-2*B+N*Q/(6*f), Q1/sg==y-12*B+(1+N/f)*Q, y1/sg==(6*r*r+q-y)*Q/(6*f), 6*r*r1-p==sg*(6*r*r+q-y), f*(1+z_)==1-B, N/f==2-z_]
    if B!=0:
        w=Q/B; u=y/B; th=4-w; om=(Q1*B-Q*B1)/B**2/sg; ud=(y1*B-y*B1)/B**2/sg
        c+=[N*u==6*r*r-th*(2-N)+B*th*th/2, om==u-12+(3+N/f)*w-N*w*w/(6*f), ud==2*u-w*(1+u/2)+w/(6*f)*(6*r*r+6+u-(6-w+2*u)*B)]
        if N!=0: c.append(om==(6*(r*r-4*f)+w*(2-4*B+w*B/2+N*N/f))/N+2*w-N*w*w/(6*f))
        K1=(18-2*w-(30-5*w)*B)/(6*(1-B)) if B!=1 else None
        # g-identity: replace ups by 12-2w in the right sides (B,w,f free)
        if K1 is not None:
            U=12-2*w; g1=2*U-w*(1+U/2)+w/(6*f)*(6*r*r+6+U-(6-w+2*U)*B)+2*(U-12+(3+N/f)*w-N*w*w/(6*f))
            c.append(g1==24-9*w+w*w+w*((1+z_)*K1-(z_-2)*(2-w/3))+w*r*r/f)
    ok&=all(c)
    if not all(c): print(c); break
    D=y-12*B; chi=Q/f; U=24*xi+12*f-D; Dd=(y1-12*B1)/sg; chd=(Q1*f-Q*df)/f**2/sg; Ud=(24*xi1+12*df)/sg-Dd
    ok&=(Dd==24*B+chi/6*(6*r*r+18-42*f-30*B+Q-D)) and (chd==D/f+chi*(5-2*(1-B)/f-chi/3))
    # U. at U=0: general expression minus the terms proportional to U
    U0=24-24*f-36*xi+chi*(2+3*xi-r*r-8*f-chi*f/6); ok&=(Ud-U0==-U*chi/6)
    D1=12*B1-y1; aQ=-Q
    e5=-24*sg*B+(aQ/X)*(r*r/sg+2*X1-p/(6*sg*sg)); ok&=(D1==e5)
    XQ=(X1*Q/r+X*Q1/r-X*Q*r1/r**2); ok&=(XQ==(X/r)*sg*(y-12*B))
print("RESULT identities","PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
