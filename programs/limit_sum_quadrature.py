# The same sum U(c,delta), program 2: no residues. Trapezoid rule for A_l = int_0^inf cos(delta d) f_l(d)^2 dd in ball arithmetic with a proved error bound:
# the integrand is even and analytic for |Im d|<pi/2, |f_l(x+iy)| <= e^{c|y|}/cos y * x/sinh x, int (x/sinh x)^2 dx over R = pi^2/3; f_l from the three-term recurrence.
from fractions import Fraction as F
from flint import arb, ctx
import sys,time; t0=time.time(); L=24; D=24
def B(x): return arb(x.numerator)/arb(x.denominator)
def run(c,de):
    ctx.prec=700; C=B(c); De=B(de); h=arb(1)/8; r=[(C*C+k*k).sqrt() for k in range(L+2)]; A=[arb(0)]*(L+1); A[0]=h/2
    for n in range(1,8*D+1):
        d=h*n; sh=d.sinh(); co=d.cosh()/sh; f=[(C*d).sin()/(C*sh)]; f.append((co*f[0]-(C*d).cos()/sh)/r[1]); w=h*(De*d).cos()
        for l in range(1,L): f.append(((2*l+1)*co*f[l]-r[l]*f[l-1])/r[l+1])
        for l in range(L+1): A[l]+=w*f[l]*f[l]
    y=arb(6)/5; e1=arb.pi()**2/3*((De+2*C)*y).exp()/y.cos()**2/((2*arb.pi()*y/h).exp()-1); e2=8*arb(D)**2*(-2*arb(D)).exp(); e=arb(0,(e1+e2).upper())
    A=[a+e for a in A]; U=sum(((2*l+1)*A[l]**3 for l in range(L+1)),arb(0)); return A,U,arb(1)/(16*L**4),e1+e2
ok=True
for c,de,want in ((F(5,2),F(24,5),-1),(F(3),F(57,10),-1),(F(4),F(15,2),-1),(F(2),F(37,10),1),(F(5,2),F(1),1)):
    A,U,tail,e=run(c,de); sign=-1 if U+tail<0 else (1 if U-tail>0 else 0); ok&=(sign==want)
    print('c=%s delta=%s'%(c,de),'A_0..A_3',[a.str(6,radius=False) for a in A[:4]],'U =',U.str(9),'tail <',tail.str(3,radius=False),'quadrature error < %.0e'%float(e),{-1:'NEGATIVE',1:'POSITIVE (control)',0:'UNDECIDED'}[sign])
print('RESULT limit sum by quadrature:','all signs certified, U(5/2,24/5) < 0' if ok else 'FAILED','(%.1f s)'%(time.time()-t0)); sys.exit(0 if ok else 1)
