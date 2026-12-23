# U(c,delta) = sum_l (2l+1) A_l^3, A_l = int_0^inf cos(delta d) f_l(d)^2 dd, f_l = f_l^c radial functions of K_c = sin(c r)/(c sinh r). Program 1: residues.
# f_l sinh d prod sqrt(c^2+k^2) = p_l(coth d) sin(cd)/c + q_l(coth d) cos(cd), so f_l^2 cos(delta d) is a sum of P(coth d) e^{ixd}/sinh^2 d with x = delta, delta+2c, delta-2c, and
# int over R+i0 = 2 pi i Res_0/(e^{pi x}-1). Residues are exact rationals; only pi and exp are balls.
# U<0 with 0<delta<2c: for a=b+delta and b large the 10j symbol (p12; a,a,a; b,b,b; c,c,c) is negative for some p12 in (0,3b), all tetrahedron inequalities strict.
from fractions import Fraction as F
from flint import arb, fmpq, fmpq_poly, ctx
import time,sys; t0=time.time(); ctx.prec=600
def fq(x): return fmpq(x.numerator,x.denominator)
def polys(c,L):
    z=fmpq_poly([0,1]); p=[fmpq_poly([1]),z]; q=[fmpq_poly([0]),fmpq_poly([-1])]
    for l in range(1,L): p.append((2*l+1)*z*p[l]-fq(c*c+l*l)*p[l-1]); q.append((2*l+1)*z*q[l]-fq(c*c+l*l)*q[l-1])
    return p,q
def rho(x,n):      # Res_{d=0} coth^k(d) e^{ixd}/sinh^2 d, k<=n, as (re,im): with s_k = Res coth^k e^{ixd}: s_{k+1}=s_{k-1}+rho_{k-1}, rho_k=(ix/(k+1)) s_{k+1}
    x=fq(x); s=[(fmpq(0),fmpq(0)),(fmpq(1),fmpq(0))]; r=[]
    for k in range(n+1):
        if k>0: s.append((s[k-1][0]+r[k-1][0],s[k-1][1]+r[k-1][1]))
        a,b=s[k+1]; y=x/(k+1); r.append((-y*b,y*a))
    return r
def table(c,de,L):
    p,q=polys(c,L); xs=[de+2*c,de-2*c,de]; R=[rho(x,2*L+1) for x in xs]; E=[1/((arb.pi()*arb(fq(x))).exp()-1) for x in xs]; A=[]; nr=F(1)
    for l in range(L+1):
        if l: nr*=c*c+l*l
        P=p[l]; Q=q[l]; al=(P*P*fq(1/(c*c))+Q*Q)/2; be=(Q*Q-P*P*fq(1/(c*c)))/4; ga=P*Q*fq(1/c); tot=arb(0)
        for (sgn,r,e) in ((1,R[0],E[0]),(-1,R[1],E[1]),(0,R[2],E[2])):
            u,v=(be,-ga*sgn/2) if sgn else (al,fmpq_poly([0])); ii=fmpq(0)
            for k in range(2*l+1): ii+=u[k]*r[k][1]+v[k]*r[k][0]
            tot+=-2*arb.pi()*arb(ii)*e
        A.append(tot/2/arb(fq(nr)))
    return A
L=40; ok=True
for c,de,want in ((F(5,2),F(24,5),-1),(F(3),F(57,10),-1),(F(4),F(15,2),-1),(F(2),F(37,10),1),(F(5,2),F(1),1)):
    A=table(c,de,L); t=[(2*l+1)*A[l]**3 for l in range(L+1)]; U=sum(t,arb(0)); tail=arb(1)/(16*L**4)     # |A_l| <= I_l < 1/(l(2l+1))
    sign=-1 if U+tail<0 else (1 if U-tail>0 else 0); ok&=(sign==want)
    print('c=%s delta=%s'%(c,de),'A_0..A_3',[a.str(6,radius=False) for a in A[:4]],'U =',U.str(9),'tail <',tail.str(3,radius=False),{-1:'NEGATIVE',1:'POSITIVE (control)',0:'UNDECIDED'}[sign])
print('RESULT limit sum by residues:','all signs certified, U(5/2,24/5) < 0' if ok else 'FAILED','(%.1f s)'%(time.time()-t0)); sys.exit(0 if ok else 1)
