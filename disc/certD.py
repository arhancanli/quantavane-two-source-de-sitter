# COMPUTER certificate: with five coefficients b_0..b_4 (q(v)=1+T(v-3/2), T real) the averaged 4D operator always has a zero Z != 0. python-flint balls.
# T>2: q(1)<0 gives a real zero (hand). T in [T1,2): Rouche at infinity (hand + constant Lam3). T=2 (a=0): one disc. T<=T1: chain of discs, 1/T used below T=-1.
from flint import arb,acb,acb_series,fmpq,ctx
import math
ctx.prec=220; ctx.cap=18; pi=arb.pi(); K=150; LEN=18
def coeffs(q,dq):
    A=[acb(0),acb(-pi.sqrt()/2*q(fmpq(3,2)))]; B=[acb(0),acb(0)]
    for k in range(2,K+1):
        v=fmpq(k+2,2); G=arb(v).gamma()/(arb(k+1).gamma()*arb(k-1).gamma()); Q=arb(q(v)); psi=lambda x:arb(x).digamma()
        A.append(acb(G*(Q*(psi(k+1)+psi(k-1)-psi(v)/2)-arb(dq(v))/2))); B.append(acb(G*Q))
    return A,B                                                             # F = -sum W^k (A_k - B_k ln W)
co=[coeffs(lambda v:fmpq(1),lambda v:fmpq(0)),coeffs(lambda v:v-fmpq(3,2),lambda v:fmpq(1))]
ab=[[(abs(a)+abs(b)*30).upper() for a,b in zip(*c)] for c in co]           # |ln W| <= 30 on every disc used
def taylor(w):                                                             # Taylor coefficients at w of F0,F1
    x=acb_series([w,1]); L=x.log(); out=[]
    k0=min(K,int(30+6*float(abs(w).mid())**0.6667*1.2+40))
    for A,B in co:
        a=acb_series([0]); b=acb_series([0])
        for k in range(k0,-1,-1): a=a*x+A[k]; b=b*x+B[k]
        s=b*L-a; out.append([s[j] for j in range(LEN)])
    return out,k0
def major(i,R,k0): s=arb(0); return sum((ab[i][k]*R**k for k in range(K+1)),arb(0)),sum((ab[i][k]*R**k for k in range(k0+1,K+1)),arb(0))+2*ab[i][K]*R**K
def disc(w,r,c0,c1):                                                       # one zero of c0 F0 + c1 F1 in |W-w|<r for every value of the balls c0,c1
    tt,k0=taylor(w); rho=abs(w).lower()/2; R=abs(w)*3/2; bnd=[major(i,R,k0) for i in (0,1)]
    c=[c0*tt[0][j]+c1*tt[1][j] for j in range(LEN)]; M=abs(c0)*bnd[0][0]+abs(c1)*bnd[1][0]; tl=abs(c0)*bnd[0][1]+abs(c1)*bnd[1][1]
    x=arb(r)/rho; rem=M*x**LEN/(1-x)+tl*2                                   # Cauchy remainder and cut series tail
    lhs=abs(c[0])+sum((abs(c[j])*arb(r)**j for j in range(2,LEN)),arb(0))+rem
    return bool(lhs<abs(c[1])*r), c
def newton(w,c0,c1,n=8):
    for _ in range(n):
        tt,_k=taylor(w); f=c0*tt[0][0]+c1*tt[1][0]; g=c0*tt[0][1]+c1*tt[1][1]; w=w-f/g; w=acb(w.real.mid(),w.imag.mid())
    return w
def chain(par,s0,s1,w):                                                    # cover parameter interval [s0,s1] (either direction)
    s=s0; step=(s1-s0)/40; cnt=0; path=[]
    while (s1-s)*(s1-s0)>0:
        st=step if abs(step)<abs(s1-s) else s1-s
        while True:
            mid=s+st/2; c0,c1=par(arb(mid)); wc=newton(w,c0,c1,3); C0,C1=par(arb(mid,abs(st)/2*1.0000001)); az=float(abs(wc).mid()); im=float(wc.imag.mid())
            for f in (.03,.06,.1,.015):
                r=f*az
                if r<.95*im and disc(wc,r,C0,C1)[0]: break
            else: 
                st/=2; assert abs(st)>1e-7; continue
            break
        s+=st; w=wc; cnt+=1; step=st*1.5; path.append((round(s,4),round(float(w.real.mid()),2),round(float(w.imag.mid()),2),round(r,2)))
    print("covered",s0,"->",s1,"discs",cnt,"path",path[::max(1,cnt//5)],path[-1]); return w
w0=newton(acb(-17.54,2.62),arb(1),arb(0)); print("T=0 zero W =",w0.str(12,radius=False),"Z =",(w0*4*(pi/24).sqrt()).str(8,radius=False),"(paper Figure 3a: about -25.5 + 3.8 i)")
# large zero: u=1/W, F = eta-12 q0 u^2+1440 q(-1) u^4+R, |R|<=Lam5|u|^5 on |arg W|<=2pi/3; eta=1-T/2, |q0|=3T/2-1, |q(-1)|=5T/2-1<=4 for T1<=T<2.
# Rouche on |u-u0|=|u0|/2, u0^2=-eta/(12|q0|): |12 q0 (u^2-u0^2)| >= 9|q0||u0|^2 must exceed 5760 (1.5|u0|)^4 + Lam5 (1.5|u0|)^5; both sides monotone in T.
def f5(t):                                                                 # |Gamma(7+it)Gamma(5+it)Gamma(-3/2-it/2)|(1+2|3+it/2|) e^{2 pi t/3}
    s=arb.pi()*t; a=(2*s*(-s).exp()/(1-(-2*s).exp())) if t>arb(.02) else arb(1); m=lambda k:(k*k+t*t).sqrt()
    return a*(m(1)*m(2)*m(3)*m(4))**2*m(5)*m(6)*(pi/(s/2).cosh()).sqrt()*4/(m(1)*m(3))*(1+2*(9+t*t/4).sqrt())*(2*s/3).exp()
n=2400; H=60/n; Lam5=sum((f5(arb((i+.5)*H,.5001*H)) for i in range(n)),arb(0))*H/pi*arb(1.0001)
T1=1.996; q0=3*arb(T1)/2-1; u0=((1-arb(T1)/2)/(12*q0)).sqrt(); L=9*q0*u0**2; Rr=5760*(1.5*u0)**4+Lam5*(1.5*u0)**5
print("Lam5(2pi/3) <=",Lam5.upper().str(6),"u0",u0.str(6),"sides",L.str(6),Rr.str(6),"far zone T in [%s,2) certified:"%T1,bool(Rr<L))
one=arb(1); chain(lambda T:(one,T),0.0,T1,w0); wm=chain(lambda T:(one,T),0.0,-1.0,w0); chain(lambda S:(-S,one),1.0,0.0,wm)       # last: F1 - S F0, S=-1/T in [0,1]
for st in ((-40,3),(-60,4),(-50,10),(-30,2),(-20,8),(-80,6),(-12,2),(-35,12)):
    try:
        w=newton(acb(*st),one,arb(2),25); a=float(abs(w).mid()); im=abs(float(w.imag.mid()))
        if 1<a<120 and im>.02*a and disc(w,.01*a,one,arb(2))[0]: print("T=2 (a=0): zero at W =",w.str(10,radius=False)); break
    except Exception: pass
else: print("T=2: no disc found")
