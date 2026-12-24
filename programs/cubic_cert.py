#!/usr/bin/env python3
"""Certified sign of the cubic coefficient at the bifurcation point of the static black holes of Einstein-Weyl gravity.

phi: static spherical spin-2 mode of Schwarzschild in the master variable, x = r/r_h, mu = (m r_h)^2, f = 1-1/x, A = mu x^3+1:
    (f phi')' = V phi/x^2,  V = 1/x + mu x^2 - 12 mu x^2/A + 6 mu x^2 (3-2x+mu x^4)/A^2,  phi(1) = 1, regular at x = 1.
Checked: (1) the critical value mu* lies in [MU1, MU2] (the regular solution goes to -infinity at MU1, to +infinity at MU2);
(2) enclosures of
    I3 = int_1^oo { phi^3/x + 6 al phi^2 A/x^3 + f [6 al phi'^2 + 6 phi phi'^2 x^2/A + 72 mu al phi phi' x^2/A] } dx,  al(x) = int_x^oo phi' x^2/A,
    J  = int_1^oo V_mu phi^2/x^2 dx,   and of the slope  D = -(2/3) J/I3  of the second branch, d as a function of S.
Ball arithmetic (Arb through python-flint). Taylor steps; remainders by Cauchy's estimate on a disc, with bounds of the coefficients on its circle.
"""
import sys, time
from flint import arb, acb, arb_series, ctx
ctx.prec=220; N=60; ctx.cap=N+1
def ser(l): return arb_series(l,N+1)
def polys(x0,mu):
    x=ser([x0,1]); A=mu*x*x*x+1
    return x,A
def Vof(x,mu):
    A=mu*x*x*x+1; return 1/x+mu*x*x-12*mu*x*x/A+6*mu*x*x*(3-2*x+mu*x*x*x*x)/(A*A)
def Vmu(x,mu):
    A=mu*x*x*x+1; X3=x*x*x
    # derivative of V with respect to mu
    n=3-2*x+mu*x*x*x*x
    return x*x-12*x*x/A+12*mu*x*x*X3/(A*A)+6*x*x*n/(A*A)+6*mu*x*x*x*x*x*x/(A*A)-12*mu*x*x*n*X3/(A*A*A)
def circ(fun,x0,R,k=48):
    """upper bound of |fun| on the circle |x-x0| = R (fun analytic in the disc: maximum principle)"""
    m=arb(0); pi=arb.pi()
    for i in range(k):
        t=(arb(2*i+1)/k*pi)+arb(0,1)*(pi/k)*arb('1.0000001'); c,s=t.cos(),t.sin()
        v=fun(acb(x0+R*c,R*s)); m=m.max(abs(v))
    return arb(m.upper())
def nonzero(mu,x0,R): # x and A have no zero in the disc: |x-x0|<=R
    if not (x0-R>0): raise ValueError
    # zeros of A: -mu^(-1/3), mu^(-1/3) e^{+-i pi/3}
    c=(-(mu.log())/3).exp(); d=((x0-c/2)**2+(c*arb(3).sqrt()/2)**2).sqrt()
    if not (d>R): raise ValueError
def step(state,x0,h,R,mu,quad):
    """state = (phi, phi', alh, Ia, Ib, Ic, J) at x0 -> x0+h. alh = int_1^x k, k = phi' x^2/A.  I3 = Ia + a0 Ib - Ic with a0 = al(1)."""
    p0,d0,al,Ia,Ib,Ic,J=state; nonzero(mu,x0,R); x,A=polys(x0,mu); first=(x0==1)
    P2=[c for c in (x*x*(x-1)*A*A).coeffs()]; P1=[c for c in (x*A*A).coeffs()]; P0=[c for c in (A*A*A-12*mu*x*x*x*A+6*mu*x*x*x*(3-2*x+mu*x*x*x*x)).coeffs()]
    if first: P2[0]=arb(0)
    c=[p0]+([] if first else [d0])
    while len(c)<=N:
        n=len(c)-(1 if first else 2); s=arb(0)
        for k in range(len(P2)):
            j=n-k+2
            if 2<=j<len(c): s+=P2[k]*(j*(j-1))*c[j]
        for k in range(len(P1)):
            j=n-k+1
            if 1<=j<len(c): s+=P1[k]*j*c[j]
        for k in range(len(P0)):
            j=n-k
            if 0<=j<len(c): s-=P0[k]*c[j]
        q=(P2[1]*n+P1[0])*(n+1) if first else P2[0]*(n+2)*(n+1)
        c.append(-s/q)
    # bounds on the disc
    if first:
        g=circ(lambda z:Vof(z,mu)/(z*z),x0,R); ps=((x0+R)*g*R).exp()*abs(p0); ds=(x0+R)*g*ps
    else:
        a=circ(lambda z:1/(z*(z-1)),x0,R); b=circ(lambda z:Vof(z,mu)/(z*(z-1)),x0,R)
        K=(1+a).max(b).max(arb(1)); Y=abs(p0).max(abs(d0)); K=1+a+b; ps=Y*(K*R).exp(); ds=ps
    ks=circ(lambda z:z*z/(mu*z*z*z+1),x0,R); ks1=ks*ds; als=abs(al)+R*ks1; xm=x0+R; xl=x0-R
    th=h/R; tail=lambda sup:arb(0,1)*arb((sup*th**(N+1)/(1-th)).upper())
    phi=ser(c); dphi=phi.derivative(); hp=ser([h]) 
    ev=lambda s,sup:sum((s[i]*h**i for i in range(N)),arb(0))+arb(0,1)*arb((sup*th**N/(1-th)).upper())
    integ=lambda s,sup:sum((s[i]*h**(i+1)/(i+1) for i in range(N)),arb(0))+arb(0,1)*arb((h*sup*th**N/(1-th)).upper())
    k=dphi*x*x/A; alser=k.integral()+al; f=1-1/x
    out=[ev(phi,ps),ev(dphi,ds),al+integ(k,ks1)]
    if quad:
        iA=circ(lambda z:1/(mu*z*z*z+1),x0,R); fs=1+1/xl
        ga=phi*phi*phi/x+6*f*phi*dphi*k; sa=ps**3/xl+6*fs*ps*ds*ks1
        gb=6*(phi*phi*A/(x*x*x)+f*dphi*dphi+12*mu*f*phi*k); sb=6*(ps*ps*(mu+1/xl**3)+fs*ds*ds+12*mu*fs*ps*ks1)
        gc=alser*gb; gj=Vmu(x,mu)*phi*phi/(x*x); sj=circ(lambda z:Vmu(z,mu)/(z*z),x0,R)*ps*ps
        out+=[Ia+integ(ga,sa),Ib+integ(gb,sb),Ic+integ(gc,als*sb),J+integ(gj,sj)]
    else: out+=[Ia,Ib,Ic,J]
    return tuple(out)
def run(mu,X,quad):
    z=arb(0); st=(arb(1),z,z,z,z,z,z); x=arb(1); h=arb(1)/10; st=step(st,x,h,arb(1)/2,mu,quad); x=x+h
    while x<X:
        h=arb(((x-1)*arb(3)/20).min(x*arb(6)/100).mid()); R=3*h   # small h: ball recursion stays stable
        if x+h>X: h=X-x
        st=step(st,x,h,R,mu,quad); x=x+h
    return st
def Vpos(X,mu):
    """V/x^2 >= mu - 12 mu/(mu x^3) - 12 mu x/(mu x^3)^2 >= mu/2 for x >= X"""
    return mu-12/X**3-12/(mu*X**5)>mu/2
def bracket(m1,m2,X):
    ok=True
    for m,s in ((m1,-1),(m2,1)):
        st=run(m,X,False); ok=ok and Vpos(X,m) and (s*st[0]>0) and (s*st[1]>0)
    return bool(ok)
def main(m1s,m2s,X1=20,X0=9):
    t=time.time(); m1,m2=arb(m1s),arb(m2s); b=bracket(m1,m2,arb(X1)); print('(1) mu* in [%s, %s]:'%(m1s,m2s),b)
    mu=arb((m1+m2).mid()/2)+arb(0,1)*arb(((m2-m1)*arb('0.5000001')).upper()); 
    if not(mu.contains(m1) and mu.contains(m2)): print('ball error'); return False
    X=arb(X0); p,d,al,Ia,Ib,Ic,J=run(mu,X,True)
    ok=b and Vpos(X,mu) and p>0 and d<0
    # tail: for mu = mu*, phi > 0 > phi' beyond X; int phi <= 2|phi'(X)|/mu, |al| <= phi/(mu X), x^2/A <= 1/(mu X)
    D=abs(d); at=p/(mu*X); i1=2*D/mu; i2=p*i1
    t3=p*i2/X+6*at*i2*(mu+1/X**3)+(6*at+6*p/(mu*X))*(2*D)*p+72*at*p*p/X   # |phi'| <= 2 D: f phi' increases to 0 and f >= 1/2
    tj=i2*2
    a0=al+arb(0,1)*arb(at.upper()); I3=Ia+a0*Ib-Ic+arb(0,1)*arb((t3+abs(at)*0).upper()); JJ=J+arb(0,1)*arb(tj.upper())
    sl=-(arb(2)/3)*JJ/I3
    print('phi(%s) = %s, al(1) = %s'%(X0,p.str(6),a0.str(8))); print('(2) I3 =',I3.str(10),' J =',JJ.str(10),' slope dd/dS =',sl.str(8))
    r=bool(ok and I3>0 and JJ>0 and sl<arb(-1)/2); print('CLAIMS I3 > 0, slope < -1/2:',r)
    print('control (must be False): bracket shifted by 1e-3:',bracket(m1+arb('0.001'),m2+arb('0.001'),arb(X1)),'; I3 > 0.17:',bool(I3>arb('0.17')))
    print('seconds %.2f'%(time.time()-t)); return r
if __name__=='__main__':
    a=sys.argv[1:] or ['0.76765705009205','0.76765705009215']; X1=int(a[2]) if len(a)>2 else 18
    sys.exit(0 if main(a[0],a[1],X1) else 1)
