#!/usr/bin/env python3
"""Second, independent check of cubic_cert.py: own interval arithmetic on Python integers, first order system, Picard boxes for the Taylor remainder.
No code or library in common with cubic_cert.py. System on x > 1 (f = 1-1/x, A = mu x^3+1):
  phi' = v x/(x-1), v' = U phi, U = V/x^2, al' = k = phi' x^2/A, and the integrands of I3 and J.
Start: Taylor polynomial at the regular singular point x = 1 with a bound of the error from its residual."""
import sys, time
from fractions import Fraction as Fr
P=260; ONE=1<<P
class I:
    __slots__=('a','b')
    def __init__(s,a,b): s.a=a; s.b=b
    def __add__(s,o): return I(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return I(s.a-o.b,s.b-o.a)
    def __neg__(s): return I(-s.b,-s.a)
    def __mul__(s,o):
        p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(p)>>P,-((-max(p))>>P))
    def inv(s):
        if s.a<=0<=s.b: raise ZeroDivisionError
        n=ONE*ONE; return I(n//s.b,-((-n)//s.a))
    def __truediv__(s,o): return s*o.inv()
    def mag(s): return max(abs(s.a),abs(s.b))
def q(x):
    x=Fr(x); n=x.numerator<<P; return I(n//x.denominator,-((-n)//x.denominator))
def hull(x,y): return I(min(x.a,y.a),max(x.b,y.b))
def inside(x,y): return y.a<x.a and x.b<y.b
Z=I(0,0); E1=q(1)
def mul(a,b,n):
    r=[]
    for k in range(n):
        lo=hi=0
        for i in range(max(0,k-len(b)+1),min(k+1,len(a))):
            t=a[i]*b[k-i]; lo+=t.a; hi+=t.b
        r.append(I(lo,hi))
    return r
def add(*s):
    n=max(map(len,s)); return [sum(((t[i] if i<len(t) else Z) for t in s),Z) for i in range(n)]
def sc(c,a): c=q(c); return [c*t for t in a]
def sinv(a,n):
    r=[a[0].inv()]
    for k in range(1,n):
        t=Z
        for i in range(1,min(k+1,len(a))): t=t+a[i]*r[k-i]
        r.append(-(t*r[0]))
    return r
def coeffs(x0,mu,n):
    """Taylor series in t (x = x0+t) of g = x/(x-1), U = V/x^2, Um = V_mu/x^2, x, 1/x, A, 1/A"""
    x=[x0,E1]; x2=mul(x,x,3); x3=mul(x2,x,4); A=[mu*c for c in x3]; A[0]=A[0]+E1; iA=sinv(A,n); ix=sinv(x,n); ix3=mul(mul(ix,ix,n),ix,n)
    iA2=mul(iA,iA,n); num=add([q(3)],sc(-2,x),[mu*c for c in mul(x2,x2,5)])
    U=add(ix3,[mu],[-(q(12)*mu*c) for c in iA],[q(6)*mu*c for c in mul(num,iA2,n)])[:n]
    x4=mul(x2,x2,5)
    Um=add([E1],sc(-12,iA),[q(12)*mu*c for c in mul(x3,iA2,n)],sc(6,mul(num,iA2,n)),[q(6)*mu*c for c in mul(x4,iA2,n)],[-(q(12)*mu*c) for c in mul(mul(num,x3,n),mul(iA2,iA,n),n)])[:n]
    g=add([E1],sinv([x0-E1,E1],n)) if x0.a>ONE else None   # not needed at the singular point x = 1
    return dict(g=g,U=U,Um=Um,x=x,ix=ix,ix3=ix3,A=A,iA=iA,kk=mul(x2,iA,n),f=add([E1],[-c for c in ix]))
def taylor(st,x0,mu,n,quad):
    """coefficients 0..n of the state along the solution through st at x0 (interval data allowed)"""
    C=coeffs(x0,mu,n); ph=[st[0]]; v=[st[1]]
    for j in range(n):
        a=Z;b=Z
        for i in range(j+1): a=a+v[i]*C['g'][j-i]; b=b+C['U'][j-i]*ph[i]
        d=q(Fr(1,j+1)); ph.append(a*d); v.append(b*d)
    dp=[ph[i+1]*q(i+1) for i in range(n)]; k=mul(dp,C['kk'],n); out=[ph,v]
    integ=lambda c0,s:[c0]+[s[i]*q(Fr(1,i+1)) for i in range(n)]
    al=integ(st[2],k); out.append(al)
    if quad:
        p2=mul(ph,ph,n); d2=mul(dp,dp,n); pk=mul(ph,k,n)
        ga=add(mul(mul(p2,ph,n),C['ix'],n),sc(6,mul(C['f'],mul(pk,dp,n),n)))
        gb=sc(6,add(mul(mul(p2,C['A'],n),C['ix3'],n),mul(C['f'],add(d2,[q(12)*mu*c for c in pk]),n)))
        out+= [integ(st[3],ga),integ(st[4],gb),integ(st[5],mul(al,gb,n)),integ(st[6],mul(C['Um'],p2,n))]
    return out
def step(st,x0,h,mu,n,quad):
    X=I(x0.a,x0.b+q(h).b); H=I(0,q(h).b); F=lambda W:taylor(W,X,mu,1,quad)
    W=list(st)
    for it in range(60):
        D=F(W); N=[st[i]+H*D[i][1] for i in range(len(st))]
        if it and all(inside(N[i],W[i]) for i in range(len(st))): break
        W=[]
        for i in range(len(st)):
            e=(N[i].b-N[i].a)//4+(ONE>>150)+N[i].mag()//(1<<8); W.append(I(N[i].a-e,N[i].b+e))
    else: raise RuntimeError('no box')
    T=taylor(st,x0,mu,n,quad); R=taylor(W,X,mu,n+1,quad); hh=q(h); out=[]
    for i in range(len(st)):
        s=R[i][n+1]
        for j in range(n,-1,-1): s=s*hh+T[i][j]
        out.append(s)
    return out
def start(mu,d,quad,n=60):
    """state at 1+d. x(x-1) phi'' + phi' = V phi; coefficients c_j of phi; error e of the polynomial p: |e| <= e' bound from the residual"""
    C=coeffs(E1,mu,n+2); x2U=mul([E1,q(2),E1],C['U'],n+2); c=[E1]   # V = x^2 U ; (t+t^2) phi'' + phi' = V phi
    for j in range(n):
        s=Z
        for i in range(j+1): s=s+x2U[j-i]*c[i]
        s=s-q(j*(j-1))*c[j] if j>1 else s
        c.append(s*q(Fr(1,(j+1)**2)))
    # residual of p = sum_{0}^{n} c_j t^j on [0,d]: (f p')' - U p =: r, written with the true functions: bound |r| by interval evaluation of coefficients n.. and the tail of U
    X=I(ONE,q(1+Fr(d)).b); B=coeffs(X,mu,n+1); Um=B['U'][n].mag()   # Taylor remainder coefficient of U of order n on [1,1+d]
    dd=Fr(d); pm=sum((Fr(abs(1)*c[j].mag(),ONE)*dd**j for j in range(n+1)),Fr(0)); V60=[Fr(t.mag(),ONE) for t in x2U]
    # (t+t^2)p''+p'-x^2 U p: orders 0..n-1 vanish up to rounding (width of c), order n and higher bounded by absolute sums
    lead=Fr(c[n].mag(),ONE)*n*n*dd**n; conv=sum((V60[i]*Fr(c[j].mag(),ONE)*dd**(i+j) for i in range(n+2) for j in range(n+1) if i+j>=n),Fr(0))
    rnd=Fr(n*n*4,ONE>>40); r=lead+conv+4*Fr(Um,ONE)*dd**n*pm+rnd   # x^2 <= 4 ; r bounds |x^2 * residual| >= |residual|
    U0=Fr(max(abs(B['U'][0].a),abs(B['U'][0].b)),ONE); xm=1+dd
    if not xm*xm*U0*dd<Fr(1,2): raise RuntimeError
    # f e' = int (U e + r), f = t/x: |e'| <= x (U0 |e| + r), |e| <= d max|e'|  =>  max|e'| <= 2 x r
    ed=2*xm*r; ee=dd*ed; ball=lambda z:I(-q(z).b,q(z).b); D=q(d)
    cph=list(c); val=lambda s:__import__('functools').reduce(lambda a,b:a*D+b,reversed(s),Z)
    ph=val(cph)+ball(ee); dp=[c[i+1]*q(i+1) for i in range(n)]; dv=val(dp)+ball(ed); v=dv*q(dd/(1+dd)); out=[ph,v]
    if ee>Fr(1,10**15): raise RuntimeError('start error')
    # integrals over [1,1+d]: midpoint-free enclosure by polynomial integration, error by the bounds ee, ed (for |phi|,|phi'|,|k| <= 1 the integrands are
    # polynomials in them with a sum of |partial derivatives| below 10^3; series tails are below 10^-25 since their radius is about 1 and d = 1/16)
    m=n; k=mul(dp,C['kk'],m); al=[Z]+[k[i]*q(Fr(1,i+1)) for i in range(m)]; er=ball(1000*(ee+ed)*dd+Fr(1,10**25)); poly=lambda s:val([Z]+[s[i]*q(Fr(1,i+1)) for i in range(len(s))])+er
    out.append(val(al)+er)
    if quad:
        p2=mul(c,c,m); pk=mul(c,k,m); ga=add(mul(mul(p2,c,m),C['ix'],m),sc(6,mul(C['f'],mul(pk,dp,m),m)))
        gb=sc(6,add(mul(mul(p2,C['A'],m),C['ix3'],m),mul(C['f'],add(mul(dp,dp,m),[q(12)*mu*t for t in pk]),m)))
        out+=[poly(ga),poly(gb),poly(mul(al,gb,m)),poly(mul(C['Um'],p2,m))]
    return out
def run(mu,X,quad,n=34):
    d=Fr(1,16); st=start(mu,d,quad); x=1+d; X=Fr(X)
    while x<X:
        h=min((x-1)*Fr(3,20),x*Fr(1,20)); h=Fr(int(h*4096),4096); h=min(h,X-x); st=step(st,q(x),h,mu,n,quad); x+=h
    return st
fl=lambda i:(i.a/ONE,i.b/ONE)
def main(m1,m2,X0=9,X1=19):
    t=time.time(); s1=run(q(Fr(m1)),X1,False); s2=run(q(Fr(m2)),X1,False)
    b=s1[0].b<0 and s1[1].b<0 and s2[0].a>0 and s2[1].a>0; print('(1) mu* in [%s, %s]:'%(m1,m2),b,fl(s1[0]),fl(s2[0]))
    s3=run(q(Fr(m1)+Fr(1,1000)),X1,False); print('control (must be False): bracket shifted by 1e-3:',s3[0].b<0)
    mu=hull(q(Fr(m1)),q(Fr(m2))); ph,v,al,Ia,Ib,Ic,J=run(mu,X0,True); p=Fr(ph.mag(),ONE); D=2*Fr(v.mag(),ONE)
    ok=b and ph.a>0 and v.b<0; ml=Fr(3,4)       # mu > 3/4; V/x^2 >= mu/2 beyond X0 = 9 (12/9^3 + 12/(mu 9^5) < 3/8)
    at=p/(ml*X0); i2=p*2*D/ml; tail=p*i2/X0+6*at*i2*(1+Fr(1,X0**3))+(6*at+6*p/(ml*X0))*2*D*p+72*at*p*p/X0; ball=lambda z:I(-q(z).b,q(z).b)
    a0=al+ball(at); I3=Ia+a0*Ib-Ic+ball(tail); JJ=J+ball(2*i2); sl=q(Fr(-2,3))*JJ/I3
    print('(2) I3 in',fl(I3),' J in',fl(JJ),' slope in',fl(sl)); r=bool(ok and I3.a>0 and sl.b<-(ONE//2)); print('CLAIMS I3 > 0, slope < -1/2:',r)
    print('control (must be False): I3 > 0.17:',I3.a>q(Fr(17,100)).b,' seconds %.1f'%(time.time()-t)); return r
if __name__=='__main__': sys.exit(0 if main('0.76765705009205','0.76765705009215') else 1)
