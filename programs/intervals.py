#!/usr/bin/env python3
"""Interval certificate for charged round holes, Lambda > 0, D >= 7 (n = D-2), harmonic l. Units r_h = 1.
A box is A in [A0,A1]; f = f_e(A) + delta*g(A), delta = lam_e(A) - lam. For fixed A, E grows with delta (Theorem 1). So
 UNSTABLE(du): E[u] < 0 for all A in the box at delta = du, u from a table of -u'/u => growing mode for 0 <= delta <= du
 STABLE(ds):   C >= 0 for all A in the box at delta = ds                         => no growing mode with this l for delta >= ds
Every operation is rounded outwards with nextafter; numpy exp/log1p are padded by 1e-14 relative (assumption, tested in selftest).
This is a library; certify_boxes.py, critical_charge.py and strip_d6.py use it."""
import numpy as np, sys, time
NA=np.nextafter; inf=np.inf
class I:
    __slots__=('a','b'); __array_ufunc__=None
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
    def __add__(s,o): o=J(o); return I(NA(s.a+o.a,-inf),NA(s.b+o.b,inf))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-J(o))
    def __rsub__(s,o): return J(o)+(-s)
    def __mul__(s,o):
        o=J(o); p,q,r,t=s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b
        return I(NA(np.minimum(np.minimum(p,q),np.minimum(r,t)),-inf),NA(np.maximum(np.maximum(p,q),np.maximum(r,t)),inf))
    __rmul__=__mul__
    def inv(s):
        if not np.all(s.a>0): raise ZeroDivisionError('denominator not positive')
        return I(NA(1/s.b,-inf),NA(1/s.a,inf))
    def __truediv__(s,o): return s*J(o).inv()
    def __rtruediv__(s,o): return J(o)*s.inv()
    def sq(s):
        lo=np.where((s.a<=0)&(s.b>=0),0,np.minimum(s.a*s.a,s.b*s.b)); return I(np.maximum(NA(lo,-inf),0),NA(np.maximum(s.a*s.a,s.b*s.b),inf))
def J(x): return x if isinstance(x,I) else I(x)
def pad(lo,hi,e=1e-14): return I(lo-np.abs(lo)*e-1e-300,hi+np.abs(hi)*e+1e-300)
def iexp(x): return pad(np.exp(x.a),np.exp(x.b))
def ilog1p(x): return pad(np.log1p(x.a),np.log1p(x.b))
def iexpm1(x): return pad(np.expm1(x.a),np.expm1(x.b))
def ilog(x): return pad(np.log(x.a),np.log(x.b),1e-14)+I(-1e-15,1e-15)
def cut(x,y): return I(np.maximum(x.a,y.a),np.minimum(x.b,y.b))
def background(n,l,A,d,y):
    """A, d: intervals of shape (J,1); y: interval cells (J,M). Returns s,v,ze-less data."""
    N=n-1; m=(l-1)*(l+n); k2=l*(l+N)
    # q_e = A(A-2)/(2nA+4m) grows with A>2: use the ends
    e=lambda t: I(t)*(I(t)-2)/(I(t)*(2*n)+4*m)
    q=I(e(A.a).a,e(A.b).b); be=I(4*m)/(A*(n+1))
    s=1/(1+y); v=y*s; v=cut(v,I(1-s.b-1e-16,1-s.a+1e-16)); v=I(np.maximum(v.a,0),v.b)
    r2=iexp(ilog1p(y)*(I(2.)/N)); r2=I(np.maximum(r2.a,1),r2.b)
    # T3 = N r^2 - N - 2v - v^2 is increasing in v, and >= (2/N) v^2
    pt=lambda t: (lambda S:(lambda W: iexp(ilog1p(I(t))*(I(2.)/N))*N-N-W*2-W*W)(I(t)*S))(1/(1+I(t)))
    lo,hi=pt(y.a),pt(y.b); T3=I(np.maximum(lo.a,(v.sq()*(I(2.)/N)).a),hi.b)
    z=2./N; b3=N*z*(z+1)*(z+2)/6*(1+1e-14); small=v.b<.5; vv=I(np.minimum(v.a,.5),np.minimum(v.b,.5))    # T3 <= (2/N) v^2 + N b3 v^3/(1-v)
    T3=I(T3.a,np.where(small,np.minimum(T3.b,(vv.sq()*(I(2.)/N)+vv*vv.sq()*b3/(1-vv)).b),T3.b))
    phi=(q*(n+2)-1)/(n+1); f=phi*v.sq()-(1-q)/(n+1)*T3
    r21=iexpm1(ilog1p(y)*(I(2.)/N)); g=r21+v*(be+1+s)/(1+be)                                         # be*v+2v-v^2 = v(be+1+s)
    la=(1-q)*N/(n+1); x=(1+q*n)*2/(n+1)                                 # extremal lambda and x
    # r f_e' = -2 la r2 + N x s - 2N q s^2 ; written with factors v: = N[ (2 q n+2)/(n+1) s - 2 q s^2 - 2(1-q)/(n+1) r2 ]
    rf=((1+q*n)*s*2/(n+1)-q*s.sq()*2-(1-q)*r2*2/(n+1))*N
    rf2=(v*s*phi*2-(1-q)/(n+1)*(r2-s*(1+v))*2)*N                       # r d/dr of phi v^2 - (1-q)/(n+1) T3, r v' = N s
    rf=cut(rf,rf2)
    rg=r2*2+(be*s+s.sq()*2)*N/(1+be)
    F=f+d*g; RF=rf+d*rg
    H=m+A*s*n/2; w=1-m/H; U=(1-w*2*N/n)*k2
    return N,m,k2,s,v,F,RF,H,w,U
def cells(y0,Y1,M):
    """cells [0,ya],[ya,..,Y1], geometric"""
    ya=y0*1e-3; t=np.linspace(0,1,M); e=np.exp(np.log(ya)+(np.log(Y1)-np.log(ya))*t); e[:,-1]=Y1[:,0]
    return I(np.concatenate([np.zeros_like(ya),e[:,:-1]],1),e)
def _cells(Y,g):
    y=I(Y[:,:-1],Y[:,1:]); gi=I(np.minimum(g[:,:-1],g[:,1:]),np.maximum(g[:,:-1],g[:,1:])); dy=I(Y[:,1:])-I(Y[:,:-1]); return y,gi,dy
def unstable(n,l,A0,A1,d,Y,g,Y2):
    """E[u] < 0. Y: nodes (0 first, strictly increasing), g: values there; -u'/u = piecewise linear g on [0,Y[-1]], u constant beyond"""
    c=lambda t:np.asarray(t,float)[:,None]
    A=I(c(A0),c(A1)); d=I(c(d)); Y1=Y[:,-1:]; y,gi,dy=_cells(Y,g); N,m,k2,s,v,F,RF,H,w,U=background(n,l,A,d,y)
    ok=(background(n,l,A,d,I(Y1))[5].a>0)[:,0]                          # f > 0 at the last node: it is inside the cosmological horizon
    inc=(I(g[:,1:])+I(g[:,:-1]))*dy*.5; e=np.abs(inc.a)+np.abs(inc.b)   # -log u at the nodes: exact integral of g, summation error bounded
    L=np.concatenate([np.zeros_like(Y1),np.cumsum((inc.a+inc.b)/2,1)],1); err=np.concatenate([np.zeros_like(Y1),np.cumsum(e*1e-15*(Y.shape[1]+4)+(inc.b-inc.a),1)],1)
    lo=np.minimum(L[:,1:],L[:,:-1])-err[:,1:]; hi=np.maximum(L[:,1:],L[:,:-1])+err[:,1:]                   # covers log u at the ends of a cell
    gd=np.maximum(np.abs(gi.a),np.abs(gi.b))*dy.b*(((gi.a<0)&(gi.b>0))*1.); u2=iexp(I(lo-gd,hi+gd)*(-2.))   # where g changes sign inside a cell: widened
    t=u2*(gi.sq()*F*N+U*s.sq()/N)/H.sq()*dy; S=t.b.sum(1); T=np.abs(t.a).sum(1)+np.abs(t.b).sum(1); S=S+1e-12*T
    # tail: u constant for Y1 < y < y_c < Y2 (f(Y2) < 0): at most u^2 max(U,0)(s_1-s_2)/(N H^2) at Y2, since U grows and H falls with y
    b2=background(n,l,A,d,I(c(Y2))); ok&=(b2[5].b<0)[:,0]
    s1,s2=1/(1+I(Y1)),b2[3]; U2=np.maximum(b2[9].b,0); tail=(I(u2.b[:,-1:])*I(U2)*(s1-s2)/(b2[7].sq()*N)).b
    return ok&(S+tail[:,0]<0),(S+tail[:,0])/T
def _C(n,l,A,d,y,gi,gp):
    N,m,k2,s,v,F,RF,H,w,U=background(n,l,A,d,y); Z=1+y
    C=U+Z*gi*(RF+w*F*2*N)*N+(Z*N).sq()*F*(gp-gi.sq()); return C.a,F.b
def stable(n,l,A0,A1,d,Y,g,split=8,rounds=4,limit=400000):
    """C >= 0 up to r_c for P = f G, G = N(1+y) g, g piecewise linear: C = U + N(1+y) g (r f' + 2N w f) + N^2 (1+y)^2 f (g' - g^2).
    Cells where the lower bound of C is negative are cut into 8 parts (same function g), up to 4 times."""
    c=lambda t:np.asarray(t,float)[:,None]
    A=I(c(A0),c(A1)); d=np.asarray(d,float); y,gi,dy=_cells(Y,g); gp=(I(g[:,1:])-I(g[:,:-1]))/dy
    end=(background(n,l,A,I(c(d)),I(Y[:,-1:]))[5].b<0)[:,0]            # f < 0 at the last node: the grid covers the cosmological horizon
    a,fb=_C(n,l,A,I(c(d)),y,gi,gp); low=np.where(fb<0,9,a).min(1); J,K=np.where((a<0)&(fb>=0))
    y0,ya,yb,ga,pa,pb=y.a[J,K],y.a[J,K],y.b[J,K],g[J,K],gp.a[J,K],gp.b[J,K]; good=np.ones(len(d),bool)
    for _ in range(rounds):
        if len(J)==0: break
        if len(J)*split>limit: good[np.unique(J)]=False; break
        t=np.linspace(0,1,split+1)[None,:]; q=ya[:,None]+(yb-ya)[:,None]*t; q[:,0],q[:,-1]=ya,yb; ys=I(q[:,:-1],q[:,1:]); P=I(pa[:,None],pb[:,None])
        gs=I(ga[:,None])+P*(ys-I(y0[:,None])); a,fb=_C(n,l,I(A.a[J],A.b[J]),I(d[J][:,None]),ys,gs,P); r,k=np.where((a<0)&(fb>=0))
        ya,yb=ys.a[r,k],ys.b[r,k]; y0,ga,pa,pb,J=y0[r],ga[r],pa[r],pb[r],J[r]
    good[np.unique(J)]=False; return end&good,low
def unstable6(A0,A1,d,nu,ph,y0,Y1,M):
    """D = 6, l = 2: u = (y+y0)^(-1/2) cos(psi), psi = nu log(1+y/y0) - ph, u = 0 from psi = pi/2 on (that y must be < Y1 < y_c)"""
    c=lambda z:np.asarray(z,float)[:,None]
    A=I(c(A0),c(A1)); d=I(c(d)); nu,ph,y0=c(nu),c(ph),c(y0)
    L1=(np.pi/2+ph)/nu; t=np.linspace(0,1,M+1)*L1; e=np.expm1(t)*y0; e[:,0]=0; y=I(e[:,:-1]*(1-1e-13),e[:,1:]*(1+1e-13))
    ok=(background(4,2,A,d,I(c(Y1)))[5].a>0)[:,0]&(e[:,-1]*(1+1e-12)<Y1)
    N,m,k2,s,v,F,RF,H,w,U=background(4,2,A,d,y)
    e_=lambda t: I(t)*(I(t)-2)/(I(t)*8+24); q=I(e_(A.a).a,e_(A.b).b); be=I(24.)/(A*5); z=y+y0; v1=v
    if not np.all(v1.b<.6): return np.zeros(len(ok),bool),np.full(len(ok),9.),np.ones(len(ok))   # y must stay below 1
    # f/z^2 = F2 s^2 (y/z)^2 + d (g/v) s (y/z)/z with y/z increasing, F2 = f_e/v^2, 2/3 <= T3/v^2 <= 2/3 + 3 b3 v/(1-v), b3 = 40/81
    yz=I(NA(y.a/(NA(y.a+y0,inf)),-inf)*(1-1e-15),np.minimum(NA(y.b/NA(y.b+y0,-inf),inf)*(1+1e-15),1.)); yz=I(np.maximum(yz.a,0),yz.b)
    tv=(v1*(I(40.)/27)/(1-v1)).b; F2=(q*6-1)/5-(1-q)/5*(I(2.)/3+I(np.zeros_like(tv),tv))
    rv=(iexpm1(ilog1p(I(y.b))*(I(2.)/3))*(1+1/I(y.b))).b; g1=I((I(2.)/3).a*np.ones_like(rv),rv)+(be+1+s)/(1+be)
    Fz=F2*(s*yz).sq()+d*g1*s*yz/z
    md=(t[:,1:]+t[:,:-1])/2*nu-ph; hw=(t[:,1:]-t[:,:-1])/2*nu+1e-11                # half width of psi and a pad
    cs=I(np.cos(md)-hw,np.cos(md)+hw); sn=I(np.sin(md)-hw,np.sin(md)+hw)
    e2=((cs*.5+sn*nu).sq()*Fz*N+U*cs.sq()*s.sq()/N)/H.sq()                    # times u^2 z = cos^2: divide by z, dy = z dL
    dL=I(NA(t[:,1:]-t[:,:-1],-inf)*(1-1e-12),NA(t[:,1:]-t[:,:-1],inf)*(1+1e-12)); T=e2*dL
    S=T.b.sum(1)+1e-12*np.abs(T.b).sum(1); return ok&(S<0),S,np.abs(T.a).sum(1)
def selftest():
    from fractions import Fraction as Q
    x=np.linspace(1e-6,50,2000); r=np.exp(np.log(x)); 
    import math
    return bool(np.all(np.abs(r-x)<=4e-14*x)) and all(abs(math.exp(t)-float(np.exp(t)))<=1e-15*math.exp(t) for t in np.linspace(-40,40,500)) and all(abs(math.log1p(t)-float(np.log1p(t)))<=1e-15*abs(math.log1p(t)) for t in x)
