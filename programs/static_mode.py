# Static scalar-type mode (Phi_-, sigma = 0) of a charged round hole with Lambda > 0; U may be replaced by U - eps k^2. NUMERICAL (floating point), not a proof.
# Units r_h = 1, y = r^N - 1, s = 1/(1+y). Data: n = D-2, l, A, delta = lam_e(A) - lam. A hole is unstable iff theta_end > 0.
import numpy as np
def hole(n,l,A,d):
    N=n-1.; m=(l-1.)*(l+n); k2=l*(l+N)
    qe=A*(A-2)/(2*n*A+4*m); le=N*(1-qe)/(n+1); be=4*m/((n+1)*A)       # be = c/a
    lam=le-d; q=qe-d/(1+be)
    return N,m,k2,qe,le,be,lam,q
def fK(n,y,qe,be,d):
    """f/y without cancellation: f = f_e + d*g"""
    N=n-1.; s=1/(1+y); v=y*s; phi=((n+2)*qe-1)/(n+1)
    z=2./N; r2m=np.expm1(z*np.log1p(y))                                # r^2-1
    t=N*r2m-2*v-v*v                                                    # O(v^3)
    c3=N*z*(z+1)*(z+2)/6; c4=c3*(z+3)/4; c5=c4*(z+4)/5
    c2=N*z*(z+1)/2-1                                                   # = (N+2)/N - 1 = 2/N
    ser=v**2*(c2+v*(c3+v*(c4+v*c5)))
    t=np.where(v<1e-3,ser,t)
    fe=phi*v*v-(1-qe)/(n+1)*t
    g=r2m+(be*v+2*v-v*v)/(1+be)
    return (fe+d*g)/y
def yc_of(n,qe,be,d):
    lo=np.full_like(d,1e-14); hi=np.full_like(d,1e9)
    # f/y positive near 0 (if f'(1)>0), one zero: cosmological horizon
    for _ in range(70):
        mid=np.sqrt(lo*hi); p=fK(n,mid,qe,be,d)>0
        lo=np.where(p,mid,lo); hi=np.where(p,hi,mid)
    return np.sqrt(lo*hi)
def theta_end(n,l,A,d,h=0.05,tmax=14.,eps=0.,path=False):
    A,d,eps=np.broadcast_arrays(np.asarray(A,float),np.asarray(d,float),np.asarray(eps,float)); A=A.ravel(); d=d.ravel(); eps=eps.ravel()
    N,m,k2,qe,le,be,lam,q=hole(n,l,A,d)
    yc=yc_of(n,qe,be,d); phi=np.abs((n+2)*qe-1)/(n+1)
    kap=d*(2+N*(be+2)/(1+be)); v0=kap/N/np.maximum(phi,1e-3)
    t0=np.log(np.minimum(v0,1.)*1e-5/yc); steps=int(np.ceil((tmax-t0.min())/h)); H=(tmax-t0)/steps
    def co(t):
        e=np.exp(t); y=yc*e/(1+e); w1=yc/(1+e)                          # yc-y
        F=fK(n,y,qe,be,d); s=1/(1+y)
        K=yc*(1+y)*N*F/w1
        Hm=m+n*A*s/2; U=k2*(2*m-(n-2)*A*s)/(2*Hm)-eps*k2; w=n*A*s/2/Hm
        return y,F,K,U,w
    def rhs(t,th):
        y,F,K,U,w=co(t); e=1e-4
        dl=(np.log(co(t+e)[2])-np.log(co(t-e)[2]))/(2*e)
        S,C=np.sin(th),np.cos(th)
        return S*S-(F*y*U/K**2)*C*C-((F*y/K)*(2*N*w-N)+dl)*S*C
    th=np.zeros_like(A); t=t0.copy()
    y,F,K,U,w=co(t); th=np.arctan(-U*y*F/kap/K)
    Ys,Gs=[],[]
    for i in range(steps):
        a=rhs(t,th); b=rhs(t+H/2,th+H/2*a); c=rhs(t+H/2,th+H/2*b); dd=rhs(t+H,th+H*c)
        th=th+H/6*(a+2*b+2*c+dd); t=t+H
        if path: y,F,K,U,w=co(t); Ys.append(y); Gs.append(K*np.tan(th)/(y*F)/(N*(1+y)))   # -d log(u)/dy
    if path: return np.array(Ys).T,np.array(Gs).T,yc,th
    return th,yc,q,lam,le,qe
def threshold(n,l,A,lo,hi,passes=4,k=9,**kw):
    """largest delta/lam_e in [lo,hi] with an instability, by sign only (4 passes of refinement); 0 if none, hi if always"""
    A=np.asarray(A,float); N,m,k2,qe,le,be,_,_=hole(n,l,A,0*A)
    a=np.full(len(A),np.log(lo)); b=np.full(len(A),np.log(hi)); g=np.linspace(0,1,k)
    for p in range(passes):
        X=a[:,None]+(b-a)[:,None]*g[None,:]
        th=theta_end(n,l,A[:,None],le[:,None]*np.exp(X),**kw)[0].reshape(len(A),-1)>0
        cnt=th.sum(1); j=np.clip(cnt-1,0,k-2); r=np.arange(len(A))
        if p==0: none=cnt==0; alle=cnt==k
        a,b=X[r,j],X[r,j+1]
    t=np.exp((a+b)/2); t[none]=0; t[alle]=hi
    return t,le,qe,be
def coords(n,A,d,le,qe,be):
    q=qe-d/(1+be); yc=yc_of(n,qe,be,d); N=n-1.
    sc=1/(1+yc); rc=(1+yc)**(1/N)
    # Q_ext^2 at the same r_c: N(1-q)/(n+1) = (1-sc)(1-q sc)/(rc^2-sc)
    a=N/(n+1.); b=(1-sc)/(rc**2-sc); qx=(a-b)/(a-b*sc)
    return 1/rc,np.sqrt(q/qx),q,sc
