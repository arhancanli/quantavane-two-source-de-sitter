"""Program 4 of 4. Identity (3) on spherical slices with matter between a black hole horizon and a cosmological horizon, Lambda = 3, for
boundary functions f_b Y_l and f_c Y_l: solves the equation of Lemma 2 by a Chebyshev method. Independent of programs 1 to 3. Needs numpy.
Slice dr^2/F + r^2 dOmega, F = 1 - 2m(r)/r - r^2, V = exp(d0 r^2) sqrt(F), m(r) = m0 + amp r^3/(1+4r^2); d0 != 0 means pressure."""
import sys
import numpy as np
failures=0
def report(ok,text):
    global failures
    failures+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
def cheb(n):
    """Chebyshev points, differentiation matrix, Clenshaw-Curtis weights"""
    k=np.arange(n+1); x=np.cos(np.pi*k/n); c=np.where((k==0)|(k==n),2.,1.)*(-1.)**k
    X=np.tile(x,(n+1,1)).T; D=np.outer(c,1/c)/(X-X.T+np.eye(n+1)); D-=np.diag(D.sum(1)); i=np.arange(1,n//2+1)
    w=np.array([(1. if 0<j<n else .5)*2/n*(1-np.sum(np.where(2*i<n,2.,1.)/(4*i*i-1)*np.cos(2*i*j*np.pi/n))) for j in k])
    return x,D,w
def run(m0,amp,d0,l,fb,fc,n=64):
    F=lambda r:1-2*(m0+amp*r**3/(1+4*r*r))/r-r*r
    g=np.linspace(1e-3,1.2,6001); s=np.where(np.diff(np.sign(F(g))))[0]
    def root(a,b):
        for _ in range(100): c=(a+b)/2; a,b=(c,b) if F(a)*F(c)>0 else (a,c)
        return (a+b)/2
    rb,rc=[root(g[i],g[i+1]) for i in s[-2:]]
    x,Dx,w=cheb(n); th=np.pi*(x+1)/2; w=w*np.pi/2; dl=(rc-rb)/2; r=(rb+rc)/2-dl*np.cos(th)      # r[0] = rc, r[-1] = rb
    dF=lambda z:(F(z+1e-5)-F(z-1e-5))/2e-5; i=slice(1,-1); h=np.empty_like(r); h[i]=F(r[i])/(dl*np.sin(th[i]))**2
    for e in (0,-1): h[e]=abs(dF(r[e]))/(2*dl)
    q=np.sqrt(h); D=np.diag(q)@Dx*2/np.pi                                                    # d/ds, s = proper distance
    V=np.exp(d0*r*r)*q*dl*np.sin(th); V[0]=V[-1]=0; Vs,Vss,rs,rss=D@V,D@D@V,D@r,D@D@r
    div=lambda a:np.concatenate([[(D@a)[0]/Vs[0]],a[i]/V[i],[(D@a)[-1]/Vs[-1]]])               # a/V, limit on the horizons
    E1=div(Vss); E2=div(rs*Vs/r); Q=E1+2*E2; L=l*(l+1)                                         # Hess V / V and its trace
    A=D@D+np.diag(2*rs/r)@D-np.diag(L/r**2+Q); b=np.zeros(n+1); A[0]=0; A[0,0]=1; b[0]=fc; A[-1]=0; A[-1,-1]=1; b[-1]=fb
    U=np.linalg.solve(A,b); Us,Uss=D@U,D@D@U
    P2=(Uss-E1*U)**2+2*L/r**2*(Us-U*rs/r)**2+.5*(l-1)*L*(l+2)*U**2/r**4+2*(-L*U/2/r**2+rs*Us/r-E2*U)**2
    R1=-2*rss/r; R2=-rss/r+(1-rs**2)/r**2; S1=V*R1-Vss+Q*V; S2=V*R2-E2*V+Q*V
    X=np.zeros(n+1); X[i]=Us[i]-U[i]*Vs[i]/V[i]                                                # V d(u/V)/ds; S1 X^2 -> 0 at the ends
    inside=np.sum(w*V*P2*r**2/q); matter=np.sum(w*(S1*X**2+S2*L*U**2/r**2)*r**2/q)
    lhs=abs(Vs[0])*fc**2*(L-rc**2*R1[0])+abs(Vs[-1])*fb**2*(L-rb**2*R1[-1])
    return rb,rc,lhs,inside,matter,min(S1[i].min(),S2[i].min())
for m0,amp,d0 in ((.1,0,0),(.08,.15,0),(.05,.3,.2),(.12,.1,.4)):
    R=[run(m0,amp,d0,l,fb,fc) for l,fb,fc in ((1,1.,0.),(1,0.,1.),(2,1.,-.7),(3,.4,1.))]
    err=max(abs(a[2]-a[3]-a[4])/abs(a[2]) for a in R); ctl=max(abs(a[2]-a[3])/abs(a[2]) for a in R)
    name='m0=%.2f amp=%.2f d0=%.1f, r_b=%.4f r_c=%.4f: '%(m0,amp,d0,R[0][0],R[0][1])
    report(err<1e-5,name+'four boundary functions, largest relative error %.0e, least value of S %.3f'%(err,round(R[0][5],3)+0.))
    if amp: report(ctl>1e-3,name+'control: without the term with S the error is %.0e'%ctl)
print('RESULT ALL CHECKS PASSED' if not failures else 'RESULT %d checks FAILED'%failures); sys.exit(failures>0)
