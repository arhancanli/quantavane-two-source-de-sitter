# Numerical test of Theorem 1 of the paper from end to end (floating point), in the limit of a thin lens.
# x at u = 1, lens at u = 0, y near u = -1/2. V is the volume of the true causal interval: the global minimum over all paths is
# used, so generators that have left the boundary of the past are cut away. E = int phi f(rho V) with a smooth cutoff phi.
# Printed is rho^{9/7} E divided by the limit I int phi k^{-9/7}; it should tend to 1 (corrections rho^{-2/7}, noise a few per cent).
# usage: endtoend.py 1e8          one density
#        endtoend.py 1e8 five     control: the kernel with five layers, whose leading term must be absent
import numpy as np, sys
from math import pi
rhos=[float(sys.argv[1]) if len(sys.argv)>1 else 1e8]; FIVE=sys.argv[2:3]==['five']; nl,np_,ns,nz,nx=5,5,7,12,5
po=[1,-151/9,247/9,-32/3,28/27] if FIVE else [1,-9,8,-4/3]
def gl(n): x,w=np.polynomial.legendre.leggauss(n); return (x+1)/2,w/2
def panels(ed,n):
    x,w=gl(n); ed=np.asarray(ed); d=np.diff(ed)[:,None]; return (ed[:-1,None]+d*x).ravel(),(d*w).ravel()
xq,wq=np.polynomial.legendre.leggauss(nz); sx=np.sin(pi/2*xq); cx=np.cos(pi/2*xq)*wq*pi/2
xx,wx=gl(nx); kap2=3.
def VT(W,a,b,s,full=True): # e=t^4+a t^2+b t, W level (absolute), s-> S
    N=len(W); C=np.zeros((N,4,4)); C[:,1,0]=C[:,2,1]=C[:,3,2]=1; C[:,0,3]=W; C[:,1,3]=-b; C[:,2,3]=-a
    r=np.linalg.eigvals(C); im=np.abs(r.imag)>1e-9*(1e-3+np.abs(r)); re=np.sort(np.where(im,np.inf,r.real),1); nr=np.isfinite(re).sum(1)
    S=1/(2*a+2.); V=np.zeros(N); GG=np.zeros(N); kap=1/S+1+kap2; Cc=4/3*np.sqrt(2/kap)
    for i in (0,1):
        ok=nr>=2*i+2; 
        if not ok.any(): continue
        lo=re[ok,2*i];hi=re[ok,2*i+1]; hh=(hi-lo)/2; th=(hi+lo)[:,None]/2+hh[:,None]*sx; A,B=a[ok,None],b[ok,None]
        D=np.maximum(W[ok,None]-th**4-A*th*th-B*th,0); e1=4*th**3+2*A*th+B; e2=12*th*th+2*A; k=kap[ok,None]
        tc=-A-2*th*th; iT=np.maximum(e1*e1/(2*np.maximum(D,1e-300)),2*tc)   # 1/Tmax : tip condition and global-minimum (bitangent) condition
        iT=np.maximum(iT,0); q=0
        for L in (S[ok,None],np.ones_like(A)):
            # rr=r/L in (r0,1), T=L(1-rr)/rr ; r0=L iT/(1+L iT); rr=r0+(1-r0) y^2
            r0=L*iT/(1+L*iT)
            for y,wy in zip(xx,wx):
                rr=r0+(1-r0)*y*y; Ti=L*(1-rr)/rr
                q=q+wy*2*y*(1-r0)*L*rr*rr*np.sqrt(1+k*Ti)*np.maximum(1+Ti*e2,0)*np.maximum(D-Ti*e1*e1/2,0)**1.5
        V[ok]+=(q@cx)*hh*Cc[ok]; GG[ok]+=(D**1.5@cx)*hh
    return V,GG
F=lambda s:sum(ck*s**k for k,ck in enumerate(po))*np.exp(-np.minimum(s,600))
kap=2+1+kap2; k0=4/3*np.sqrt(2/kap)*sum(L*quad for L in (.5,1.) for quad in [ (lambda y,w:(w*2*y*y**4*np.sqrt(1+kap*L*(1-y*y)/(y*y))).sum())(*gl(40)) ])
lam0=.36; I=0.0195047
psi,wp=panels(pi-np.array([pi,2.0,1.2,.6,.25,.1,.04,.015,.005,.0015,.0004,0.]),np_)
for rho in rhos:
    eps=rho**(-1/7); ed=[0,.8*eps,1.4*eps,2*eps,3*eps,4*eps,6*eps]; ed=[v for v in ed if v<.7*lam0]+[lam0]
    l,wl=panels(ed,nl); TT=[];AA=[];BB=[];WW=[]; LL=[]
    for p,wpi in zip(psi,wp):
        a,b=np.cos(p),np.sin(p); r=np.roots([4,0,2*a,b]); r=r[abs(r.imag)<1e-9].real; q=np.sort(r**4+a*r*r+b*r)
        br=[v-q[0] for v in q[1:] if v-q[0]>1e-9]
        for li,wi in zip(l,wl):
            X=60/(k0*rho*li**7)/.8; sm=max(X**.5,X**(4/7)); e=np.unique(np.concatenate([sm*np.array([0,.05,.12,.25,.45,.7,1.]),[v for v in br if v<sm]]))
            s,ws=panels(e,ns); TT.append((s+q[0])*li**4);AA.append(0*s+a*li**2);BB.append(0*s+b*li**3);WW.append(2*ws*wpi*wi*li**8*(2*a*a+3*b*b)*(1-(li/lam0)**8)**3); LL.append(0*s+li)
    TT,AA,BB,WW,LL=map(np.concatenate,(TT,AA,BB,WW,LL)); v,g=VT(TT,AA,BB,None); cg=F(rho*k0*g)*WW; Eg=cg.sum()*rho**(9/7)*k0**(9/7)/I
    c=F(rho*v)*WW; E=c.sum()*rho**(9/7)*k0**(9/7)/I
    print('rho %.0e'%rho,' points',len(TT),' rho^{9/7} E / limit = %.4f'%E,' same with V replaced by k G: %.4f'%Eg,' rho^{3/2} E = %.4f'%(c.sum()*rho**1.5))
if FIVE: ok=abs(E)<.15; print('RESULT endtoend control five layers: the leading term is absent, as it must be' if ok else 'FAILED'); sys.exit(int(not ok))
ok=abs(E-1)<.1; print('RESULT endtoend rho %.0e: rho^{9/7} E is within 10 per cent of the limit in Theorem 1'%rho if ok else 'FAILED'); sys.exit(int(not ok))
