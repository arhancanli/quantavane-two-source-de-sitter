# The constant I = int int int f(G) dtau da db of the paper, without finite parts (floating point).
# Route 1. f = P(-s d/ds) e^{-s}, so I = P(9/7) K, where K is the constant term of the integral of exp(-G) over lambda < L as
#          L grows; the powers L^(11/2), L^2, L^(-3/2), ... are removed with a fit.
# Route 2. The integral of f(G) itself up to lambda = L, plus the leading term of the rest.
# Here (a,b) = (lambda^2 cos psi, lambda^3 sin psi); the limit does not depend on this choice of lambda.
# usage: directI.py          four layers, f = (1 - 9s + 8s^2 - 4/3 s^3) e^{-s}
#        directI.py five     control: the kernel with five layers has P(9/7) = 0, so no growth may be found
import numpy as np, sys
from math import gamma, pi
FIVE=sys.argv[1:2]==['five']
x,w=np.polynomial.legendre.leggauss(12); x=(x+1)/2; w=w/2
xq,wq=np.polynomial.legendre.leggauss(26); sx=np.sin(pi/2*xq); cx=np.cos(pi/2*xq)*wq*pi/2
def panels(ed):
    ed=np.asarray(ed); return (ed[:-1,None]+np.diff(ed)[:,None]*x).ravel(),(np.diff(ed)[:,None]*w).ravel()
psi,wp=panels(pi-np.array([pi,2.4,1.8,1.2,.8,.4,.2,.1,.05,.025,.0125,.00625,0.]))
A=[];B=[];T=[];Wt=[];q0=[]
for p,wpi in zip(psi,wp):
    a,b=np.cos(p),np.sin(p); r=np.roots([4,0,2*a,b]); r=r[abs(r.imag)<1e-9].real; q=np.sort(r**4+a*r*r+b*r)
    br=[v-q[0] for v in q[1:] if v-q[0]>1e-12]
    ed=np.unique(np.concatenate([[0],2.**np.arange(-12,14),br])); ed=ed[np.concatenate([[True],np.diff(ed)>1e-12])]
    s,ws=panels(ed); A.append(0*s+a);B.append(0*s+b);T.append(s+q[0]);Wt.append(2*ws*wpi*(2*a*a+3*b*b))
A,B,T,Wt=map(np.concatenate,(A,B,T,Wt)); N=len(T)
C=np.zeros((N,4,4)); C[:,1,0]=C[:,2,1]=C[:,3,2]=1; C[:,0,3]=T; C[:,1,3]=-B; C[:,2,3]=-A
r=np.linalg.eigvals(C); im=np.abs(r.imag)>1e-9; re=np.sort(np.where(im,np.inf,r.real),1); nr=np.isfinite(re).sum(1)
G=np.zeros(N)
for i in (0,1):
    ok=nr>=2*i+2; lo=re[ok,2*i];hi=re[ok,2*i+1]; h=(hi-lo)/2; th=(hi+lo)[:,None]/2+h[:,None]*sx
    G[ok]+=(np.maximum(T[ok,None]-th**4-A[ok,None]*th**2-B[ok,None]*th,0)**1.5@cx)*h
h=lambda F,R:np.array([(Wt*F(Ri*G)).sum() for Ri in R])
e=lambda s:np.exp(-np.minimum(s,700)); po=[1,-151/9,247/9,-32/3,28/27] if FIVE else [1,-9,8,-4/3]
f=lambda s:sum(ck*s**k for k,ck in enumerate(po))*np.exp(-np.minimum(s,700))
z=9/7; P=0.0 if FIVE else 22/343
for L in (2.4,2.8):
    l,wl=panels(np.linspace(0.02,L,7)); FF=(wl*l**8*h(f,l**7)).sum(); FF+=h(f,np.array([L**7]))[0]*L**9/5
    if FIVE: print('L',L,' route 2: I = %.6f'%FF); continue
    FL=(wl*l**8*h(e,l**7)).sum(); Rf=(np.linspace(L*.95,3.6,16))**7; M=np.stack([Rf**(-k/2) for k in range(1,8)],1); sc=Rf**.5
    co=np.linalg.lstsq(M*sc[:,None],h(e,Rf)*sc,rcond=None)[0]
    K=FL-sum(co[k-1]*L**(9-3.5*k)/(9-3.5*k) for k in range(1,8)); I1=P*K; J=7*K/gamma(z)
    print('L',L,' route 1: K = %.6f, I = %.6f, J = %.5f'%(K,I1,J),' route 2: I = %.6f'%FF)
if FIVE: ok=abs(FF)<2e-4; print('RESULT directI control five layers: constant 0, no growth found, as it must' if ok else 'FAILED'); sys.exit(int(not ok))
ok=abs(I1-0.0195047)<1e-4 and abs(FF-0.0195047)<4e-4
print('RESULT directI I = 0.0195 by two routes, J = %.3f'%J if ok else 'FAILED'); sys.exit(int(not ok))
