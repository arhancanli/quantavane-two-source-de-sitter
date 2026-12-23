# Floating point tests of Sections 2 and 4 and of Appendix A. The proofs do not depend on them.
import numpy as np, math, sys
from density_table import Kmat, laurent, coeff, symbol, rindler, ETA
rng=np.random.default_rng(7); ok=True; H=lambda A: A.conj().T
def split(C):
    v,U=np.linalg.eigh(C); return (U*np.maximum(v,0))@H(U),(U*np.maximum(-v,0))@H(U)
def least(A): return np.linalg.eigvalsh((A+H(A))/2)[0]
# 1. The construction at one frequency, with finitely many modes: fields = rows, commutator form eta, vacuum G0.
def new_state(m,beta,mode):
    eta=np.diag([1.]*m+[-1.]*m); G0=np.diag([1.]*m+[0.]*m); R=rng.normal(size=(4,2*m))+1j*rng.normal(size=(4,2*m))
    C=R@eta@H(R); Cp,Cm=split(C); W0=R@G0@H(R); I=np.linalg.inv(C); c=eta@H(R); p=G0@H(R)
    D=Cp if mode!='wrong state' else Cp/2; s=1 if mode!='wrong sign' else -1
    G=G0+beta*(c@I@(D+W0)@I@H(c)-s*c@I@H(p)-s*p@I@H(c))
    return least(G),least(G-eta),np.abs(R@G@H(R)-(1-beta)*W0-beta*Cp).max()
for mode in ('right','wrong state','wrong sign'):
    x=np.array([new_state(m,b,mode) for m in (3,4,7) for b in (.3,.8,1.) for _ in range(10)]); good=bool(x[:,:2].min()>-1e-8 and x[:,2].max()<1e-7)
    print('1. %-12s smallest eigenvalues %.1e %.1e, error of the spectral matrix %.1e: %s'%(mode,x[:,0].min(),x[:,1].min(),x[:,2].max(),'holds' if good else 'violated'))
    ok&=good==(mode=='right')
# 2. Spectral matrices of the vacuum by integration along Im s = -+ eta
def curve(k,t,u,s):
    """rows e_i(s) (components on e(0)) and gamma(s)-gamma(0) for complex s"""
    l,V=np.linalg.eig(Kmat(k,t,u)); Vi=np.linalg.inv(V); x=np.outer(s,l); small=np.abs(l)<1e-9
    e=np.einsum('ij,nj,jk->nik',V,np.exp(x),Vi); f=np.where(small,s[:,None],(np.exp(x)-1)/np.where(small,1,l)); return e,np.einsum('j,nj,jk->nk',V[0],f,Vi)
def pair(k,t,u,s):
    """z^2, e_i(s).z, e_j(0).z, e_i(s).e_j(0) for z = gamma(s)-gamma(0), from the frame at s/2: no cancellation of large terms"""
    a,x=curve(k,t,u,s/2); b,y=curve(k,t,u,-s/2); z=x-y; dot=lambda A: np.einsum('nij,nj->ni',A@ETA,z)
    return np.einsum('ni,ij,nj->n',z,ETA,z),dot(a),dot(b),np.einsum('nij,jk,nlk->nil',a,ETA,b)
h=.04; S0=np.arange(-6000,6000)*h+h/2
def W0(k,t,u,E,y=.45):
    s=S0[np.abs(S0)<(60 if rindler(k,t,u) else 240)]-1j*y; z2,a,b,g=pair(k,t,u,s); z2=z2[:,None,None]
    w=(-2*g/z2**2+8*np.einsum('ni,nj->nij',a,b)/z2**3)/(4*np.pi**2)
    ph=np.exp(1j*np.outer(E,s))*h; return np.einsum('en,nij->eij',ph,w),(-1j*w.trace(axis1=1,axis2=2)/s).sum()*h/(2*np.pi)
for k,t,u in ((1,.5,0),(1,1,1),(1,2,0)):
    w=laurent(Kmat(k,t,u)); B=coeff(w); E=np.array([.2,.7,1.5,3.]); P,I=W0(k,t,u,E); M,_=W0(k,t,u,-E)
    d=np.abs(P-M.transpose(0,2,1)-symbol(B,E)).max(); low=min(least(A) for A in list(P)+list(M)); tr=abs(I-.5*np.trace(w[4]))
    print('2. (%g,%g,%g): W0(E)-W0(-E)^T-C(E) %.1e, smallest eigenvalue of W0 %.1e, int tr W0(-E) dE/2pi - c0/2 %.1e'%(k,t,u,d,low,tr)); ok&=d<1e-6 and low>-1e-7 and tr<1e-6
# 3. The functions p_x, c_x: derivatives on the worldline, reality, symmetry and invariance of the kernel N_beta
def pc(k,t,u,X,E,y):
    def p(E,X):
        s=S0[np.abs(S0)<60]+1j*y; e,z=curve(k,t,u,s); z2,a,_,_=pair(k,t,u,s); F=X@ETA@X-2*z@ETA@X+z2
        return np.einsum('n,ni->i',np.exp(-1j*E*s)*h/F**2,e@ETA@X-a)*(-1/(2*np.pi**2))
    a=p(E,X); return a,a-p(-E,X).conj()
cv=(1,.5,0); Bc=coeff(laurent(Kmat(*cv))); d=1e-4; err=0
for E in (.8,2.):
    D=[(pc(*cv,d*np.eye(4)[i],E,.45)[1]-pc(*cv,-d*np.eye(4)[i],E,.45)[1])/(2*d) for i in range(4)]     # the frame e_i(0) is the unit frame
    err=max(err,np.abs(np.array(D)-symbol(Bc,[E])[0]).max())
print('3. e_i.d c_x(E) - C(E) on the worldline %.1e'%err); ok&=err<1e-5
def kern(X,Y,E):
    C=symbol(Bc,[E])[0]; Cp,_=split(C); I=np.linalg.inv(C); W=W0(*cv,np.array([E]))[0][0]; p,c=pc(*cv,X,E,.3); q,b=pc(*cv,Y,E,.3)
    return c@I@(Cp+W)@I@b.conj()-c@I@q.conj()-p@I@b.conj()
X=np.array([.05,.1,.12,-.1]); Y=np.array([-.1,.05,-.08,.07]); a,b,c=kern(X,Y,.8),kern(X,Y,-.8),kern(Y,X,.8)
e,z=curve(*cv,np.array([.3+0j])); move=lambda X: (z[0]+X@e[0]).real; f=kern(move(X),move(Y),.8)
r=[abs(a-b.conj()),abs(a-c.conj()),abs(a-f)]; print('   kernel at E, -E, exchanged, moved along the flow: differences %.1e %.1e %.1e of %.1e'%(*r,abs(a))); ok&=max(r)<1e-6*max(1,abs(a)) and abs(a)>1e-6
# 4. Appendix A on the curve (1,1/2,0): q = sum_i e_i.du e_i.du' for a mode that vanishes on the curve and its partner
ch=math.sqrt(.75); Ch=math.sqrt(4/3); V=math.sqrt(1/3); xi=Ch/ch; g=np.linspace(0,12,4001); dg=g[1]-g[0]
def K(om,x): f=np.exp(-x*np.cosh(g))*np.cos(om*g); return (f.sum()-f[0]/2)*dg
dK=lambda om,x: (K(om,x+1e-5)-K(om,x-1e-5))/2e-5
om=3.; lo,up=.7,1.5
for _ in range(60):
    mid=(lo+up)/2; lo,up=(mid,up) if K(om,mid)*K(om,lo)>0 else (lo,mid)
kz=lo/xi; o2=2.; ky=ch*(om+o2)/V; k2=math.hypot(ky,2.)
def du(om,ky,k): return np.array([-1j*om/xi*K(om,k*xi),k*dK(om,k*xi),1j*ky*K(om,k*xi),1j*math.sqrt(max(k*k-ky*ky,0))*K(om,k*xi)])   # unit frame of the wedge
vel=np.array([Ch,0,V,0]); a,b=du(om,0.,kz),du(o2,ky,k2); q=2*(vel@a)*(vel@b)-(a@ETA@b)
print('4. zero of K at k xi = %.6f, frequencies %.6f and %.6f, q = %.6e, product of normal derivatives %.6e'%(lo,ch*om,ch*o2-V*ky,q.real,(a[1]*b[1]).real))
ok&=abs(q)>0 and abs(q-a[1]*b[1])<1e-6*abs(q) and abs(ch*om+ch*o2-V*ky)<1e-12
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
