# builds, at a point z, the data of the mass operator: M0 (70x70), G (21x21), N (21x70x70), Pi data. Double precision.
from kk import *
import scipy.sparse as sp, scipy.linalg as sl, time
UP,SX,S2,DIR,SGN=1,1,.25,1,[1]*7   # overwritten by explore.py
def basis_p(up):
    B=[]
    for i in range(8):
        for j in range(i+1,8):
            L=np.zeros((8,8)); L[i,j]=L[j,i]=1; B.append(sl8(L))
    for k in range(1,8):
        L=np.diag([1.]*k+[-k]+[0.]*(7-k)); B.append(sl8(L))
    for q in itertools.combinations(range(8),4):
        if 7 in q:
            r=tuple(k for k in range(8) if k not in q); e=perm_sign(q+r)
            B.append(four(q,1,up,1)+up*e*four(r,1,up,1))
    B=np.array([b/np.linalg.norm(b) for b in B]); return B
def nil(i,up,dr):   # nilpotent generator of the i-th SL(2): dr=0 lower block on q_i, dr=1 lower block on the complement of q_i with sign eps(q,r)
    q=tuple(k-1 for k in qs[i])
    if dr==0: return SGN[i]*four(q,1,up,1)
    r=tuple(k for k in range(8) if k not in q); return SGN[i]*perm_sign(q+r)*four(r,1,up,1)
def point(z,X,up=None,sx=None,s2=None,dr=None):
    up=UP if up is None else up; sx=SX if sx is None else sx; s2=S2 if s2 is None else s2; dr=DIR if dr is None else dr
    H=[sl8(np.diag(ci[i])) for i in range(7)]; E=[nil(i,up,dr) for i in range(7)]
    S=expm(sx*sum(z[i].real*E[i] for i in range(7)))@expm(s2*sum(np.log(z[i].imag)*H[i] for i in range(7)))
    w,U=np.linalg.eigh(S@S.T); return (U*np.sqrt(w))@U.T   # symmetric representative
def dressed(X,S):
    Si=np.linalg.inv(S); Y=np.tensordot(Si,X,(1,0)); Y=np.einsum('bn,anp->abp',Si,Y,optimize=True); return Y@S,Si
def data(X,S,up=None):
    B=basis_p(UP if up is None else up); Y,Si=dressed(X,S)
    q=(Y+7*Y.transpose(0,2,1))/672; V=np.sum(Y*q)
    def dl(W):
        R=np.empty((70,56**3))
        for I in range(70):
            p=B[I]; R[I]=(-np.tensordot(p,W,(1,0))-np.einsum('bn,anp->abp',p,W,optimize=True)+W@p).ravel()
        return R
    dY=dl(Y); grad=2*dY@q.ravel(); dq=dl(q)
    qdY=((dY+7*dY.reshape(70,56,56,56).transpose(0,1,3,2).reshape(70,-1))/672)
    h=2*(dY@qdY.T)+(dq@dY.T)+(dY@dq.T)   # Hessian of V in the coordinates phi=sum phi^I B_I, Tr B_I B_J=1
    # N^m = sum_C Si[C,m] * (1/2) sum_AB (X_CA^B+12 X_AB^C)[P_I,P_J]_AB   for the 21 rotations m
    rot=[ix[(a,b)] for a in range(7) for b in range(a+1,7)]
    Sr=Si[:,rot]; PP=np.einsum('iab,jbc->ijac',B,B,optimize=True); asym=lambda N:(N-N.transpose(0,2,1))/2
    Na=asym(np.einsum('mab,ijab->mij',np.einsum('cm,cab->mab',Sr,Y,optimize=True),PP,optimize=True)); Nc=asym(np.einsum('mab,ijab->mij',np.einsum('cm,abc->mab',Sr,Y,optimize=True),PP,optimize=True))
    N=-4*Na+24*Nc   # linear term, see README: hand check at the SO(8) point
    Pi0=np.einsum('acd,icd->ai',Y,B,optimize=True); Q1=asym(np.einsum('iam,aj->mij',np.einsum('iab,bm->iam',B,Sr,optimize=True),Pi0,optimize=True))
    G=Si[:,rot].T@Si[:,rot]
    Pi1=np.einsum('iad,dm->mai',B,Si[:,rot],optimize=True)
    return dict(Na=Na,Nc=Nc,Q1=Q1,V=V,grad=grad,H=h,N=N,G=G,Pi0=Pi0,Pi1=Pi1,Y=Y,B=B)
rotp=[(a,b) for a in range(7) for b in range(a+1,7)]
def fock(l,sgn=1):
    st=[tuple(c.count(i) for i in range(7)) for c in itertools.combinations_with_replacement(range(7),l)]; id={s:k for k,s in enumerate(st)}
    T=[]
    for (a,b) in rotp:
        r=[];c=[];v=[]
        for s,k in id.items():
            for (p,q,sg) in ((a,b,1),(b,a,-1)):   # a+_p a_q
                if s[q]:
                    t=list(s); t[q]-=1; t[p]+=1; r.append(id[tuple(t)]); c.append(k); v.append(sg*sgn*np.sqrt(s[q]*(s[p]+1)))
        T.append(sp.csr_matrix((v,(r,c)),shape=(len(st),len(st))))
    return st,T
def newtonvac(z):
    # Newton on grad VN1 using complex-step-free formulas: finite differences of the analytic gradient in long double are enough here
    def g(r):
        z=r[:7]+1j*r[7:]; y=z.imag; h=1e-5; out=np.zeros(14)
        for k in range(14):
            e=np.zeros(14); e[k]=h
            f=lambda t: VN1((r+t*e)[:7]+1j*(r+t*e)[7:])
            out[k]=(8*(f(1)-f(-1))-(f(2)-f(-2)))/(12*h)
        return out
    r=np.r_[z.real,z.imag]
    for it in range(4):
        J=np.array([(g(r+1e-4*np.eye(14)[k])-g(r-1e-4*np.eye(14)[k]))/2e-4 for k in range(14)]); r=r-np.linalg.solve((J+J.T)/2,g(r))
    return r[:7]+1j*r[7:],abs(g(r)).max()
