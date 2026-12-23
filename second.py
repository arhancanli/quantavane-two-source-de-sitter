# program 2, independent of kk.py/cert.py: mass operator from arXiv:2009.03347 eq. (4.40) plus a multiple of Pi^T Pi (Goldstone directions), own construction of the 56,
# own oscillator algebra from ladder matrices, own superpotential Newton solver.  usage: second.py KEY LEVEL [--chol]
import numpy as np, itertools, sys, json, time
import scipy.sparse as sp, scipy.sparse.linalg as sla, scipy.linalg as sl
from math import comb
T0=time.time(); say=lambda *a: print('[%.0f]'%(time.time()-T0),*a,flush=True)
prs=list(itertools.combinations(range(8),2)); J2=np.zeros((64,28))
for k,(i,j) in enumerate(prs): J2[8*i+j,k]=1; J2[8*j+i,k]=-1
e8=np.eye(8); E=lambda i,j: np.outer(e8[i],e8[j])
def lam2(L): M=J2.T@(np.kron(L,e8)+np.kron(e8,L))@J2/2; return sl.block_diag(M,-M.T)
def parity(p):
    s=1; p=list(p)
    while p: k=p.index(min(p)); s*=(-1)**k; p.pop(k)
    return s
eps={p:parity(p) for p in itertools.permutations(range(8))}
def fourform(q,o=1):
    S=np.zeros((8,)*4); D=np.zeros((8,)*4); r=[k for k in range(8) if k not in q]
    for p in itertools.permutations(range(4)): S[tuple(q[i] for i in p)]=parity(p); D[tuple(r[i] for i in p)]=parity(p)*eps[tuple(q)+tuple(r)]
    Z=np.zeros((28,28)); return np.block([[Z,J2.T@S.reshape(64,64)@J2/4],[o*J2.T@D.reshape(64,64)@J2/4,Z]])
def embedding(c=1.0):
    X=np.zeros((56,56,56))
    for m,(a,b) in enumerate(prs):
        if b<7: X[m]=lam2(E(a,b)-E(b,a))
        else: X[m]=lam2(E(a,7)); X[28+m]=-c*X[m]
    Om=np.block([[np.zeros((28,28)),np.eye(28)],[-np.eye(28),np.zeros((28,28))]]); L=X@Om; t=sum(L.transpose(p) for p in itertools.permutations(range(3)))
    com=max(abs(X[m]@X[n]-X[n]@X[m]+np.tensordot(X[m][n],X,(0,0))).max() for m in range(0,56,5) for n in range(0,56,3)); say('constraints: linear',abs(t).max(),'quadratic',com); return X
def W(z): return z[0]*z[1]*z[2]+z[0]*z[5]*z[6]+z[1]*z[4]*z[6]+z[2]*z[4]*z[5]+(z[0]*z[4]+z[1]*z[5]+z[2]*z[6])*z[3]+1
def Vz(x):
    z=x[:7]+1j*x[7:]; r=0
    for i in range(7): w=z.copy(); w[i]=np.conj(z[i]); r+=abs(W(w))**2      # (z-zbar) D_i W = - W(z_i -> conj z_i)
    return (r-3*abs(W(z))**2)/np.prod(x[7:])
def solve(x):
    f=lambda x,h=2e-4: np.array([(8*(Vz(x+h*u)-Vz(x-h*u))-Vz(x+2*h*u)+Vz(x-2*h*u))/(12*h) for u in np.eye(14)])
    for _ in range(6): H=np.array([(f(x+1e-3*u)-f(x-1e-3*u))/2e-3 for u in np.eye(14)]); x=x-np.linalg.solve(H,f(x))
    return x
signs8=np.array([[-1,-1,-1,1,1,1,1,-1],[-1,1,1,-1,-1,1,1,-1],[-1,1,1,1,1,-1,-1,-1],[1,-1,1,1,-1,1,-1,-1],[1,1,-1,-1,1,1,-1,-1],[1,1,-1,1,-1,-1,1,-1],[1,-1,1,-1,1,-1,1,-1]],float)
quad=[(1,2,3,8),(1,4,5,8),(1,6,7,8),(2,5,7,8),(4,7,3,8),(6,3,5,8),(8,2,4,6)]
def coset(x,o,sx,s2,dr,sg7):
    def gen(i):
        q=tuple(k-1 for k in quad[i]); r=tuple(k for k in range(8) if k not in q); return eps[q+r]*fourform(r,o) if dr else fourform(q,o)
    n=sum(sg7[i]*sx*x[i]*gen(i) for i in range(7)); S=np.eye(56); t=np.eye(56)
    for k in range(1,12): t=t@n/k; S=S+t
    d=np.exp(s2*sum(np.log(x[7+i])*np.r_[[signs8[i][a]+signs8[i][b] for a,b in prs],[-signs8[i][a]-signs8[i][b] for a,b in prs]] for i in range(7))); return S*d[None,:]
def noncompact(o):
    B=[]; 
    for i,j in prs: B.append(lam2(E(i,j)+E(j,i)))
    for k in range(1,8): B.append(lam2(np.diag([1.]*k+[-k]+[0]*(7-k))))
    for q in itertools.combinations(range(7),3): m=fourform(q+(7,),o); B.append(m+m.T)
    return np.array([b/np.linalg.norm(b) for b in B])
signs8=signs8[[0,1,2,3,6,5,4]]; quad=[quad[i] for i in (0,1,2,3,6,5,4)]   # label exchange 5 <-> 7, see kk.py
def ladders(n):
    lo={s:k for k,s in enumerate(itertools.combinations_with_replacement(range(7),n-1))}; up=list(itertools.combinations_with_replacement(range(7),n)); A=[]
    for a in range(7):
        r=[];c=[];v=[]
        for k,s in enumerate(up):
            m=s.count(a)
            if m: l=list(s); l.remove(a); r.append(lo[tuple(l)]); c.append(k); v.append(m**.5)
        A.append(sp.csr_matrix((v,(r,c)),shape=(len(lo),len(up))))
    return A
def Tops(n): A=ladders(n); return {m:(A[a].T@A[b]-A[b].T@A[a]).tocsr() for m,(a,b) in enumerate(prs) if b<7}
class Vac:
    def __init__(s,X,S,o,sg=1):
        Si=np.linalg.inv(S); s.Y=np.einsum('am,bn,mnp,pc->abc',Si,Si,X,S,optimize=True); s.Si=Si; s.B=noncompact(o); s.sg=sg; Y=s.Y; B=s.B
        s.V=(np.sum(Y*Y)+7*np.einsum('abc,acb->',Y,Y))/672
        q1=np.einsum('aef,bfe->ab',Y,Y); q2=np.einsum('aef,bef->ab',Y,Y)+np.einsum('eaf,ebf->ab',Y,Y)+np.einsum('efa,efb->ab',Y,Y); g=1/7
        BB=np.einsum('iad,jbd->ijab',B,B,optimize=True); s.M0=np.einsum('ijab,ab->ij',BB,q1+g*q2,optimize=True)
        u=lambda sp1,sp2: np.einsum(sp1,np.einsum(sp2,B,Y,optimize=True),Y,optimize=True)
        K=np.einsum('iab,ace->ibce',B,Y,optimize=True); t=np.einsum('ibce,bde->icd',K,Y,optimize=True)
        K=np.einsum('iab,aec->ibec',B,Y,optimize=True); t=t-np.einsum('ibec,bed->icd',K,Y,optimize=True)
        K=np.einsum('iab,eac->ibec',B,Y,optimize=True); t=t-np.einsum('ibec,ebd->icd',K,Y,optimize=True)
        m=2*g*np.einsum('icd,jcd->ij',t,B,optimize=True); s.M0=s.M0+(m+m.T)/2
        r=range(28); idx=[m for m,(a,b) in enumerate(prs) if b<7]; s.idx=idx; Sr=Si[:,idx]
        N1=np.einsum('iab,bm,acd,jcd->mij',B,Sr,Y,B,optimize=True); N2=np.einsum('cm,cab,ijab->mij',Sr,Y,BB,optimize=True); s.N=-4*(N1+N2)
        s.BT=24*np.einsum('ijab,am,bn->mnij',BB,Sr,Sr,optimize=True); s.G=Sr.T@Sr
        s.P0=np.einsum('acd,icd->ai',Y,B,optimize=True); s.P1=-12*np.einsum('iad,dm->mai',B,Sr,optimize=True)
    def matvec(s,T,kap,L2,s1=1,s3=1,s4=0):
        BT=s.BT.transpose(0,1,3,2) if s4 else s.BT
        D=T[s.idx[0]].shape[0]; Tm=[s.sg*T[m] for m in s.idx]
        def f(v):
            v=v.reshape(70,D); tv=np.array([(t@v.T).T for t in Tm])          # T_m v
            r=s.M0@v; 
            for i in range(21): r+=s1*((s.N[i]-s.N[i].T)/2)@tv[i]
            gv=np.einsum('mn,nix->mix',s.G,tv,optimize=True)-np.einsum('mnij,njx->mix',BT,tv,optimize=True)
            for i in range(21): r-=(Tm[i]@gv[i].T).T
            if kap:
                p=s.P0@v+s3*np.einsum('mai,mix->ax',s.P1,tv,optimize=True); r+=kap*(s.P0.T@p)
                for i in range(21): r-=kap*s3*(Tm[i]@(s.P1[i].T@p).T).T
            return (r*L2).ravel()
        return f
if __name__=='__main__':
    if sys.argv[1]=='--g2test':     # needs no input file: (4.40) + kappa Pi^T Pi at the G2 point, level 1
        X=embedding(); o,sx,s2,dr,sg7=1,1,.25,1,[1]*7; zg=2**(-4/3)*(-1+3**.5*1j); T1=Tops(1); bad=9
        vg=Vac(X,coset(np.array([zg.real]*7+[zg.imag]*7),o,sx,s2,dr,sg7),o); L2G=-1.5/vg.V; say('G2 test: V',vg.V,'level 0 of (4.40)',np.unique(np.round(np.linalg.eigvalsh(vg.M0)*L2G,4)+0.0,return_counts=True))
        for s1 in (1,-1):
            for s3 in (1,-1):
                for s4 in (0,1):
                    f=vg.matvec(T1,1/6,L2G,s1,s3,s4); M=np.array([f(e) for e in np.eye(490)]); asy=abs(M-M.T).max(); e=np.linalg.eigvalsh((M+M.T)/2); dev=max(min(abs(x-y) for y in (0,1.5,5,6,9,12)) for x in e); bad=min(bad,dev+asy)
                    u,c=np.unique(np.round(e,3)+0.0,return_counts=True); say('signs',s1,s3,s4,'asymmetry %.1e dev %.1e'%(asy,dev),' '.join('%gx%d'%z for z in list(zip(u,c))[:14]))
        say('BEST',bad); sys.exit(0 if bad<1e-6 else 'second: level 1 not reproduced')
    X=embedding(); key=sys.argv[1]; nmax=int(sys.argv[2]); pts=json.load(open('points.json')) if __import__('os').path.exists('points.json') else dict(z={},points={});
    if key not in pts['points']: sys.exit('second: points.json lacks '+key)
    o,sx,s2,dr,sg7=pts['signs']; x=solve(np.array(pts['z'][key],float)) if key in pts['z'] else None
    S=coset(x,o,sx,s2,dr,sg7) if x is not None else sl.expm(np.tensordot(np.array(pts['points'][key]['phi']),noncompact(o),(0,0)))
    zg=2**(-4/3)*(-1+3**.5*1j); vg=Vac(X,coset(np.array([zg.real]*7+[zg.imag]*7),o,sx,s2,dr,sg7),o)
    T1=Tops(1); m2=np.linalg.eigvalsh(-sum(vg.G[i,j]*(T1[vg.idx[i]]@T1[vg.idx[j]]).toarray() for i in range(21) for j in range(21))); L2G=3/m2.mean(); say('G2: spin 2 masses at level 1',m2,'L^2',L2G,'L^2 V',L2G*vg.V,'level 0',np.unique(np.round(np.linalg.eigvalsh(vg.M0)*L2G,5)))
    v=Vac(X,S,o); L2=L2G*vg.V/v.V; say(key,'level 0',np.round(np.linalg.eigvalsh(v.M0)*L2,5))
    # index order and sign of T are fixed by the closed G2 formula (18) at level 1
    A=lambda V,L,s1,s3,s4,k: (lambda f: np.array([f(e) for e in np.eye(490)]))(V.matvec(T1,k,L,s1,s3,s4)); best=[]
    for s1 in (1,-1):
        for s3 in (1,-1):
            for s4 in (0,1):
                M=A(vg,L2G,s1,s3,s4,1/6); asy=abs(M-M.T).max(); e=np.linalg.eigvalsh((M+M.T)/2); dev=max(min(abs(x-y) for y in (0,1.5,5,6,9,12)) for x in e); best.append((float(dev+asy),s1,s3,s4))
                say('signs',s1,s3,s4,'asymmetry %.1e deviation %.1e'%(asy,dev),'G2 level 1 + Pi^T Pi/6 (want 0 1.5 5 6 9 12):',np.unique(np.round(e,3))[:12])
    dev,s1,s3,s4=min(best); say('CHOSEN',s1,s3,s4,'deviation %.1e'%dev)
    if dev>1e-6: sys.exit('second: G2 level 1 not reproduced')
    for n in range(1,nmax+1):
        T=Tops(n); D=comb(n+6,6); C=n*(n+5)*sp.identity(D)+sum(T[m]@T[m] for m in v.idx); f=v.matvec(T,1/6,L2,s1,s3,s4)
        op=sla.LinearOperator((70*D,70*D),matvec=lambda u: f(u)+2*(C@u.reshape(70,D).T).T.ravel()+10*u.ravel(),dtype=float); e=np.sort(sla.eigsh(op,k=4,which='SA',return_eigenvectors=False,tol=1e-8,ncv=40))-10; say(key,'level',n,'lowest eigenvalues',np.round(e,6))
