# Self-contained: E6(6) on the 27 = A_ij (15) + B_ia (12) of SL(6)xSL(2); embedding tensor Z^{MN} antisymmetric (351), Theta = th(Z), X_M = sum Theta_M^a T_a.
# Constraint: Z^{MN} X_N = 0.  Potential V = sum_M 5 tr X_M X_M + tr X_M X_M^T = 12|Z|^2 - 36|A1|^2 (A1 = part 36 of USp(8)).
import numpy as np, itertools
A=list(itertools.combinations(range(6),2)); ia={p:i for i,p in enumerate(A)}; ib=lambda i,a:15+2*i+a; r10=1/np.sqrt(10)
d=np.zeros((27,27,27))
def _put(i,j,k,v):
    for p in itertools.permutations((i,j,k)): d[p]=v
for i,j in A:
    for k,l in A:
        if len({i,j,k,l})==4 and (k,l)>(i,j):
            m,n=[x for x in range(6) if x not in (i,j,k,l)]
            if (m,n)>(k,l): _put(ia[i,j],ia[k,l],ia[m,n],round(np.linalg.det(np.eye(6)[[i,j,k,l,m,n]]))*r10)
    _put(ia[i,j],ib(i,0),ib(j,1),r10); _put(ia[i,j],ib(i,1),ib(j,0),-r10)
D2=d.reshape(27,729)
def _gens():
    rng=np.random.default_rng(0); out=[]
    for sg,n in ((1,42),(-1,36)):
        R=rng.normal(size=(n+3,27,27)); R=R+sg*R.transpose(0,2,1); a=np.tensordot(R,d,([1],[1]))
        T=R/6+np.einsum('aii->a',R)[:,None,None]*np.eye(27)/18-(5/3)*np.einsum('almr,nlr->amn',a,d,optimize=True).transpose(0,2,1)
        q,r=np.linalg.qr(T.reshape(n+3,729).T); k=np.abs(np.diag(r))>1e-9*np.abs(r[0,0]); assert k.sum()==n; out.append(q[:,k].T.reshape(n,27,27))
    return out
P,K=_gens(); T=np.concatenate([P,K]); w=np.r_[6*np.ones(42),-4*np.ones(36)]
_a=np.tensordot(T,d,([1],[0])); TE=np.einsum('aprt,pqr->aqt',_a,d,optimize=True)
def th(Z):
    a=np.einsum('anp,...pq->...anq',T,Z,optimize=True)+10*np.einsum('aqt,...st->...aqs',TE,Z,optimize=True); return np.tensordot(a.reshape(a.shape[:-2]+(729,)),D2,([-1],[1]))   # ... alpha, M
def thT(t):     # adjoint of th : (alpha,M) -> Z ; on 27x78 it is the projection on the 351 up to a factor
    a=np.tensordot(t,d,([1],[0])); g=np.einsum('anp,anq->pq',T,a,optimize=True)+10*np.einsum('aqt,aqs->st',TE,a,optimize=True); return (g-g.T)/2
def act(t,Z): return t@Z+Z@np.swapaxes(t,-1,-2)
def V(Z): t=th(Z); return float(np.einsum('am,am,a->',t,t,w))
def hess(Z):
    t=th(Z); G=thT(t*w[:,None]); Za=act(P,Z); f=th(Za); g=2*np.einsum('amn,mn->a',Za,G); H=2*np.einsum('acm,bcm,c->ab',f,f,w,optimize=True)
    S=4*np.einsum('ank,bkn->ab',np.einsum('mn,amk->ank',G,P),Za,optimize=True); return float(np.einsum('am,am,a->',t,t,w)),g,H+(S+S.T)/2
def con(Z): return np.einsum('mn,an->ma',Z,th(Z))
def coef(R): return np.tensordot(T,R,([1,2],[0,1]))
def proj(R): return np.tensordot(coef(R),T,1)
def Y2Z(Y):
    Z=np.zeros((27,27))
    for i in range(6):
        for j in range(6): Z[ib(i,0),ib(j,1)]+=Y[i][j]; Z[ib(i,1),ib(j,0)]-=Y[i][j]
    return Z
def expP(c): e,u=np.linalg.eigh(np.tensordot(c,P,1)); return (u*np.exp(e))@u.T
def A1frac(Z): return float((12-V(Z)/(Z**2).sum())/36)
def info(Z,tol=1e-7):      # rank Theta, rank Z, rank Killing form, relative distance of Z from g.Z
    t=th(Z); r=np.linalg.matrix_rank(t,tol*np.linalg.norm(t)); rz=np.linalg.matrix_rank(Z,tol*np.linalg.norm(Z)); g=np.tensordot(t,T,([0],[0])); tr=np.einsum('mpq,nqp->mn',g,g); rk=np.linalg.matrix_rank(tr,tol*np.linalg.norm(t)**2)
    M=act(T,Z).reshape(78,729).T; u,s,_=np.linalg.svd(M,full_matrices=False); u=u[:,s>tol*s[0]]; z=Z.ravel(); return int(r),int(rz),int(rk),float(np.linalg.norm(z-u@(u.conj().T@z))/np.linalg.norm(z)),u.shape[1]
# SO(5,5) x R frame: singlet A_01, vector 10 = A_kl (k,l in 2..5), B_0a, B_1a ; metric eta on the 10 from d
s0=ia[0,1]; ten=[i for i in range(27) if abs(d[s0,i]).max()>0]; six=[i for i in range(27) if i!=s0 and i not in ten]
eta=d[s0][np.ix_(ten,ten)]/r10; ew,eu=np.linalg.eigh(eta); order=np.argsort(-ew); frame=np.zeros((10,27)); frame[:,ten]=eu[:,order].T   # frame[0..4] norm +1, frame[5..9] norm -1
sg=np.r_[np.ones(5),-np.ones(5)]
def so(a,b):       # so(5,5) generator e_a ^ e_b in e6, normalised on the 10
    R=np.outer(frame[a],sg[b]*frame[b])-np.outer(frame[b],sg[a]*frame[a]); t=proj(R); return t/np.linalg.norm(t[np.ix_(ten,ten)])*np.sqrt(2)
def Zf(a,b,c):     # 3-form e_a^e_b^e_c in the 120 (weight 2)
    t=np.zeros((78,27))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)): t+=np.outer(coef(so(y,z)),sg[x]*frame[x])
    z=thT(t); return z/np.linalg.norm(z)
def Zm(a,b): t=np.outer(coef(so(a,b)),np.eye(27)[s0]); z=thT(t); return z/np.linalg.norm(z)
def Zx(a): t=np.outer(coef(proj(np.outer(frame[a],np.eye(27)[s0])))*0,np.eye(27)[s0]); z=np.zeros((27,27)); z+=np.outer(np.eye(27)[s0],frame[a]); return (z-z.T)/np.sqrt(2)
