# D=5: E6(6) on 27 = (15: A_ij) + (12: B^{i alpha}) of SL(6)xSL(2). Z^{MN} antisymmetric (351). Formulas of hep-th/0412173 as used in 2101.04149:
# X_{MN}^P = d_{MNQ} Z^{PQ} + 10 d_{MQS} d_{NRT} d^{PQR} Z^{ST};  constraint Z^{MN} X_N = 0;  V ~ sum_M [ 5 tr X_M X_M + tr X_M X_M^T ].
import numpy as np, itertools
A=list(itertools.combinations(range(6),2)); ia={p:i for i,p in enumerate(A)}; ib=lambda i,a:15+2*i+a
d=np.zeros((27,27,27)); a_,b_=np.sqrt(18/5),np.sqrt(9/10)
def put(i,j,k,v):
    for p in itertools.permutations((i,j,k)): d[p]=v
for i,j in A:
    for k,l in A:
        if len({i,j,k,l})==4 and (k,l)>(i,j):
            m,n=[x for x in range(6) if x not in (i,j,k,l)]
            if (m,n)>(k,l): put(ia[i,j],ia[k,l],ia[m,n],round(np.linalg.det(np.eye(6)[[i,j,k,l,m,n]]))*a_/6)
    put(ia[i,j],ib(i,0),ib(j,1),b_/3); put(ia[i,j],ib(i,1),ib(j,0),-b_/3)
D2=d.reshape(27,729)
def X(Z):     # X[...,M,N,P]
    t=np.einsum('mnq,...pq->...mnp',d,Z)
    u=np.tensordot(Z,d,([-1],[2]))            # ...S,N,R   (sum T)
    v=np.einsum('...snr,pqr->...snpq',u,d,optimize=True)
    return t+10*np.einsum('mqs,...snpq->...mnp',d,v,optimize=True)
def gens():   # orthonormal sym (42) and antisym (36) generators of e6(6) in the 27; projector R/6 + tr R/18 - (5/3) d d R
    rng=np.random.default_rng(0); out=[]
    for sg,n in ((1,42),(-1,36)):
        R=rng.normal(size=(n+3,27,27)); R=R+sg*R.transpose(0,2,1)
        a=np.tensordot(R,d,([1],[1]))                         # a l m r   (R_kl d_mkr)
        T=R/6+np.einsum('aii->a',R)[:,None,None]*np.eye(27)/18-(5/3)*np.einsum('almr,nlr->amn',a,d,optimize=True).transpose(0,2,1)*1.0
        q,r=np.linalg.qr(T.reshape(n+3,729).T); k=np.abs(np.diag(r))>1e-9*np.abs(r[0,0]); assert k.sum()==n,(sg,k.sum()); out.append(q[:,k].T.reshape(n,27,27))
    return out
class E6:
    def __init__(s):
        s.P,s.K=gens(); s.T=np.concatenate([s.P,s.K]); a=np.tensordot(s.T,d,([1],[0]))        # T_np d_nrt -> a p r t
        s.TE=np.einsum('aprt,pqr->aqt',a,d,optimize=True); s.w=np.r_[6*np.ones(42),-4*np.ones(36)]
    def th(s,Z):       # Theta_{M alpha}; X_M = sum_alpha Theta T_alpha   (batch in front)
        a=np.einsum('anp,...pq->...anq',s.T,Z,optimize=True)+10*np.einsum('aqt,...st->...aqs',s.TE,Z,optimize=True)
        return np.tensordot(a.reshape(a.shape[:-2]+(729,)),D2,([-1],[1]))   # ... alpha, M
    def V(s,A,B): return np.einsum('...am,...am,a->...',A,B,s.w)
    def grad(s,Z):
        t=s.th(Z); a=np.tensordot(t*s.w[:,None],d,([1],[0])); g=np.einsum('anp,anq->pq',s.T,a,optimize=True)+10*np.einsum('aqt,aqs->st',s.TE,a,optimize=True); return t,(g-g.T)/2
    def hess(s,Z):
        t,G=s.grad(Z); Za=act(s.P,Z); f=s.th(Za); g=2*np.einsum('amn,mn->a',Za,G); H=2*np.einsum('acm,bcm,c->ab',f,f,s.w,optimize=True)
        # 2<G, t_a t_b Z> with t_a acting on Za[b]:  <G, t_a M + M t_a^T> = 2 <G, t_a M> for antisymmetric G, M
        S=4*np.einsum('ank,bkn->ab',np.einsum('mn,amk->ank',G,s.P),Za,optimize=True); return s.V(t,t),g,H+(S+S.T)/2
def inv(t): return np.abs(np.einsum('ma,abc->mbc',t,d)+np.einsum('nb,abc->anc',t,d)+np.einsum('pc,abc->abp',t,d)).max()
def Y2Z(Y):
    Z=np.zeros((27,27))
    for i in range(6):
        for j in range(6): Z[ib(i,0),ib(j,1)]+=Y[i][j]; Z[ib(i,1),ib(j,0)]-=Y[i][j]
    return Z
def act(t,Z): return t@Z+Z@np.swapaxes(t,-1,-2)
def A1proj(e):
    Z6=Y2Z(np.eye(6)); k1=act(e.K,Z6); rng=np.random.default_rng(1); c=rng.normal(size=(2,36,36)); k2=act(np.tensordot(c[0],e.K,1),np.tensordot(c[1],k1,1))
    u,s,vt=np.linalg.svd(np.concatenate([Z6[None],k1,k2]).reshape(-1,729),full_matrices=False); return vt[s>1e-8*s[0]]
if __name__=="__main__":
    import time; t0=time.time(); e=E6(); rng=np.random.default_rng(2); R=rng.normal(size=(27,27)); Z=R-R.T
    x=X(Z); print('dd=1',np.allclose(D2@D2.T,np.eye(27)),'| d invariant',inv(e.P[0])<1e-10,inv(e.K[0])<1e-10,'| X from Theta = X from printed formula',np.allclose(np.tensordot(e.th(Z),e.T,([0],[0])),x) or np.allclose(np.tensordot(e.th(Z),e.T,([0],[0])),x.transpose(0,2,1)))
    c=rng.normal(size=42)*.3; t=np.tensordot(c,e.P,1); w,u=np.linalg.eigh(t); f=[]
    for h in (1e-3,0,-1e-3): E=(u*np.exp(h*w))@u.T; y=e.th(E@Z@E.T); f.append(e.V(y,y))
    v,g,H=e.hess(Z); print('finite differences vs formula: %.3f %.3f | %.2f %.2f'%((f[0]-f[2])/2e-3,g@c,(f[0]+f[2]-2*f[1])/1e-6,c@H@c)); Pi=A1proj(e); print('dimension of the A1 representation',len(Pi))
    for nm,Y in (('SO(6)',[1]*6),('SO(3,3)',[1]*3+[-1]*3)):
        Z=Y2Z(np.diag(Y)); v,g,H=e.hess(Z); L2=6/abs(v)
        if nm=='SO(6)': nrm=-4/(np.linalg.eigvalsh(H)[0]*L2)     # normalisation fixed by the 20 of SO(6): m^2L^2=-4
        m=np.linalg.eigvalsh(H)*L2*nrm; print(nm,'V %.3f |grad| %.1e'%(v,abs(g).max()),'constraint %.1e'%abs(np.tensordot(Z,e.th(Z),([1],[1]))).max(),'m^2L^2:',[(float(q),int((abs(m-q)<1e-3).sum())) for q in sorted(set(np.round(m,3)))])
        tA=act(e.P,Z).reshape(42,729)@Pi.T; Q=tA@tA.T; print('   |A1|^2/|Theta|^2 = %.4f'%(((Z.ravel()@Pi.T)**2).sum()/(Z**2).sum()),*( ['; sGoldstino directions: rank %d, mean m^2L^2 = %.4f'%(np.linalg.matrix_rank(Q,1e-8),(Q*H).sum()/np.trace(Q)*L2*nrm)] if np.trace(Q)>1e-9 else ['; none']))
    print('seconds after import %.2f'%(time.time()-t0))
