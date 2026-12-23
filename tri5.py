# SECOND PROGRAM (independent): E6 from the cubic det a + det b + det c - tr abc on 27 = 9+9+9; e6 = null space of the derivation equations; the 351 = eigenspace of Theta -> P(R).
import numpy as np, itertools, time
t0=time.time(); I=lambda s,i,j:9*s+3*i+j; d=np.zeros((27,)*3); L3=[(q,round(np.linalg.det(np.eye(3)[list(q)]))) for q in itertools.permutations(range(3))]
for s in range(3):
    for q,e in L3:
        for o in itertools.permutations(range(3)): d[I(s,o[0],q[o[0]]),I(s,o[1],q[o[1]]),I(s,o[2],q[o[2]])]=e
for i,j,k in itertools.product(range(3),repeat=3):
    for q in itertools.permutations((I(0,i,j),I(1,j,k),I(2,k,i))): d[q]=-1
d/=np.sqrt((d[0]**2).sum()); print('d d = 1:',np.allclose(np.einsum('mkl,nkl->mn',d,d),np.eye(27)))
rng=np.random.default_rng(1); M=np.zeros((729,729))         # normal matrix of the derivation equations T_am d_abc + ... = 0
dd=np.einsum('abc,ebc->ae',d,d); q=np.einsum('abc,ebf->aefc',d,d)   # |T.d|^2 = 3 T_am T_em dd_ae + 6 T_am T_eb d_abc d_emc
M=3*np.einsum('ae,mn->amen',dd,np.eye(27)).reshape(729,729)+6*np.einsum('abc,emc->ameb',d,d,optimize=True).reshape(729,729)
w,u=np.linalg.eigh(M); n=int((w<1e-9).sum()); print('dim of the derivation algebra',n); T=u[:,:n].T.reshape(n,27,27)      # T acts: (T.d) = T_{am} d_{abc}: T^t on vectors
T=T.transpose(0,2,1); co=lambda R:np.tensordot(T,R,([1,2],[0,1])); P=lambda R:np.tensordot(co(R),T,1)
# Theta[M,a]: X_M = Theta[M,a] T_a acts on v^N (column).  operator Rr: Theta -> coefficients of P(x -> X_x v)
def Rr(t): X=np.tensordot(t,T,1); return np.stack([co(X[:,:,v].T) for v in range(27)])
def eig(t0_,k,defl):
    t=t0_.copy()
    for _ in range(k):
        t=Rr(t)-defl*t; t/=np.linalg.norm(t)
    return t
t=rng.normal(size=(27,n)); a=Rr(t); b=Rr(a); c=Rr(b); f=np.linalg.lstsq(np.stack([t.ravel(),a.ravel(),b.ravel()],1),c.ravel(),rcond=None); ev=np.sort(np.roots([1,-f[0][2],-f[0][1],-f[0][0]]).real); print('eigenvalues of Theta -> P(R):',np.round(ev,6),'cubic relation residual %.1e'%(f[1][0] if len(f[1]) else 0))
l=min(ev,key=lambda x:abs(x+2/3)); o=[x for x in ev if x!=l]
def P351(t):
    for x in o: t=(Rr(t)-x*t)/(l-x)
    return t
print('trace of the operator (78 = -2/3*351 + 1/6*1728 + 8/9*27): %.6f'%((T**2).sum()))
u,v=rng.normal(size=(2,27)); Du=np.tensordot(d,u,1); Dv=np.tensordot(d,v,1); print('D_w D^u identity %.1e'%abs(Dv@Du-.6*(np.outer(u,v)/6+u@v/18*np.eye(27)-P(np.outer(u,v)))).max())
a,b,c=np.tensordot(rng.normal(size=(3,n)),T,1); print('symmetrised cubic trace %.1e, 12 tr X^4/(tr X^2)^2 = %.9f'%(np.trace(a@b@c+a@c@b),12*np.trace(a@a@a@a)/np.trace(a@a)**2))
t=P351(rng.normal(size=(27,n))); X=np.tensordot(t,T,1); f=3; w=np.linalg.qr(rng.normal(size=(27,f)))[0].T; Y=np.tensordot(rng.normal(size=(f,n)),T,1)
print('351 element: L + (3/2) P(R) = %.1e'%abs(t+1.5*Rr(t)).max()); l_=sum((P(sum(np.outer(Y[k].T@x,w[k]) for k in range(f)))**2).sum() for x in np.eye(27)); r_=(Y**2).sum()/9-(sum(Y[k]@w[k] for k in range(f))**2).sum()/9+.5*sum(w[k]@(Y[k].T@Y[l]-Y[l]@Y[k].T)@w[l] for k in range(f) for l in range(f)); print('identity (E): %.9f %.9f'%(l_,r_))
print('sum of e_M o e_M = %.1e'%abs(sum(X[m][:,m] for m in range(27))).max(),' %.2f s'%(time.time()-t0))
