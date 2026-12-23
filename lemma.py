# high-level lemma with two kinds of freedom: a 4-form w (w^ij T_i T_j = 0) and F^ij = phi c_ij^k N^k (F^ij T_i T_j = 5 phi N^k T_k)
import numpy as np, itertools
rotp=[(a,b) for a in range(7) for b in range(a+1,7)]; pidx={p:i for i,p in enumerate(rotp)}
F4=[]
for q in itertools.combinations(range(7),4):
    w=np.zeros((21,21)); a,b,c_,d_=q
    for p1,p2,sg in (((a,b),(c_,d_),1),((a,c_),(b,d_),-1),((a,d_),(b,c_),1)): w[pidx[p1],pidx[p2]]=w[pidx[p2],pidx[p1]]=sg
    F4.append(w)
e7=np.eye(7); RT=np.array([np.outer(e7[a],e7[b])-np.outer(e7[b],e7[a]) for a,b in rotp])        # exact integers
CC=np.einsum('iab,jbc->ijac',RT,RT); CC=CC-CC.transpose(1,0,2,3); CS=-np.einsum('ijac,kca->ijk',CC,RT)/2   # [T_i,T_j] = c_ij^k T_k
assert abs(CC-np.einsum('ijk,kac->ijac',CS,RT)).max()==0 and (np.einsum('ijk,ijl->kl',CS,CS)==10*np.eye(21)).all() and set(np.unique(CS))<={-1.,0.,1.}
def coef(G): return [-float(np.sum(w*G)/6) for w in F4]
def FN(N): return sum(np.kron(CS[:,:,k],N[k]) for k in range(21))
def Qparts(G,N,t,phi,fn=None): w4=sum(t*c*w for c,w in zip(coef(G),F4)); return np.kron(G+w4,np.eye(70))+phi*(FN(N) if fn is None else fn),(1+5*phi)*N
def scan(M0,G,N,lmax=14,say=print):
    fn=FN(N); best={}
    def ev(t,phi):
        K,N1=Qparts(G,N,t,phi,fn); lam,U=np.linalg.eigh((K+K.T)/2); mu=lam[0]
        if mu<=1e-3: return
        R=U.T@N1.transpose(0,2,1).reshape(1470,70)
        for s in mu*np.linspace(.05,.98,32):
            S=M0+2.25*np.eye(70)-R.T@(R/(lam-s)[:,None])/4; e0,E=np.linalg.eigh(S)
            for l in range(2,lmax+1):
                e=float(e0[0]+s*l*(l+5))
                if l not in best or e>best[l][0]: best[l]=(e,float(t),float(phi),float(s))
    for t in np.linspace(-.6,1.8,9):
        for phi in np.linspace(-.2,.02,8): ev(t,phi)
    for h in (.15,.07,.03):
        l=min([l for l in best if best[l][0]>.05] or [lmax])
        for L in (l,l-1):
            if L in best:
                _,t,p,_s=best[L]
                for dt in (-1,0,1):
                    for dp in (-1,0,1):
                        if dt or dp: ev(t+dt*h,p+dp*h*.1)
    return best
