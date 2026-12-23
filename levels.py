# program 1: physical scalar masses level by level (floating point), blocks by the two sign changes, operator A = M0 - G^ij T_i T_j + N^i T_i of FORMULA (see README), compressed to ker Pi.
# usage: levels.py POINT.npy NMAX[,NLAN] NAME [PRINTED_KEY]   (all masses up to level NMAX, only the lowest ones by Lanczos up to level NLAN)      writes spectrum1_NAME.json
import sys, json, time, numpy as np, scipy.linalg as sl
import ops; from ops import *
T0=time.time(); say=lambda *a: print('[%.0f]'%(time.time()-T0),*a,flush=True)
SG8=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1]]); cl=lambda v: int(v[0]<0)+2*int(v[1]<0)
c56=np.array([cl(SG8[:,i]*SG8[:,j]) for i,j in P]*2)
def harmonics(n):          # per sign class: orthonormal basis of the harmonic polynomials of degree n, and T_i between them
    st,T=fock(n); D=len(st); cs=np.array([cl([np.prod([SG8[k,a]**s[a] for a in range(7)]) for k in range(2)]) for s in st]); H=[]
    if n>1:
        lo={s:k for k,s in enumerate(fock(n-2)[0])}; L=np.zeros((len(lo),D))
        for k,s in enumerate(st):
            for a in range(7):
                if s[a]>1: t=list(s); t[a]-=2; L[lo[tuple(t)],k]=np.sqrt(s[a]*(s[a]-1))
    for c in range(4):
        i=np.nonzero(cs==c)[0]; h=np.eye(len(i)) if n<2 else sl.null_space(L[:,i]); H.append((i,h))
    return H,[[[H[c][1].T@(T[m][H[c][0]][:,H[d][0]]@H[d][1]) for d in range(4)] for c in range(4)] for m in range(21)]
def spectrum(d,n,say=say):
    L2=-1.5/d['V']; M0=(24*d['H']+d['Pi0'].T@d['Pi0']/6)*L2; G=d['G']*L2; N=d['N']*L2; B=d['B']; cb=np.array([[int(c56[a]^c56[b]) for a,b in zip(*np.nonzero(abs(p)>1e-9))][0] for p in B])
    H,T=harmonics(n); P1=-12*d['Pi1']; I_=[np.nonzero(cb==c)[0] for c in range(4)]; A_=[np.nonzero(c56==c)[0] for c in range(4)]; res=[]
    for b in range(4):
        dm=[H[b^c][1].shape[1] for c in range(4)]; o=np.cumsum([0]+[len(I_[c])*dm[c] for c in range(4)]); p=np.cumsum([0]+[len(A_[c])*dm[c] for c in range(4)]); M=np.zeros((o[-1],o[-1])); Pi=np.zeros((p[-1],o[-1]))
        for c in range(4):
            M2=-sum(G[i,j]*(T[i][b^c][e]@T[j][e][b^c]) for i in range(21) for j in range(21) for e in range(4) if abs(G[i,j])>1e-15 and T[i][b^c][e].size and T[j][e][b^c].size) if n else np.zeros((dm[c],dm[c]))
            M[o[c]:o[c+1],o[c]:o[c+1]]+=np.kron(M0[np.ix_(I_[c],I_[c])],np.eye(dm[c]))+np.kron(np.eye(len(I_[c])),M2)
            Pi[p[c]:p[c+1],o[c]:o[c+1]]+=np.kron(d['Pi0'][np.ix_(A_[c],I_[c])],np.eye(dm[c]))
            for e in range(4):
                for m in range(21):
                    t=T[m][b^c][b^e]
                    if t.size and abs(t).max()>1e-14:
                        M[o[c]:o[c+1],o[e]:o[e+1]]+=np.kron(N[m][np.ix_(I_[c],I_[e])],t); Pi[p[c]:p[c+1],o[e]:o[e+1]]+=np.kron(P1[m][np.ix_(A_[c],I_[e])],t)
        if not M.size: continue
        asy=abs(M-M.T).max(); w,U=np.linalg.eigh(Pi.T@Pi); z=w<1e-8*w[-1]; K=U[:,z]; gap=w[~z].min()/w[-1] if (~z).any() else 1; e,v=np.linalg.eigh(K.T@M@K); u=K@v[:,0]; a=np.linalg.eigvalsh(M)[0]
        res.append((e,int((~z).sum()),a)); say('level',n,'block',b,'fields',len(M),'physical',len(e),'rank of Pi',int((~z).sum()),'gap %.0e asymmetry %.0e'%(gap,asy),'lowest physical',np.round(e[:4],6),'lowest on all fields %.6f'%a,'|Pi u| %.0e'%np.linalg.norm(Pi@u),'residual %.0e'%np.linalg.norm(M@u-e[0]*u))
    return np.sort(np.concatenate([r[0] for r in res])),min(r[2] for r in res)
def tower(d,n,k=4):        # lowest eigenvalues of A on harmonics of degree n by Lanczos on all fields; |Pi u| = 0 shows that the mode is physical
    import scipy.sparse as sp; from scipy.sparse.linalg import LinearOperator, eigsh
    L2=-1.5/d['V']; M0=(24*d['H']+d['Pi0'].T@d['Pi0']/6)*L2; G=d['G']*L2; N=d['N']*L2; st,T=fock(n); D=len(st); C=n*(n+5)*sp.identity(D)+sum(t@t for t in T); M2=(-sum(T[i]@sum(G[i,j]*T[j] for j in range(21)) for i in range(21))+2*C).tocsr()
    def mv(v):
        v=v.reshape(70,D); r=M0@v+(M2@v.T).T
        for i in range(21): r+=N[i]@(T[i]@v.T).T
        return r.ravel()
    e,u=eigsh(LinearOperator((70*D,70*D),matvec=mv,dtype=float),k=k,which='SA',tol=1e-8,ncv=60); o=np.argsort(e); e=e[o]; u=u[:,o]; f=[]
    for j in range(k): w=u[:,j].reshape(70,D); p=d['Pi0']@w-12*sum(d['Pi1'][m]@(T[m]@w.T).T for m in range(21)); f.append(float(np.linalg.norm(p)))
    return e,f
def against(e0,d,key):     # level 0: all 70 printed scalar masses
    pr=json.load(open('printed.json'))[key]; want=np.sort(np.concatenate([[float(s)]*m for s,m in pr['scalars']])); units=np.concatenate([[10.0**-len(s.split('.')[1]) if '.' in s else 1e-6]*m for s,m in pr['scalars']]); o=np.argsort(np.concatenate([[float(s)]*m for s,m in pr['scalars']])); dev=max(abs(np.sort(e0)-want)/units[o])
    say('level 0 against',pr['name'],'V %.9f printed %s'%(4*d['V'],pr['V']),'largest deviation %.3f units of the last printed digit'%dev,'OK' if dev<1.01 else 'DIFFERENT'); return dev<1.01
if __name__=='__main__':
    S=np.load(sys.argv[1]); nmax,nlan=(int(x) for x in (sys.argv[2]+',0').split(',')[:2]); name=sys.argv[3]; X=Xtensor(1.0); ops.UP=1; w,U=np.linalg.eigh(S@S.T); S=(U*np.sqrt(w))@U.T; d=data(X,S,1); L2=-1.5/d['V']; say(name,'V %.12f'%(4*d['V']),'|gradient| %.1e'%np.linalg.norm(d['grad']))
    e0=np.linalg.eigvalsh(24*d['H'])*L2; print('   level 0:',' '.join('%.6f'%x for x in e0+0.0)); ok=against(e0,d,sys.argv[4]) if len(sys.argv)>4 else None; out={'V':4*d['V'],'level0_ok':ok,'0':list(e0)}
    for n in range(1,nmax+1): e,a=spectrum(d,n); out[str(n)]=list(e); say('>>>',name,'level',n,'number of physical masses',len(e),'lowest',np.round(e[:6],6),'BELOW THE BOUND: %d'%(e<-2.25).sum() if e[0]<-2.25 else 'above the bound'); json.dump(out,open('spectrum1_%s.json'%name,'w'))
    for n in range(nmax+1,nlan+1): e,f=tower(d,n); out['lowest_%d'%n]=list(e); say('>>>',name,'level',n,'lowest (Lanczos)',np.round(e,6),'|Pi u|',' '.join('%.0e'%x for x in f),'BELOW THE BOUND' if e[0]<-2.25 else 'above the bound'); json.dump(out,open('spectrum1_%s.json'%name,'w'))
    lo=[out[str(n)][0] for n in range(1,nmax+1)]+[out['lowest_%d'%n][0] for n in range(nmax+1,nlan+1)]; print('RESULT 1',name,'lowest physical m^2 L^2 at levels 0..%d:'%(len(lo)),' '.join('%.6f'%x for x in [e0[0]]+lo),flush=True)
