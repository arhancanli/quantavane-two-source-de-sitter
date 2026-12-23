# EXACT (mod p): rank-2 covector g = e^{A01}+e^{A23}.  L_g = {Theta in 351 : g(x o y) = 0}.  X_v for v = e_{A01}+e_{A23} has only one non-zero level (of one sign) in the D5 grading with singlet A45, so it is nilpotent.
import numpy as np; exec(open('rig5.py').read().split("Z0=np.zeros")[0])
def rref(M):
    M=M.copy()%p; r=0; pv=[]
    for k in range(M.shape[1]):
        q=np.nonzero(M[r:,k])[0]
        if len(q)==0: continue
        q=q[0]+r; M[[r,q]]=M[[q,r]]; M[r]=M[r]*pow(int(M[r,k]),p-2,p)%p; o=np.nonzero(M[:,k])[0]; o=o[o!=r]; M[o]=(M[o]-M[o,k][:,None]*M[r])%p; pv.append(k); r+=1
        if r==M.shape[0]: break
    return M[:r],pv
up=np.triu_indices(27,1); g=np.zeros(27,np.int64); g[ia[0,1]]=1; g[ia[2,3]]=1; rows=[]
for _ in range(300): a,b=rng.integers(0,p,size=(2,27)); F=xfun(a,b,g); rows.append((F-F.T)[up]%p)
R,pv=rref(np.array(rows)); free=[k for k in range(351) if k not in pv]; print('dim L_g =',len(free),'(rank',len(pv),'of 300 functionals)')
s=ia[4,5]; lv=np.array([4 if a==s else -2 if D[s,a].any() else 1 for a in range(27)]); I=np.eye(27,dtype=np.int64); N=np.zeros((len(free),351),np.int64)
for i,k in enumerate(free): N[i,k]=1; N[i,pv]=-R[:,k]%p
ok={}
for n in range(27):
    for P in range(27):
        F=xfun(g,I[n],I[P]); f=(F-F.T)[up]%p
        if ((N*f%p).sum(1)%p).any(): ok[int(lv[P]-lv[n])]=ok.get(int(lv[P]-lv[n]),0)+1
print('levels of X_v on L_g (level: number of entries):',ok)
