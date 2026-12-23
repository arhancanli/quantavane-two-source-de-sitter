# EXACT (mod p): rigidity of the SO(6,C) embedding tensor Z0 (Y = 1^6) inside the constraint variety; trilinear functionals of the linearised constraint.
import numpy as np, itertools
p=1000003; rng=np.random.default_rng(4); A=list(itertools.combinations(range(6),2)); ia={q:i for i,q in enumerate(A)}; ib=lambda i,a:15+2*i+a
D=np.zeros((27,27,27),np.int64)
def sgn(s): return (-1)**sum(s[a]>s[b] for a in range(6) for b in range(a+1,6))
for a,b,c in itertools.permutations(A,3):
    if len(set(a+b+c))==6: D[ia[a],ia[b],ia[c]]=sgn(a+b+c)
for (i,j),k in ia.items():
    for u,v,s in ((ib(i,0),ib(j,1),1),(ib(i,1),ib(j,0),-1)):
        for q in itertools.permutations((k,u,v)): D[q]=s
c=lambda v:np.tensordot(v,D,1)%p; mm=lambda a,b:a@b%p
def xfun(u,b,g):       # matrix F with sum F[s,t] Z[s,t] = sqrt(10) X_{MN}^P u^M b^N g_P
    Du,Db,Dg=c(u),c(b),c(g); return (np.outer(g,Du@b%p)+mm(mm(Du.T,Dg),Db))%p
Z0=np.zeros((27,27),np.int64)
for i in range(6): Z0[ib(i,0),ib(i,1)]=1; Z0[ib(i,1),ib(i,0)]=-1
def rank(M):
    M=M.copy()%p; r=0
    for k in range(M.shape[1]):
        q=np.nonzero(M[r:,k])[0]
        if len(q)==0: continue
        q=q[0]+r; M[[r,q]]=M[[q,r]]; M[r]=M[r]*pow(int(M[r,k]),p-2,p)%p; o=np.nonzero(M[:,k])[0]; o=o[o!=r]; M[o]=(M[o]-M[o,k][:,None]*M[r])%p; r+=1
        if r==M.shape[0]: break
    return r
up=np.triu_indices(27,1); rows=[]; z=0
for _ in range(420):
    a,b,g=rng.integers(0,p,size=(3,27)); F1=xfun(a@Z0%p,b,g); z+=int((F1*Z0%p).sum()%p)          # constraint itself at Z0
    x0=np.array([int((xfun(e,b,g)*Z0%p).sum()%p) for e in np.eye(27,dtype=np.int64)]); F=(F1+np.outer(a,x0))%p; rows.append((F-F.T)[up]%p)
print('constraint at Z0 (420 random functionals):',z); r=rank(np.array(rows)); print('rank of the linearised constraint >= %d, kernel <= %d'%(r,351-r))
orb=[]
for _ in range(90):     # 18 P(R) for random R, applied to Z0
    x,y=rng.integers(0,p,size=(2,27)); T=(3*np.outer(x,y)+int(x@y%p)*np.eye(27,dtype=np.int64)-3*mm(c(y),c(x)))%p; o=(T@Z0+Z0@T.T)%p; orb.append(o[up])
print('dimension of e6.Z0 =',rank(np.array(orb)),' with Z0 itself:',rank(np.array(orb+[Z0[up]])))
