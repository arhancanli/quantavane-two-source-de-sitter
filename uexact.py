# EXACT over Q.  For an sl2 class (principal sl2 of a Levi subalgebra of E6): integer weight basis of U = (351)^s, all quadratic constraints on U, the s-covector.
import numpy as np, itertools, collections
from fractions import Fraction as Fr
A=list(itertools.combinations(range(6),2)); ia={q:i for i,q in enumerate(A)}; ib=lambda i,a:15+2*i+a
D=np.zeros((27,27,27),np.int64)
def sgn(s): return (-1)**sum(s[a]>s[b] for a in range(6) for b in range(a+1,6))
for a,b,c in itertools.permutations(A,3):
    if len(set(a+b+c))==6: D[ia[a],ia[b],ia[c]]=sgn(a+b+c)
for (i,j),k in ia.items():
    for u,v,s in ((ib(i,0),ib(j,1),1),(ib(i,1),ib(j,0),-1)):
        for q in itertools.permutations((k,u,v)): D[q]=s
def root(a,b):      # integer root element: component of E_ab in e6
    R=np.zeros((27,27),np.int64); R[a,b]=1; T=3*R+np.trace(R)*np.eye(27,dtype=np.int64)-3*(D[:,b,:]@D[:,a,:].T); return T//abs(T).max()
def inv(T): return not (np.einsum('ma,mbc->abc',T,D)+np.einsum('mb,amc->abc',T,D)+np.einsum('mc,abm->abc',T,D)).any()
E0=[root(ib(i,0),ib(i+1,0)) for i in range(5)]+[root(ib(3,1),ia[4,5])]; assert all(inv(x) and inv(x.T) for x in E0)
H0=[x@x.T-x.T@x for x in E0]; Cm=np.array([[np.trace(a@b)//6 for b in H0] for a in H0]); assert round(np.linalg.det(Cm))==3
hw=np.array([np.diag(h) for h in H0])              # weights of the 27
classes={'2A1':[0,2],'3A1':[0,2,4],'A2':[0,1],'A2+A1':[0,1,3],'2A2':[0,1,3,4],'A2+2A1':[1,2,4,5],'2A2+A1':[0,1,3,4,5],'A3+A1':[0,1,2,4],'A4':[0,1,2,3]}
def rref(rows):
    rows=[r for r in ([Fr(int(x)) if not isinstance(x,Fr) else x for x in r] for r in rows) if any(r)]; out=[]; n=len(rows[0]) if rows else 0; c=0
    while rows and c<n:
        k=next((i for i,r in enumerate(rows) if r[c]!=0),None)
        if k is not None:
            r=rows.pop(k); r=[x/r[c] for x in r]; rows=[[x-q[c]*y for x,y in zip(q,r)] if q[c]!=0 else q for q in rows]; out=[([x-q[c]*y for x,y in zip(q,r)] if q[c]!=0 else q) for q in out]+[r]; rows=[q for q in rows if any(q)]
        c+=1
    return out
def null(M,n):
    R=rref(M) if len(M) else []; piv=[next(i for i,x in enumerate(r) if x!=0) for r in R]; free=[i for i in range(n) if i not in piv]; out=[]
    for f in free:
        v=[Fr(0)]*n; v[f]=Fr(1)
        for r,p in zip(R,piv): v[p]=-r[f]
        l=np.lcm.reduce([x.denominator for x in v]); out.append([int(x*l) for x in v])
    return out
def torus(idx):
    return [np.array(v) for v in null(Cm[idx].tolist(),6)]
_Df=D.astype(float)
def Xi(Z):      # integer; computed in float64 (all intermediate integers far below 2^53) and rounded
    z=Z.astype(float); t=np.tensordot(_Df,z,([2],[1])); u=np.tensordot(np.tensordot(_Df,z,([2],[0])),_Df,([2],[2]))
    return np.rint(t+(u.transpose(0,2,1,3).reshape(729,729)@_Df.reshape(27,729).T).reshape(27,27,27)).astype(np.int64)
def setup(name,tor=None):
    idx=classes[name]; c=np.rint(np.linalg.solve(Cm[np.ix_(idx,idx)].astype(float),2*np.ones(len(idx)))).astype(int); E=sum(E0[i] for i in idx); F=sum(int(x)*E0[i].T for x,i in zip(c,idx)); H=E@F-F@E; assert not (H@E-E@H-2*E).any()
    tor=torus(idx) if tor is None else tor; h=np.diag(H); tw=[sum(int(q)*hw[i] for i,q in enumerate(t)) for t in tor]; blocks=collections.defaultdict(list)
    for a in range(27):
        for b in range(a):
            if h[a]+h[b]==0: blocks[tuple(int(t[a]+t[b]) for t in tw)].append((a,b))
    U=[];W=[]
    for wt,prs in sorted(blocks.items()):
        cols=[]
        for a,b in prs:
            Z=np.zeros((27,27),np.int64); Z[a,b]=1; Z[b,a]=-1; cols.append(np.concatenate([(E@Z+Z@E.T).ravel(),(F@Z+Z@F.T).ravel()]))
        M=np.array(cols).T; M=M[M.any(1)]; M=np.unique(M,axis=0)
        for v in null(M.tolist(),len(prs)):
            Z=np.zeros((27,27),np.int64)
            for x,(a,b) in zip(v,prs): Z[a,b]=x; Z[b,a]=-x
            assert not (E@Z+Z@E.T).any() and not (F@Z+Z@F.T).any(); U.append(Z); W.append(wt)
    X=[Xi(Z) for Z in U]; n=len(U); s1=[E,F,H]
    cov=np.array([[[int((x[M]*s).sum()) for M in range(27)] for s in s1] for x in X]).reshape(n,-1)     # tr(X_M s)
    pol={}; 
    for i in range(n):
        for j in range(i,n):
            c_=np.tensordot(U[i],X[j],([1],[0])); 
            if j!=i: c_=c_+np.tensordot(U[j],X[i],([1],[0]))
            pol[i,j]=c_.ravel()
    keys=sorted(pol); wk=collections.defaultdict(list)
    for k in keys: wk[tuple(np.array(W[k[0]])+np.array(W[k[1]])) if W[0] else ()].append(k)
    eqs=[]
    for wt,ks in wk.items():
        M=np.array([pol[k] for k in ks]).T; M=M[M.any(1)]
        if len(M): M=np.unique(M,axis=0); eqs+=[{k:x for k,x in zip(ks,r) if x!=0} for r in rref(M.tolist())]
    return dict(name=name,E=E,F=F,H=H,U=U,W=W,X=X,cov=cov,eqs=eqs,tor=tor)
def show(e): return ' '.join('%+g x%dx%d'%(float(c),*k) for k,c in e.items())
if __name__=='__main__':
    import time,sys; t0=time.time()
    for name in sys.argv[1:]:
        s=setup(name); n=len(s['U']); lc=rref(s['cov'].T.tolist()); print('%s dim U %d, torus %s, weights %s'%(name,n,[t.tolist() for t in s['tor']],s['W'])); print('  covector coordinates:',[' '.join('%+g x%d'%(float(x),i) for i,x in enumerate(r) if x) for r in lc]); print('  %d constraints:'%len(s['eqs']))
        for e in s['eqs'][:40]: print('    ',show(e))
        print('  %.2f s'%(time.time()-t0),flush=True)
