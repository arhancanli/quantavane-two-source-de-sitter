# EXACT.  Solvable gauge algebras: F = coordinate singular subspace of dimension f = 1,2,3; L_F = {Theta in 351 : X_{xy}^l = 0 for l in F}.
# (a) V_F = 5 sum_{k in F} tr X_k^2 + sum_M |X_M|^2 is positive semidefinite on L_F (LDL^t over Q, block by block); (b) all weights of L_F under the grading element H_F have the same sign;
# (c) a rank-3 covector g has L_g = 0 (rank mod p).  Integer arithmetic; X is sqrt(10) times the physical one, which does not matter here.
import sys, time, collections; t0=time.time(); PART=sys.argv[1] if len(sys.argv)>1 else 'abcd'; sys.argv=['x','A4']; exec(open('uorb.py').read().split("if __name__=='__main__':")[0])
wt=[tuple(int(hw[i][a]) for i in range(6)) for a in range(27)]
def LF(F):
    bl=collections.defaultdict(list); out=[]; W=[]
    for a in range(27):
        for b in range(a): bl[tuple(x+y for x,y in zip(wt[a],wt[b]))].append((a,b))
    for w,prs in bl.items():
        Zs=[]
        for a,b in prs: Z=np.zeros((27,27),np.int64); Z[a,b]=1; Z[b,a]=-1; Zs.append(Z)
        Xs=[Xc[a,b] for a,b in prs]; M=np.array([x[:,:,F].ravel() for x in Xs]).T; M=M[M.any(1)]; M=np.unique(M,axis=0) if len(M) else M
        for v in nullp(M,len(prs)): 
            x=sum(int(c)*X for c,X in zip(v,Xs)); assert not x[:,:,F].any(); out.append(x); W.append(w)
    return np.array(out),W
Xc={}
for a in range(27):
    for b in range(a): Z=np.zeros((27,27),np.int64); Z[a,b]=1; Z[b,a]=-1; Xc[a,b]=Xi(Z)
print('table of X: %.2f s'%(time.time()-t0),flush=True)
def psd(M):     # exact LDL^t; returns (number of positive pivots, number of zeros) or None if a negative pivot or an indefinite zero pivot occurs
    A=[[Fr(int(x)) for x in r] for r in M]; n=len(A); pos=0; act_=list(range(n))
    while act_:
        i=next((k for k in act_ if A[k][k]!=0),None)
        if i is None: return (pos,len(act_)) if all(A[a][b]==0 for a in act_ for b in act_) else None
        if A[i][i]<0: return None
        pos+=1; act_.remove(i); d_=A[i][i]
        for a in act_:
            if A[a][i]!=0:
                q=A[a][i]/d_
                for b in act_: A[a][b]-=q*A[i][b]
    return pos,0
for nm,F in () if 'a' not in PART else (('f=1  A01',[ia[0,1]]),('f=2  A01,A02',[ia[0,1],ia[0,2]]),('f=3  A01,A02,A03',[ia[0,1],ia[0,2],ia[0,3]])):
    L,W=LF(F); n=len(L); fl=L.reshape(n,-1).astype(float); G=np.rint(fl@fl.T).astype(np.int64)
    for k in F: a=L[:,k].reshape(n,-1).astype(float); b=L[:,k].transpose(0,2,1).reshape(n,-1).astype(float); G=G+5*np.rint(a@b.T).astype(np.int64)
    G=(G+G.T)//2 if not ((G+G.T)%2).any() else (G+G.T); lab=list(range(n))
    def find(i):
        while lab[i]!=i: i=lab[i]
        return i
    for i,j in zip(*np.nonzero(G)): lab[find(i)]=find(j)
    cp=collections.defaultdict(list)
    for i in range(n): cp[find(i)].append(i)
    r=[psd(G[np.ix_(c,c)]) for c in cp.values()]
    # grading element: H in the Cartan algebra commuting with the Levi algebra of Stab(F): F has one eigenvalue; H = projection of the sum of the weights of F
    s=np.array([sum(wt[k][i] for k in F) for i in range(6)]); h=np.rint(np.linalg.inv(Cm.astype(float))*3).astype(int)@s          # 3 C^{-1} s : element dual to the sum of the weights
    val=lambda w:int(np.dot(w,h)); fw=sorted({val(wt[k]) for k in F}); lw=collections.Counter(val(w) for w in W)
    hv=np.array([val(x) for x in wt]); nz=np.nonzero(L.any((0,1))); lev=sorted({int(hv[P]-hv[y]) for y,P in zip(*nz)})
    print('%-18s dim L_F %d  blocks %d (largest %d)  positive semidefinite: %s, zero directions %s'%(nm,n,len(r),max(map(len,cp.values())),all(x is not None for x in r),sum(x[1] for x in r if x)),'| H on F',fw,'weights of L_F',dict(sorted(lw.items())),'| levels of the image',lev,' %.2f s'%(time.time()-t0),flush=True)
rng=np.random.default_rng(5); g=np.zeros(27,np.int64); g[ia[0,1]]=1; g[ia[2,3]]=2; g[ia[4,5]]=3; pr=rng.integers(-3,4,size=(729,360)); M=np.array([(Xc[a,b]@g).ravel()@pr for a in range(27) for b in range(a)]); 
print('rank-3 covector: L_g has dimension <=',351-len(rrefp(M)),' %.2f s'%(time.time()-t0))
