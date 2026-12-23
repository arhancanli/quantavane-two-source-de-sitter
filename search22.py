# search critical points in the 22-scalar sector (invariant under S1,S2) of the dyonic ISO(7) theory; saves the two vacua P23715872, P355983403
from ops import *
import sys,json,ops
import os
if not os.path.exists('signs.json'): sys.exit('search22: signs.json missing')
ops.UP,ops.SX,ops.S2,ops.DIR,ops.SGN=json.load(open('signs.json')); UP=ops.UP
seed=int(sys.argv[1]); tmax=float(sys.argv[2]); t0=time.time()
X=Xtensor(1.0); B=basis_p(UP)
def sgn56(s): 
    v=np.array([s[i]*s[j] for (i,j) in P]); return np.r_[v,v]
S1=sgn56([1,1,1,-1,-1,-1,-1,1]); S2=sgn56([1,-1,-1,1,1,-1,-1,1])
b=np.array([p for p in B if max(abs(p*np.outer(S1,S1)-p).max(),abs(p*np.outer(S2,S2)-p).max())<1e-12]); print('sector dimension',len(b)); n=len(b)
def gh(S,hess=True):
    Y,_=dressed(X,S); q=(Y+7*Y.transpose(0,2,1))/672
    def dl(W): return np.array([(-np.tensordot(p,W,(1,0))-(np.tensordot(p,W,(1,1)).transpose(1,0,2))+W@p).ravel() for p in b])
    dY=dl(Y); g=2*dY@q.ravel(); V=np.sum(Y*q)
    dq=dl(q); qdY=(dY+7*dY.reshape(n,56,56,56).transpose(0,1,3,2).reshape(n,-1))/672
    return V,g,2*(dY@qdY.T)+dq@dY.T+dY@dq.T
rng=np.random.default_rng(seed); VG=None
V0,_,_=gh(point(np.array([a+1j*c for a,c in VAC['G2']]),X)); print('V(G2)',V0)
found={}; tries=0
while time.time()-t0<tmax and not (os.path.exists('S_g.npy') and os.path.exists('S_h.npy')):
    tries+=1; S=point(np.full(7,-.4+.7j),X)@expm(np.tensordot(rng.normal(size=n)*rng.choice([.3,.6,1.,1.6]),b,(0,0)))
    ok=False
    for it in range(25):
        V,g,h=gh(S); ng=np.linalg.norm(g)/abs(V)
        if not np.isfinite(ng) or abs(V)>1e4*abs(V0): break
        if ng<1e-11: ok=True; break
        w,U=np.linalg.eigh(h); c=U.T@g; m=abs(w)>1e-7*abs(w).max(); st=-(U[:,m]*(c[m]/w[m])).sum(1); l=np.linalg.norm(st); S=S@expm(np.tensordot(st*min(1,1.2/l),b,(0,0)))
    if ok:
        r=round(V/V0*(2**(16/3)/3**.5),5)
        if r not in found: found[r]=1; w=np.linalg.eigvalsh(h); print('%.6f'%(-r),'it',it,'t %.0f'%(time.time()-t0),flush=True)
        else: found[r]+=1
        for nm,t in (('g',23.715872),('h',35.5983403)):
            if abs(r-t)<2e-4: (np.save('S_%s.npy'%nm,S) if not os.path.exists('S_%s.npy'%nm) else None); print('FOUND',nm,r,flush=True)
print('tries',tries,'distinct',len(found),sorted(found.items())[:200])
