"""Cover of a part of the chamber by boxes, one certificate with CONSTANT multipliers on each box, valid for all Y (signature (6-q,q)).   X = 2x.
Certificate on a box:  D(Y,Y) + Q(Y, xi Y + Y xi) = a Q(Y,P) - b Q(Y,N) + Rem,  D = sum_r m_r dV/dX_r, m_r real, xi = diag constant on planes with trace 0, (6-q)a+qb > 0.
Rem >= 0 because three 6x6 and twelve 2x2 matrices K(X) are >= 0 (squares, minors of P, <P x N, W>, W >= 0, terms in PN = 0; for N: minors (q=1), 2tr(wNwN)-(tr wN)^2 and minors (q=2)).
K(X) is linear in the tensor product of the four curves f(X_r) = (1, e^X, e^-X, e^2X, e^-2X).  On |X_r - X0_r| <= w each curve is written as cubic Taylor polynomial + remainder; a cubic arc lies in the
convex hull of its 4 Bernstein points, so K lies in the hull of 4^4 = 256 matrices (+ remainder): it is enough to check these (Cholesky-type eigenvalue test with a margin larger than the rounding and remainder errors).
usage: cover.py q SECONDS PART PARTS XMAX DELTA     (PART of PARTS: the root boxes are dealt out)   |   cover.py test
Skipped, because proved by hand (CLAIM_M.md): boxes inside the region of Theorem M or of Theorem L; and boxes outside the chamber.  Boxes with max(X3,|X4|) < DELTA are NOT covered and are counted."""
import sys, time, itertools, warnings; warnings.filterwarnings('ignore'); t0=time.time()
import numpy as np
from certificate import forms, KEYS, DIM, IN, Lb, Tb, BA, TL, TT, TK, TO, lin
PL=('p+','p-','z')
class Poly:
    """K-independent tensors: values of D_r and Q blocks at the 4^4 points of (E1..E4) needed for exact multilinear representation.  Curve basis g(X)=(1,E,1/E,E^2,1/E^2); every block entry is a sum of products of one
    basis function per r.  Coefficients are found once by solving a linear system at 5^4 points (checked)."""
    def __init__(S):
        nod=np.log(np.array([.5,.8,1.25,2.,3.])); B=np.array([[1,np.exp(x),np.exp(-x),np.exp(2*x),np.exp(-2*x)] for x in nod]); Bi=np.linalg.inv(B); vals=[]
        for ix in itertools.product(range(5),repeat=4):
            x=nod[list(ix)]; c,s=np.cosh(x),np.sinh(x); vals.append(S.raw(c,s))
        V=np.array(vals).reshape(5,5,5,5,-1)
        for ax in range(4): V=np.moveaxis(np.tensordot(Bi,np.moveaxis(V,ax,0),1),0,ax)
        S.co=V.reshape(625,-1); q=np.round(S.co*64)/64; assert np.abs(q-S.co).max()<1e-6; S.co=q;   # exact values: V and its derivatives are sums of products of at most four cosh or sinh (factors 1/2) with integer coefficients, one more factor 1/2 from the blocks: multiples of 1/32
        rng=np.random.default_rng(0); x=rng.normal(size=4)*.7; assert np.abs(S.at(x)-S.raw(np.cosh(x),np.sinh(x))).max()<1e-7*np.abs(S.at(x)).max()
    @staticmethod
    def raw(c,s):    # flat vector: for r=0..3 the blocks of dQ/dX_r, then Q ; order KEYS
        out=[]
        for r in range(4):
            t=s[r]/c[r]; D,Q,_=forms(c,s,[(b/a)**2 for a,b in zip(c,s)],[1./t if i==r else 0. for i in range(4)]); out+=[np.array(D[k],float).ravel() for k in KEYS]
        return np.concatenate(out+[np.array(Q[k],float).ravel() for k in KEYS])
    def g(S,x): return np.array([1,np.exp(x),np.exp(-x),np.exp(2*x),np.exp(-2*x)])
    def comb(S,G):   # G: list of 4 arrays (n_r,5) -> all products
        T=S.co.reshape(5,5,5,5,-1)
        for r in range(4): T=np.moveaxis(np.tensordot(G[r],np.moveaxis(T,r,0),1),0,r)
        return T
    def at(S,x): return S.comb([S.g(v)[None] for v in x]).reshape(-1)
    def hull(S,x,w):
        """Bernstein points of the cubic Taylor arcs (4 per r) and the bound of the remainder: |K - hull| <= err (entrywise, for the flat vector)"""
        G=[]; Er=[]; A=np.array([[1,-1,1,-1],[1,-1/3,-1/3,1],[1,1/3,-1/3,-1],[1,1,1,1]])   # Bernstein coefficients of 1,h,h^2,h^3 on [-1,1]
        for v,ww in zip(x,w):
            k=np.array([0,1,-1,2,-2.]); g=S.g(v); tay=np.array([g*(k*ww)**j/[1,1,2,6][j] for j in range(4)]); G.append(A@tay); Er.append(g*np.abs(k*ww)**4/24*np.exp(np.abs(k)*ww))
        V=S.comb(G).reshape(256,-1); ab=np.abs(S.co).reshape(5,5,5,5,-1); up=[np.abs(q).max(0) for q in G]; tot=0
        for mask in range(1,16):
            T=ab
            for r in range(4): T=np.moveaxis(np.tensordot((Er[r] if mask>>r&1 else up[r])[None],np.moveaxis(T,r,0),1),0,r)
            tot=tot+T.reshape(-1)
        T=ab           # rounding of the hull points, as in scover.Mode.hull: 2e-14 times the sum of the absolute values of the terms
        for r in range(4): k=np.array([0,1,-1,2,-2.]); T=np.moveaxis(np.tensordot(np.exp(k*x[r]+np.abs(k)*w[r])[None],np.moveaxis(T,r,0),1),0,r)
        return V,tot*(1+1e-9)+2e-14*T.reshape(-1)
PY=Poly(); SL={}; p_=0
for r in range(5):
    for k in KEYS: SL[r,k]=(p_,DIM[k]); p_+=DIM[k]**2
def blk(v,r,k): i,n=SL[r,k]; return v[...,i:i+n*n].reshape(v.shape[:-1]+(n,n))
def xim(xi,k): return xi[:,None]+xi[None] if k in PL else np.full((1,1),xi[IN[int(k[2])][0]]+xi[IN[int(k[2])][1]])
class SDP:
    def __init__(S,q,npt=17):
        import cvxpy as cp; S.cp=cp; S.q=q; S.m=cp.Variable(4); S.a,S.b,S.t=cp.Variable(),cp.Variable(),cp.Variable(); S.xi=cp.Variable(3); S.th=cp.Variable(3); psd=lambda bl:{k:cp.Variable((len(v),len(v)),PSD=True) if len(v)>1 else cp.Variable((1,1),nonneg=True) for k,v in bl.items()}
        S.W=[psd(Lb),psd(Tb),psd(Lb) if q==2 else {k:cp.Variable((len(v),len(v)),symmetric=len(v)>1) for k,v in Lb.items()},psd(BA) if q==2 else {}]; con=[cp.sum(S.xi)==0,(6-q)*S.a+q*S.b>=.1,cp.sum(S.m[0:1])<=50]; S.par=[]; XX={k:(cp.reshape(S.xi,(3,1),order='C')@np.ones((1,3))+np.ones((3,1))@cp.reshape(S.xi,(1,3),order='C') if k in PL else cp.reshape(S.xi[IN[int(k[2])][0]]+S.xi[IN[int(k[2])][1]],(1,1),order='C')) for k in KEYS}
        for _ in range(npt):
            par={(r,k):cp.Parameter((DIM[k],DIM[k])) for r in range(5) for k in KEYS}; S.par.append(par)
            for k in KEYS:
                Q=par[4,k]; D=sum(S.m[r]*par[r,k] for r in range(4))+cp.multiply(XX[k],Q); PP=D-S.a*Q-lin(TL,S.W[0],k); NN=D-S.b*Q-lin(TL,S.W[2],k)-lin(TK,S.W[3],k); PN=-D+(S.a+S.b)*Q/2-lin(TT,S.W[1],k)/2-sum(S.th[r]*TO[r][k] for r in range(3))/2
                M=cp.bmat([[PP,PN],[PN.T,NN]]); con.append((M+M.T)/2-S.t*np.eye(2*DIM[k])>>0)
        S.pr=cp.Problem(cp.Maximize(S.t),con+[S.t<=1])
    def solve(S,pts,scale):
        for v,par in zip(pts,S.par):
            for (r,k),p in par.items(): p.value=blk(v,r,k)/scale
        try: S.pr.solve(solver='CLARABEL')
        except Exception: return None
        if S.t.value is None or S.t.value<=0: return None
        return dict(m=S.m.value,a=float(S.a.value),b=float(S.b.value),xi=S.xi.value-S.xi.value.mean(),th=S.th.value,W=[{k:np.array(v.value) for k,v in w.items()} for w in S.W])
def final(sol,q):
    """the matrices W as they are tested and stored: symmetric, and those that must be >= 0 shifted by 1e-9"""
    W=[]
    for i,w in enumerate(sol['W']):
        w={k:(M+M.T)/2 for k,M in w.items()}; W.append({k:M+1e-9*np.eye(len(M)) for k,M in w.items()} if i in (0,1,3) or q==2 else w)
    return dict(sol,W=W)
def verify(sol,V,err,scale,q):
    """all blocks >= 0 at the 256 hull points with margin > remainder + rounding (exp of numpy: error below 4 units in the last place assumed); sol comes from `final`"""
    if not (6-q)*sol['a']+q*sol['b']>1e-6: return False
    W=[]
    for i,w in enumerate(sol['W']):
        if (i in (0,1,3) or q==2) and any(np.linalg.eigvalsh(M)[0]<1e-12*max(1,np.abs(M).max()) for M in w.values()): return False
        W.append(w)
    V,err=V/scale,err/scale; m,a,b,xi=sol['m'],sol['a'],sol['b'],sol['xi']
    for k in KEYS:
        n=DIM[k]; z=np.zeros((n,n)); X=xim(xi,k); Q=blk(V,4,k); D=sum(m[r]*blk(V,r,k) for r in range(4))+X*Q; eQ=blk(err,4,k); eD=sum(abs(m[r])*blk(err,r,k) for r in range(4))+np.abs(X)*eQ
        L=[lin(TL,W[0],k)+z,lin(TT,W[1],k)+z,lin(TL,W[2],k)+z,lin(TK,W[3],k)+z]; O=sum(sol['th'][r]*TO[r][k] for r in range(3)); PP=D-a*Q-L[0]; NN=D-b*Q-L[2]-L[3]; PN=-D+(a+b)/2*Q-L[1]/2-O/2
        M=np.concatenate([np.concatenate([PP,PN],2),np.concatenate([np.swapaxes(PN,1,2),NN],2)],1); M=(M+np.swapaxes(M,1,2))/2; e=max((eD+abs(a)*eQ).sum(1).max(),(eD+abs(b)*eQ).sum(1).max())+(eD+abs(a+b)/2*eQ).sum(1).max(); size=(np.abs(D).max()+(abs(a)+abs(b))*np.abs(Q).max()+sum(np.abs(l).max() for l in L)+np.abs(O).max())
        if np.linalg.eigvalsh(M)[:,0].min()<=e+1e-11*size: return False
    return True
def in_M(lo,hi,q):   # box inside Theorem M
    return hi[0]<=((1. if q==1 else .75) if lo[3]>=0 else (.7 if q==1 else .5))
def in_L(lo,hi):     # box (cut with the chamber) inside Theorem L: worst corners
    if lo[1]<=0 or lo[2]<=0: return False
    t=[np.tanh(max(abs(lo[i]),abs(hi[i]))) for i in (1,2,3)]; k=t[0]*t[1]*t[2]/np.tanh(lo[0]); c=[np.cosh(max(lo[1],0)),np.cosh(max(lo[2],0)),np.cosh(0 if lo[3]<=0<=hi[3] else min(abs(lo[3]),abs(hi[3])))]
    if k>=1-1e-9 or sum(1/(1+v*v*(1-k)) for v in c)>=1-1e-9: return False
    if lo[3]>=0: return True      # phi >= 2 s1 sigma - 2 pi' > 0 when X2, X3 > 0
    s=np.sinh; b4=max(abs(lo[3]),abs(hi[3])); w=max(lo[0],lo[1]+lo[2]-b4)  # phi > 0 from s1^2 > S' only
    return s(w)**2>s(hi[1])**2+s(hi[2])**2+s(b4)**2+1e-9
def outside(lo,hi):  # no point of the chamber X1>=X2>=X3>=|X4|, X1>=X2+X3+X4
    return hi[0]<lo[1] or hi[1]<lo[2] or hi[2]<max(lo[3],-hi[3],0) or hi[0]<lo[1]+lo[2]+lo[3]
def run(q,lim,part,parts,xmax,delta,h0=.4):
    S=SDP(q); st=dict(cert=0,M=0,L=0,out=0,tube=0,small=0); vol=dict(cert=0.,tube=0.,small=0.,open=0.); n=[int(np.ceil(v/h0)) for v in (xmax,xmax,xmax,2*xmax)]; roots=[]
    for ix in itertools.product(*map(range,n)):
        lo=np.array(ix)*h0-np.array([0,0,0,xmax]); hi=lo+h0
        if not outside(lo,hi): roots.append((lo,hi))
    todo=[b for i,b in enumerate(roots) if i%parts==part]; print('q',q,'root boxes',len(roots),'in this part',len(todo),flush=True); last=t0; mine=len(todo)
    while todo and time.time()-t0<lim:
        lo,hi=todo.pop()
        if outside(lo,hi): st['out']+=1; continue
        if in_M(lo,hi,q): st['M']+=1; continue
        if in_L(lo,hi): st['L']+=1; continue
        if hi[2]<=delta and max(abs(lo[3]),abs(hi[3]))<=delta+1e-12: st['tube']+=1; vol['tube']+=np.prod(hi-lo); continue
        x,w=(lo+hi)/2,(hi-lo)/2; done=False
        if w.max()<=.2001:
            V,err=PY.hull(x,w); sc=np.cosh(x).prod(); pts=[PY.at(x)]+[PY.at(x+w*np.array(e)) for e in itertools.product((-1,1),repeat=4)]; sol=S.solve(pts,sc); done=sol is not None and verify(sol,V,err,sc,q)
        if done: st['cert']+=1; vol['cert']+=np.prod(hi-lo); continue
        if w.max()<.006: st['small']+=1; vol['small']+=np.prod(hi-lo); print('NOT CERTIFIED at the smallest size',np.round(x,4),flush=True); continue
        r=int(np.argmax(w*np.array([1,1,1.3,1.3]))); mid=x[r]; a_,b_=hi.copy(),lo.copy(); a_[r]=mid; b_[r]=mid; todo+=[(lo,a_),(b_,hi)]
        if time.time()-last>600: last=time.time(); print('%.0f s'%(time.time()-t0),st,'open',len(todo),flush=True)
    vol['open']=sum(np.prod(h-l) for l,h in todo); print('RESULT q %d part %d of %d xmax %.2f delta %.3f:'%(q,part,parts,xmax,delta),'FINISHED' if not todo else 'TIME LIMIT, open boxes %d'%len(todo),st,{k:float('%.4g'%v) for k,v in vol.items()},'%.0f s'%(time.time()-t0))
if __name__=='__main__':
    if sys.argv[1]=='test':
        rng=np.random.default_rng(1); x=np.array([1.6,.8,.5,-.2]); w=np.array([.1,.1,.1,.1]); V,err=PY.hull(x,w); bad=0
        for _ in range(200): y=x+w*rng.uniform(-1,1,4); v=PY.at(y); u=rng.normal(size=V.shape[1]); bad+=not (V@u).min()-err@np.abs(u)-1e-9<=v@u<=(V@u).max()+err@np.abs(u)+1e-9
        print('hull test: violations',bad,'of 200; relative size of the remainder %.1e'%(err.max()/np.abs(V).max()),'%.1f s'%(time.time()-t0)); T=[]
        for q in (1,2):
            S=SDP(q)
            for x in ([1.6,.8,.5,.2],[1.4,1.,.6,-.4],[2.4,1.4,.4,.2]):
                r=[]
                for w in (.2,.1,.05):
                    x=np.array(x); ww=np.full(4,w); V,err=PY.hull(x,ww); sc=np.cosh(x).prod(); t1=time.time(); sol=S.solve([PY.at(x)]+[PY.at(x+ww*np.array(e)) for e in itertools.product((-1,1),repeat=4)],sc); r.append((w,sol is not None,sol is not None and verify(sol,V,err,sc,q),round(time.time()-t1,1)))
                    if r[-1][2]: break
                print('q',q,'X',x,'(half-width in X, solved, verified, s)',r,flush=True)
        print('RESULT test',bad==0)
    else: a=sys.argv; run(int(a[1]),float(a[2]),int(a[3]),int(a[4]),float(a[5]),float(a[6]))
