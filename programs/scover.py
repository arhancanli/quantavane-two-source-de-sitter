"""Signature-free certificates on boxes.   X = 2x in the chamber X1>=X2>=X3>=|X4|, X1>=X2+X3+X4.
At a critical point sum_r m_r dV/dX_r = 0 and Q(Y,(wY+Yw)/2) = 2 lam (w2+w3+w4), V = 6 lam, for real m_r and w = diag(w2,w3,w4,w2,w3,w4).
Rem(Y) = sum_r m_r dV/dX_r (Y,Y) - Q(Y,(wY+Yw)/2) is a direct sum of three 3x3 forms and twelve 1x1 forms.  If w2+w3+w4 = 1 and Rem >= 0 for all symmetric Y then lam <= 0:
no critical point with V > 0 at this X, for ANY signature of Y.  On a box one constant (m,w) is found by a small conic program; the check is separate:
every entry is an exact Laurent polynomial in e^X_r with exponents -2..2; on |X_r-x_r| <= h_r each power is a cubic polynomial + remainder, a cubic arc lies in the hull of its 4 Bernstein points,
so the forms lie in the hull of 4^4 = 256 forms, up to a remainder that is bounded; positivity at the 256 points with a margin is enough.
usage: scover.py run PART PARTS SECONDS XMAX RHO [STATEFILE]  |  scover.py sample N SEED SECONDS XMAX RHO  |  scover.py test"""
import sys, time, itertools, json, os
import numpy as np
from fractions import Fraction as Fr
T0=time.time(); IN={1:(1,2),2:(0,2),3:(0,1)}
# ---------- exact Laurent polynomials: dict exponent 4-tuple -> Fraction
class L:
    def __init__(s,d): s.d={k:v for k,v in d.items() if v}
    def __add__(a,b): b=b if isinstance(b,L) else L({(0,)*4:Fr(b)}); d=dict(a.d); [d.__setitem__(k,d.get(k,0)+v) for k,v in b.d.items()]; return L(d)
    __radd__=__add__
    def __neg__(a): return L({k:-v for k,v in a.d.items()})
    def __sub__(a,b): return a+(-b if isinstance(b,L) else -Fr(b))
    def __mul__(a,b):
        if not isinstance(b,L): return L({k:v*b for k,v in a.d.items()})
        d={}
        for k,v in a.d.items():
            for l,u in b.d.items(): n=tuple(i+j for i,j in zip(k,l)); d[n]=d.get(n,0)+v*u
        return L(d)
    __rmul__=__mul__
    def dif(a,r): return L({k:v*k[r] for k,v in a.d.items()})
def e(r,n): return L({tuple(n if i==r else 0 for i in range(4)):Fr(1)})
C=[(e(r,1)+e(r,-1))*Fr(1,2) for r in range(4)]; S=[(e(r,1)-e(r,-1))*Fr(1,2) for r in range(4)]; one=L({(0,)*4:Fr(1)})
def forms():
    """entries of V: for each 3x3 form the diagonal and the entries at IN[u] ; then the scalars (planes (s,t) of each)"""
    P=C[0]*C[1]*C[2]*C[3]; pi=S[0]*S[1]*S[2]*S[3]; SS=sum((s*s for s in S),one*0); dia=[P-pi-1,P+pi+one,SS+4]; off=[[],[],[]]; sc=[]
    for u in (1,2,3):
        i,j=IN[u]; a,b=i+1,j+1; c1,c2,s1,s2=C[0]*C[u],C[a]*C[b],S[0]*S[u],S[a]*S[b]; g1=S[0]*S[0]+S[u]*S[u]; g2=S[a]*S[a]+S[b]*S[b]
        off[0].append(-(c1+c2)); off[1].append(-(c1-c2)); off[2].append((s1+s2)*(-2))
        for g in (1,-1): sc.append((c1*(g2+4)-s1*g2*g+s2*(2*g),(i,j))); sc.append((c2*(g1+4)-s2*g1*g+s1*(2*g),(i,j)))
    return dia,off,sc
DIA,OFF,SC=forms()
ENT=[DIA[k] for k in range(3)]+[OFF[k][u] for k in range(3) for u in range(3)]+[q for q,_ in SC]; NE=len(ENT)     # 3+9+12 = 24
COEF=np.zeros((5,5,5,5,5,NE))         # exponents+2, derivative r (4 = none), entry
for j,q in enumerate(ENT):
    for r in range(5):
        for k,v in (q.dif(r) if r<4 else q).d.items():
            COEF[tuple(i+2 for i in k)+(r,j)]=float(v); assert Fr(float(v))==v     # dyadic: exact in floating point
FLAT=COEF.reshape(5,5,5,5,-1); KX=np.array([-2.,-1,0,1,2])
def contract(G):
    T=FLAT
    for r in range(4): T=np.moveaxis(np.tensordot(G[r],np.moveaxis(T,r,0),1),0,r)
    return T
def at(x): return contract([np.exp(KX*v)[None] for v in x]).reshape(5,NE)
BERN=np.array([[1,-1,1,-1],[1,-1/3,-1/3,1],[1,1/3,-1/3,-1],[1,1,1,1]])   # Bernstein coefficients of 1,t,t^2,t^3 on [-1,1]
def hull(x,h):
    G=[]; Er=[]
    for v,w in zip(x,h):
        g=np.exp(KX*v); t=np.array([g*(KX*w)**j/[1,1,2,6][j] for j in range(4)]); G.append(BERN@t); Er.append(g*np.abs(KX*w)**4/24*np.exp(np.abs(KX)*w))
    V=contract(G); tot=np.zeros((5,NE)); up=[np.abs(g).max(0) for g in G]
    # one direction in remainder: the other directions are kept as hull values (cancellations are kept); two or more: absolute values
    for r in range(4):
        T=FLAT
        for i in range(4):
            if i!=r: T=np.moveaxis(np.tensordot(G[i],np.moveaxis(T,i,0),1),0,i)
        T=np.abs(np.moveaxis(T,r,0)).reshape(5,-1,5*NE).max(1); tot+=(Er[r][:,None]*T).sum(0).reshape(5,NE)
    ab=np.abs(FLAT)
    for mask in range(16):
        if bin(mask).count('1')<2: continue
        T=ab
        for r in range(4): T=np.moveaxis(np.tensordot((Er[r] if mask>>r&1 else up[r])[None],np.moveaxis(T,r,0),1),0,r)
        tot+=T.reshape(5,NE)
    return V.reshape(-1,5,NE),tot*(1+1e-9)
# ---------- Rem as linear function of p = (m1..m4,w2,w3,w4): arrays of shape (...,7)
def lin3(v,k):      # 3x3 forms: returns (...,6,7): 11,22,33,(pair u=1),(u=2),(u=3)
    out=np.zeros(v.shape[:-2]+(6,7)); D=v[...,k]                     # (...,5)
    for s in range(3): out[...,s,:4]=D[...,:4]; out[...,s,4+s]=-D[...,4]
    for u in range(3):
        i,j=IN[u+1]; O=v[...,3+3*k+u]; out[...,3+u,:4]=O[...,:4]; out[...,3+u,4+i]=-O[...,4]/2; out[...,3+u,4+j]=-O[...,4]/2
    return out
def lin1(v):
    out=np.zeros(v.shape[:-2]+(12,7))
    for n,(_,(i,j)) in enumerate(SC): O=v[...,12+n]; out[...,n,:4]=O[...,:4]; out[...,n,4+i]=-O[...,4]/2; out[...,n,4+j]=-O[...,4]/2
    return out
def solve(pts):
    """best constant (m,w), w2+w3+w4 = 1, for a list of points (floating point, only a proposal)"""
    import clarabel; from scipy import sparse
    c0=pts[0]; rows=[]; b=[]; cones=[]; r2=np.sqrt(2.); sc1=1/np.maximum(np.abs(c0[4,12:]),1); lin=[]
    A=[np.r_[np.zeros(4),1,1,1,0][None]]; b=[np.array([1.])]; cones=[clarabel.ZeroConeT(1)]
    M=np.concatenate([lin1(v)*sc1[:,None] for v in pts]); A.append(np.concatenate([-M,np.ones((len(M),1))],1)); b.append(np.zeros(len(M))); A.append(np.r_[np.zeros(7),1][None]); b.append(np.array([1.])); cones.append(clarabel.NonnegativeConeT(len(M)+1))
    for k in range(3):
        d=1/np.sqrt(max(abs(c0[4,k]),1)+2)
        for v in pts:
            m=lin3(v,k)*d*d; z=np.zeros((6,8))   # upper triangle, column order: 11,12,22,13,23,33 ; pairs: u=3 -> (1,2), u=2 -> (1,3), u=1 -> (2,3)
            for row,(src,f,t) in enumerate(((0,1,1),(5,r2,0),(1,1,1),(4,r2,0),(3,r2,0),(2,1,1))): z[row,:7]=-f*m[src]; z[row,7]=t
            A.append(z); b.append(np.zeros(6)); cones.append(clarabel.PSDTriangleConeT(3))
    A=sparse.csc_matrix(np.concatenate(A)); b=np.concatenate(b); st=clarabel.DefaultSettings(); st.verbose=False; st.max_iter=60
    q=np.zeros(8); q[7]=-1; s=clarabel.DefaultSolver(sparse.csc_matrix((8,8)),q,A,b,cones,st).solve(); p=np.array(s.x)
    return (p[:7],p[7]) if np.isfinite(p).all() else (None,-1)
def check(p,V,err):
    """margin test at the 256 points; rounding: 1e-13 relative to the sum of absolute values"""
    p=np.asarray(p,float)
    if not p[4]+p[5]+p[6]>0: return False
    ap=np.abs(p); L1=lin1(V)@p; e1=np.abs(lin1(np.abs(err)))@ap; z1=(np.abs(lin1(np.abs(V)))@ap).max(0)
    if (L1.min(0)<=e1+1e-13*z1).any(): return False
    for k in range(3):
        m=lin3(V,k)@p; e3=np.abs(lin3(np.abs(err),k))@ap; z3=(np.abs(lin3(np.abs(V),k))@ap).max(); M=np.empty((len(m),3,3)); E=np.empty((3,3))
        for (i,j),s in (((0,0),0),((1,1),1),((2,2),2),((1,2),3),((0,2),4),((0,1),5)): M[:,i,j]=M[:,j,i]=m[:,s]; E[i,j]=E[j,i]=e3[s]
        if np.linalg.eigvalsh(M)[:,0].min()<=E.sum(1).max()+1e-12*z3: return False
    return True
CORN=np.array(list(itertools.product((-1,1),repeat=4)))
class Mode:
    """forms F_n (n = 0..N-1) as Laurent polynomials; Rem = sum_n p_n F_n with sign and weights given by LINK.  mode 'plain': m constant.  mode 'coth': m1 = p0 coth X1 + p2, m2 = p1 coth X2 + p3, m3 = p4, m4 = p5, all multiplied by sinh X1 sinh X2 > 0"""
    def __init__(S_,coth):
        S_.coth=coth; s12=S[0]*S[1]; ex=3 if coth else 2; S_.K=[np.arange(-ex,ex+1.)]*2+[np.arange(-2,3.)]*2; fs=[]
        for q in ENT:
            d=[q.dif(r) for r in range(4)]; fs.append([C[0]*S[1]*d[0],S[0]*C[1]*d[1],s12*d[0],s12*d[1],s12*d[2],s12*d[3],s12*q] if coth else d+[q])
        S_.nm=6 if coth else 4; S_.co=np.zeros([len(k) for k in S_.K]+[S_.nm+1,NE]); of=[int(-k[0]) for k in S_.K]
        for j,l in enumerate(fs):
            for n,q in enumerate(l):
                for k,v in q.d.items(): S_.co[tuple(i+o for i,o in zip(k,of))+(n,j)]=float(v); assert Fr(float(v))==v
        S_.flat=S_.co.reshape(S_.co.shape[:4]+(-1,)); S_.np=S_.nm+3
    def con(S_,G,F=None):
        T=S_.flat if F is None else F
        for r in range(4): T=np.moveaxis(np.tensordot(G[r],np.moveaxis(T,r,0),1),0,r)
        return T
    def at(S_,x): return S_.con([np.exp(k*v)[None] for k,v in zip(S_.K,x)]).reshape(S_.nm+1,NE)
    def hull(S_,x,h):
        G=[]; Er=[]; sh=(S_.nm+1,NE)
        for v,w,K in zip(x,h,S_.K): g=np.exp(K*v); G.append(BERN@np.array([g*(K*w)**j/[1,1,2,6][j] for j in range(4)])); Er.append(g*np.abs(K*w)**4/24*np.exp(np.abs(K)*w))
        V=S_.con(G); tot=np.zeros(sh); up=[np.abs(g).max(0) for g in G]
        for r in range(4):
            T=S_.flat
            for i in range(4):
                if i!=r: T=np.moveaxis(np.tensordot(G[i],np.moveaxis(T,i,0),1),0,i)
            T=np.abs(np.moveaxis(T,r,0)).reshape(len(Er[r]),-1,sh[0]*NE).max(1); tot+=(Er[r][:,None]*T).sum(0).reshape(sh)
        ab=np.abs(S_.flat)
        for mask in range(16):
            if bin(mask).count('1')>=2: tot+=S_.con([(Er[r] if mask>>r&1 else up[r])[None] for r in range(4)],ab).reshape(sh)
        # last term: rounding of the hull points, relative to the sum of the ABSOLUTE values of the terms (they cancel near X3 = |X4|, X1 = X_u).  Unit 1.1e-16: numbers of G 20 units, four factors 80, four sums of at most 7 terms 32: 112 units = 1.3e-14 < 2e-14
        return V.reshape((-1,)+sh),tot*(1+1e-9)+2e-14*S_.con([np.exp(K*v+np.abs(K)*w)[None] for v,w,K in zip(x,h,S_.K)],ab).reshape(sh)
    def lin3(S_,v,k):
        m=S_.nm; out=np.zeros(v.shape[:-2]+(6,S_.np)); D=v[...,k]
        for s in range(3): out[...,s,:m]=D[...,:m]; out[...,s,m+s]=-D[...,m]
        for u in range(3): i,j=IN[u+1]; O=v[...,3+3*k+u]; out[...,3+u,:m]=O[...,:m]; out[...,3+u,m+i]=-O[...,m]/2; out[...,3+u,m+j]=-O[...,m]/2
        return out
    def lin1(S_,v):
        m=S_.nm; out=np.zeros(v.shape[:-2]+(12,S_.np))
        for n,(_,(i,j)) in enumerate(SC): O=v[...,12+n]; out[...,n,:m]=O[...,:m]; out[...,n,m+i]=-O[...,m]/2; out[...,n,m+j]=-O[...,m]/2
        return out
    def solve(S_,pts):
        import clarabel; from scipy import sparse
        c0=pts[0]; r2=np.sqrt(2.); m=S_.nm; N=S_.np; un=1. if not S_.coth else max(abs(c0[m,0])/max(abs(S_.v00),1e-300),1e-300); q0=np.abs(c0[m])/un; sc1=1/(np.maximum(q0[12:],1)*un)
        A=[np.r_[np.zeros(m),1,1,1,0][None]]; b=[np.array([1.])]; cones=[clarabel.ZeroConeT(1)]
        M=np.concatenate([S_.lin1(v)*sc1[:,None] for v in pts]); A.append(np.concatenate([-M,np.ones((len(M),1))],1)); b.append(np.zeros(len(M))); A.append(np.r_[np.zeros(N),1][None]); b.append(np.array([1.])); cones.append(clarabel.NonnegativeConeT(len(M)+1))
        for k in range(3):
            d=1/np.sqrt((max(q0[k],1)+2)*un)
            for v in pts:
                l=S_.lin3(v,k)*d*d; z=np.zeros((6,N+1))
                for row,(src,f,t) in enumerate(((0,1,1),(5,r2,0),(1,1,1),(4,r2,0),(3,r2,0),(2,1,1))): z[row,:N]=-f*l[src]; z[row,N]=t
                A.append(z); b.append(np.zeros(6)); cones.append(clarabel.PSDTriangleConeT(3))
        A=sparse.csc_matrix(np.concatenate(A)); b=np.concatenate(b); st=clarabel.DefaultSettings(); st.verbose=False; st.max_iter=60
        q=np.zeros(N+1); q[N]=-1; s=clarabel.DefaultSolver(sparse.csc_matrix((N+1,N+1)),q,A,b,cones,st).solve(); p=np.array(s.x)
        return (p[:N],p[N]) if np.isfinite(p).all() else (None,-1)
    def check(S_,p,V,err):
        p=np.asarray(p,float); m=S_.nm
        if not p[m]+p[m+1]+p[m+2]>0: return False
        ap=np.abs(p); L1=S_.lin1(V)@p; e1=np.abs(S_.lin1(np.abs(err)))@ap; z1=(np.abs(S_.lin1(np.abs(V)))@ap).max(0)
        if (L1.min(0)<=e1+1e-13*z1).any(): return False
        for k in range(3):
            l=S_.lin3(V,k)@p; e3=np.abs(S_.lin3(np.abs(err),k))@ap; z3=(np.abs(S_.lin3(np.abs(V),k))@ap).max(); M=np.empty((len(l),3,3)); E=np.empty((3,3))
            for (i,j),s in (((0,0),0),((1,1),1),((2,2),2),((1,2),3),((0,2),4),((0,1),5)): M[:,i,j]=M[:,j,i]=l[:,s]; E[i,j]=E[j,i]=e3[s]
            d=1/np.sqrt(np.maximum(M[:,[0,1,2],[0,1,2]].min(0),1e-300))                    # congruence by a fixed diagonal matrix, same for all points
            if (M[:,[0,1,2],[0,1,2]].min(0)<=0).any(): return False
            if np.linalg.eigvalsh(M*d[:,None]*d)[:,0].min()<=((E+1e-13*z3)*d[:,None]*d).sum(1).max()+1e-12: return False
        return True
    def box(S_,lo,hi):
        x,h=(lo+hi)/2,(hi-lo)/2
        if S_.coth and (lo[0]<=0 or lo[1]<=0): return None
        S_.v00=np.cosh(x).prod()-np.sinh(x).prod()-1 or 1.
        p,t=S_.solve([S_.at(x)]+[S_.at(x+h*c) for c in CORN])
        if p is None or t<=0: return None
        V,err=S_.hull(x,h); return p if S_.check(p,V,err) else None
PLAIN,COTH=Mode(False),Mode(True)
def box(lo,hi): return PLAIN.box(lo,hi)
# ---------- regions that are done elsewhere
def outside(lo,hi,t=1e-12): return hi[0]<lo[1]-t or hi[1]<lo[2]-t or hi[2]<max(lo[3],-hi[3],0)-t or hi[0]<lo[1]+lo[2]+lo[3]-t      # with a margin: a box that meets the chamber is never thrown away
def in_M(lo,hi): return hi[0]<=(.75 if lo[3]>=0 else .5)                       # Theorem M for both theories
def in_L(lo,hi):
    if lo[1]<=0 or lo[2]<=0 or lo[0]<=0: return False
    t=[np.tanh(max(abs(lo[i]),abs(hi[i]))) for i in (1,2,3)]; k=t[0]*t[1]*t[2]/np.tanh(lo[0]); a4=0. if lo[3]<=0<=hi[3] else min(abs(lo[3]),abs(hi[3])); c=np.cosh([lo[1],lo[2],a4])
    if k>=1-1e-9 or (1/(1+(1-k)*c*c)).sum()>=1-1e-9: return False
    if lo[3]>=0: return True
    s=np.sinh; b4=max(abs(lo[3]),abs(hi[3])); return s(lo[0])**2>s(hi[1])**2+s(hi[2])**2+s(b4)**2+1e-9
def in_tube(lo,hi,rho):   # whole box: X3^2+X4^2 <= rho^2/(c1c2)
    return max(abs(lo[2]),abs(hi[2]))**2+max(abs(lo[3]),abs(hi[3]))**2<=rho*rho/(np.cosh(hi[0])*np.cosh(hi[1]))
def main():
    a=sys.argv
    if a[1]=='test':
        rng=np.random.default_rng(0); bad=0
        for _ in range(40):
            x=rng.uniform(-1,2,4); h=rng.uniform(.01,.2,4); V,err=hull(x,h)
            for _ in range(20): y=x+h*rng.uniform(-1,1,4); u=rng.normal(size=(5,NE)); v=(at(y)*u).sum(); L_=(V*u).sum((1,2)); m=(err*np.abs(u)).sum(); bad+=not L_.min()-m-1e-9<=v<=L_.max()+m+1e-9
        print('hull test: violations',bad,'of 800'); p,t=solve([at(np.zeros(4))]); print('control x = 0 (so(3,3) has a de Sitter vacuum there): best margin %.2e, must be <= 0'%t); ok=t<1e-7
        p2,t2=solve([at(np.array([1.5,.8,0,0]))]); print('control on the face (P = 1_U, N = 1_U\'): best margin %.2e, must be <= 0'%t2); ok&=t2<1e-7
        for x,h in (([3,1,1,1],.05),([2,2,2,-2],.05),([2,1.2,.6,-.3],.05)): x=np.array(x,float); r=box(x-h,x+h); ok&=r is not None; print('box',x,'half-width',h,'certified',r is not None)
        print('RESULT test','PASSED' if ok and not bad else 'FAILED'); sys.exit(0 if ok and not bad else 1)
    if a[1]=='sample':
        n,seed,lim,xm,rho=int(a[2]),int(a[3]),float(a[4]),float(a[5]),float(a[6]); rng=np.random.default_rng(seed); inv=[]; no=[]; tried=0; cnt=0
        while cnt<n and time.time()-T0<lim:
            X=rng.uniform(0,xm,4); X[3]=rng.uniform(-xm,xm); tried+=1
            if outside(X,X) or in_M(X,X) or in_L(X,X) or in_tube(X,X,rho): continue
            cnt+=1; _,t=solve([at(X)]); 
            if t<=1e-9: no.append(X); continue
            got=0
            for j in range(0,14):
                h=np.full(4,.2*2.**(-j/2)); 
                if box(X-h,X+h) is not None: got=h[0]; break
            inv.append(1/(2*got)**4 if got else np.inf)
            if not got: print('no box at',X.round(4),'margin %.1e'%t)
        inv=np.array(inv); vol=2*xm**4*cnt/tried; f=np.isfinite(inv); print('RESULT sample: points',cnt,'volume of the region %.3f'%vol,'share without a signature-free certificate %.4f'%(len(no)/cnt),'estimated boxes %.2e'%(vol*inv[f].sum()/cnt),'infinite',(~f).sum(),'half-widths quantiles (0,.01,.1,.5,.9)',(inv[f]**-.25/2)[np.newaxis].__class__ and np.quantile(inv[f]**-.25/2,[0,.01,.1,.5,.9]).round(4),'%.0f s'%(time.time()-T0))
        for x in no[:12]: print('  none at',x.round(3))
        return
if __name__=='__main__': main()
