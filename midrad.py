# arrays with rigorous error radii: |true - m| <= r entrywise. u = 2^-53. Bounds: |fl(sum of K products) - exact| <= (K+2) u sum|products| for K u < 1e-9.
import numpy as np
UL=float(np.finfo(np.longdouble).eps)/2; LD=np.longdouble; uu=lambda x: UL if x.dtype==LD else 2.0**-53   # extended precision where the processor has it
U=2.0**-53; INF=1+1e-8   # INF covers the rounding inside the radius computations themselves (at most 1e6 operations per entry)
class I:
    def __init__(s,m,r=None): s.m=np.asarray(m); s.m=s.m if s.m.dtype==LD else s.m.astype(float); s.r=np.zeros(s.m.shape) if r is None else np.asarray(r).astype(float)*np.ones(s.m.shape)
    def __add__(a,b): b=ii(b); m=a.m+b.m; return I(m,(a.r+b.r+uu(m)*abs(m))*INF)
    def __neg__(a): return I(-a.m,a.r)
    def __sub__(a,b): return a+(-ii(b))
    __radd__=__add__
    def scale(a,c):   # c a float taken as exact
        m=a.m*c; return I(m,(a.r*abs(c)+uu(m)*abs(m)+1e-300)*INF)
    def dbl(a): m=a.m.astype(float); return I(m,(a.r+U*abs(m)*1.01+1e-300)*INF)
    def T(a,*p): return I(a.m.transpose(*p) if p else a.m.T,a.r.transpose(*p) if p else a.r.T)
    def resh(a,*s): return I(a.m.reshape(*s),a.r.reshape(*s))
    def __getitem__(a,k): return I(a.m[k],a.r[k])
    def norm(a): return float((np.linalg.norm(a.m.astype(float))+np.linalg.norm(a.r))*INF)   # Frobenius, upper bound
def ii(x): return x if isinstance(x,I) else I(x)
def ein(spec,a,b):
    a=ii(a); b=ii(b); ins,out=spec.split('->'); p,q=ins.split(','); dim=dict(zip(p,a.m.shape)); dim.update(zip(q,b.m.shape))
    K=1
    for ch in set(p+q)-set(out): K*=dim[ch]
    e=lambda x,y: np.einsum(spec,x,y,optimize=True)
    am=abs(a.m).astype(float); bm=abs(b.m).astype(float); m=np.asarray(e(a.m,b.m)); r=e(am,b.r)+e(a.r,bm+b.r)+(K+3)*uu(m)*e(am,bm)
    return I(m,(r+1e-300)*INF)
def expm(a):   # a: I, matrix; scaling and squaring with Taylor remainder
    n=a.m.shape[0]; nr=a.norm(); k=max(0,int(np.ceil(np.log2(max(nr,1e-30))))+2); x=a.scale(2.0**-k); t=I(np.eye(n)); s=I(np.eye(n))
    for j in range(1,25):
        t=ein('ab,bc->ac',t,x); t=I(t.m/j,(t.r/j+uu(t.m)*abs(t.m))*INF); s=s+t
    s=I(s.m,s.r+1e-30)      # |x| <= 1/4: remainder below 2 (1/4)^25/25!
    for _ in range(k): s=ein('ab,bc->ac',s,s)
    return s
def psd(A,err,c):
    """A symmetric double matrix (destroyed), |true - A|_2 <= err. True matrix > 0 if the floating Cholesky of A - c runs to the end and c > err + rounding (Rump 2006)."""
    from scipy.linalg.lapack import dpotrf
    n=A.shape[0]; A[np.diag_indices(n)]-=c; tr=float(np.trace(A)); g=(n+3)*U; bound=err+4*g*(abs(tr)+n)*INF
    if bound>=c: return False,bound
    _,info=dpotrf(A.T,lower=1,overwrite_a=1,clean=0); return info==0,bound
