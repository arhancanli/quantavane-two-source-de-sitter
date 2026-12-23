"""Equations, program A: exterior algebra and the ten-dimensional Einstein, dilaton and form equations.
Left-invariant orthonormal coframe e^1..e^n, de^a = -1/2 f^a_{bc} e^b e^c; g_s absorbed in the RR fluxes;
t_I = g_s T10^I/(p+1); R_{mu nu} = Lam g_{mu nu}.  Works over any commutative ring."""
from itertools import combinations, permutations
def srt(idx):
    idx=list(idx); s=1
    if len(set(idx))<len(idx): return 0,None
    for i in range(len(idx)):
        for j in range(len(idx)-1-i):
            if idx[j]>idx[j+1]: idx[j],idx[j+1]=idx[j+1],idx[j]; s=-s
    return s,tuple(idx)
def add(A,B,c=1):
    R=dict(A)
    for k,v in B.items(): R[k]=R.get(k,0)+c*v
    return R
def wedge(A,B):
    R={}
    for k,v in A.items():
        for l,w in B.items():
            s,m=srt(k+l)
            if s: R[m]=R.get(m,0)+s*v*w
    return R
def form(comps):
    R={}
    for k,v in comps.items():
        s,m=srt(k); R[m]=R.get(m,0)+s*v
    return R
def ip(A,B): return sum((v*B[k] for k,v in A.items() if k in B),0)
def contr(a,A):                       # interior product i_a A
    R={}
    for k,v in A.items():
        if a in k: i=k.index(a); R[k[:i]+k[i+1:]]=(-1)**i*v
    return R
class Alg:
    def __init__(S,n,f):              # f: dict (a,b,c)->f^a_{bc}, one ordering given
        S.n=n; S.F={}
        for (a,b,c),v in f.items(): S.F[(a,b,c)]=S.F.get((a,b,c),0)+v; S.F[(a,c,b)]=S.F.get((a,c,b),0)-v
        S.de={a:{(b,c):-S.F.get((a,b,c),0) for b,c in combinations(range(1,n+1),2) if (a,b,c) in S.F} for a in range(1,n+1)}
    def d(S,A):
        R={}
        for k,v in A.items():
            for i,a in enumerate(k):
                R=add(R,wedge(wedge({k[:i]:1},S.de[a]),{k[i+1:]:1}),(-1)**i*v)
        return R
    def jacobi(S): return [v for a in range(1,S.n+1) for v in S.d(S.de[a]).values()]
    def trace(S): return [sum(S.F.get((a,a,b),0) for a in range(1,S.n+1)) for b in range(1,S.n+1)]
    def ricci(S,half):                # unimodular formula; half=1/2 in the ring
        r=range(1,S.n+1); F=S.F; q=half*half
        by={}
        for (a,b,c),v in F.items(): by.setdefault(b,[]).append((a,c,v))
        top={}
        for (a,b,c),v in F.items(): top.setdefault(a,[]).append((b,c,v))
        R={}
        for x in r:
            for y in range(x,S.n+1):
                s=0
                for (a,c,v) in by.get(x,[]):   # f^a_{xc}
                    s=s-half*v*F.get((c,y,a),0)-half*v*F.get((a,y,c),0)
                for (b,c,v) in top.get(x,[]): s=s+q*v*F.get((y,b,c),0)
                R[(x,y)]=s
        return R
def residuals(n,d,f,Lam,H,Fs,src,half):
    """src: (p, Pi, name, t) with Pi dict (x,y)->projector on wrapped internal directions (x<=y)."""
    A=Alg(n,f); H=form(H); Fs={q:form(F) for q,F in Fs.items()}
    H2=ip(H,H); F2={q:ip(F,F) for q,F in Fs.items()}; Ric=A.ricci(half)
    q16=half*half*half*half
    R10=d*Lam+sum(Ric[(i,i)] for i in range(1,n+1))
    st=sum(s[3] for s in src); T10=sum((s[0]+1)*s[3] for s in src)
    dil=2*R10+st-H2
    ext=16*Lam-sum((7-s[0])*s[3] for s in src)+2*H2-sum((1-q)*v for q,v in F2.items())
    tr10=4*R10+half*T10-H2-half*sum((5-q)*v for q,v in F2.items())
    e14=tr10-2*dil
    out={'L1':half*half*(ext-2*e14),'L2':2*e14}
    w={0:1,1:0,2:-1,3:-2,4:-3,5:-4,6:-5}
    gm=-T10-2*H2+sum(w[q]*v for q,v in F2.items())
    for x in range(1,n+1):
        for y in range(x,n+1):
            e=Ric[(x,y)]-half*ip(contr(x,H),contr(y,H))-half*sum(ip(contr(x,F),contr(y,F)) for q,F in Fs.items() if q>0)-half*sum(s[3]*s[1].get((x,y),0) for s in src)
            if x==y: e=e-q16*gm-half*half*half*e14
            out[('E',x,y)]=e
    for a in range(1,n+1):
        for k,v in A.d(A.de[a]).items(): out[('J',a)+k]=v
    for b,v in enumerate(A.trace(),1): out[('tr',b)]=v
    for k,v in A.d(H).items(): out[('dH',)+k]=v
    qs=([0,2,4]+[6]*(n>=6)) if 0 in Fs else ([1,3]+[5]*(n>=6))
    for q in qs:
        l=A.d(Fs.get(q,{}))
        if q>=2: l=add(l,wedge(H,Fs.get(q-2,{})),-1)
        for k,v in l.items(): out[('BI',)+k]=v
    for b in combinations(range(1,n+1),2):
        out[('eH',)+b]=ip(A.d({b:1}),H)+sum(ip(wedge({b:1},Fs[q]),Fs[q+2]) for q in Fs if q+2 in Fs)
    for q in qs:
        if q:
            for c in combinations(range(1,n+1),q-1): out[('eC',)+c]=ip(A.d({c:1}),Fs.get(q,{}))-ip(wedge(H,{c:1}),Fs.get(q+2,{}))
    return out
