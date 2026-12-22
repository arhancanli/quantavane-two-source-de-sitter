"""Equations, program B: first variation of the d-dimensional Einstein-frame potential, written with full
antisymmetric tensors.  Shares no code with equations_a.py.
V = S^{d/(d-2)} [ e^{-2phi} sqrt(g)(-R_int + |H|^2/2) + sqrt(g) sum |F_q|^2/2 - e^{-phi} sum_I t_I sqrt(g_I) ],  S = e^{2phi}/sqrt(g).
A critical point of V is a solution, with Lam = V/(d-2)."""
from itertools import permutations, product, combinations
def sgn(p):
    p=list(p); s=1
    for i in range(len(p)):
        for j in range(i): 
            if p[j]>p[i]: s=-s
    return s
def tensor(comps):
    T={}
    for k,v in comps.items():
        for p in permutations(range(len(k))):
            T[tuple(k[i] for i in p)]=T.get(tuple(k[i] for i in p),0)+sgn(p)*v
    return T
def residuals(n,d,f,Lam,H,Fs,src,half):
    r=range(1,n+1); f3={}
    for (a,b,c),v in f.items(): f3[(a,b,c)]=f3.get((a,b,c),0)+v; f3[(a,c,b)]=f3.get((a,c,b),0)-v
    HT=tensor(H); FT={q:tensor(F) for q,F in Fs.items()}
    fact={0:1,1:1,2:2,3:6,4:24}
    inv=lambda m: {1:1,2:half}.get(m)
    def sq(T,q):  # |T|^2 = sum over increasing index sets
        return sum((v*v for k,v in T.items() if all(k[i]<k[i+1] for i in range(len(k)-1))),0)
    def dsq(T,x,y): # d|T|^2/dh_xy (g=1+eps h, h symmetric: h_xy=h_yx=1 or h_xx=1): raise indices with 1-eps h, slot by slot
        s=0; q=len(next(iter(T))) if T else 0
        if q==0: return 0
        for k,v in T.items():
            if all(k[i]<k[i+1] for i in range(q-1)):
                for i in range(q):
                    for (u,w) in ([(x,y)] if x==y else [(x,y),(y,x)]):
                        if k[i]==u: s=s-v*T.get(k[:i]+(w,)+k[i+1:],0)
        return s
    def Rint(x=None,y=None):
        """R_int at g=1 (x None) or its first derivative along h_xy."""
        s=0; q=half*half; prs=[] if x is None else ([(x,y)] if x==y else [(x,y),(y,x)])
        for (a,b,c),v in f3.items():
            if x is None: s=s-q*v*v
            else:
                for (u,w) in prs:
                    if a==u: s=s-q*v*f3.get((w,b,c),0)
                    if b==u: s=s+q*v*f3.get((a,w,c),0)
                    if c==u: s=s+q*v*f3.get((a,b,w),0)
            # -1/2 g^{cd} f^a_{cb} f^b_{da}; here (a,b,c)->f^a_{b c}: b plays the role of c-index
            if x is None: s=s-half*v*f3.get((c,b,a),0)
            else:
                for (u,w) in prs:
                    if b==u: s=s+half*v*f3.get((c,w,a),0)
        return s
    H2=sq(HT,3); F2={q:sq(T,q) for q,T in FT.items()}; SF=sum(F2.values()); st=sum(s[3] for s in src)
    R=Rint(); V0=-R+half*H2+half*SF-st
    # (d-2)Lam=V0 ; derivative wrt phi: V0*2d/(d-2) -2(-R+H2/2)+st ; use V0=(d-2)Lam
    Gphi=2*d*Lam-2*(-R+half*H2)+st
    X0=(d-2)*Lam-V0                      # =0
    out={'L1':2*X0+Gphi*(-1)}
    out['L1']=-out['L1']-0  # sign fixed below
    out['L1']=Gphi-2*X0                  # = 4 Lam - st + SF
    tr=0
    for x in r:
        for y in range(x,n+1):
            dl=1 if x==y else 0
            g=-Rint(x,y)+half*dsq(HT,x,y)+half*sum(dsq(T,x,y) for q,T in FT.items())
            g=g+half*dl*(-R+half*H2)+half*half*dl*SF-half*sum(s[3]*s[1].get((x,y),0) for s in src)*(1 if x==y else 2)
            g=g-half*dl*d*Lam
            e=g if x==y else half*g
            e=e+dl*half*half*Gphi
            out[('E',x,y)]=e
            if x==y: tr=tr+e
    out['L2']=-2*(tr-half*Gphi+half*half*d*out['L1'])
    # exterior derivative by explicit antisymmetrisation: (dA)(e_0..e_q)=sum_{i<j}(-1)^{i+j}A([e_i,e_j],...)
    def dform(T,q,keys):
        o={}
        for k in keys:
            s=0
            for i in range(q+1):
                for j in range(i+1,q+1):
                    rest=k[:i]+k[i+1:j]+k[j+1:]
                    for a in r:
                        c=f3.get((a,k[i],k[j]))
                        if c is not None and (a,)+rest in T: s=s+(-1)**(i+j)*c*T[(a,)+rest]
            o[k]=s
        return o
    def wed(T,p,U,q,k):     # (T^U)_k
        s=0
        for sub in combinations(range(p+q),p):
            oth=tuple(i for i in range(p+q) if i not in sub)
            a=T.get(tuple(k[i] for i in sub),0); b=U.get(tuple(k[i] for i in oth),0)
            if (type(a) is int and a==0) or (type(b) is int and b==0): continue
            s=s+sgn(sub+oth)*a*b
        return s
    ks=lambda q: list(combinations(r,q))
    # Jacobi, unimodularity
    for a in r:
        for (b,c,e) in ks(3):
            s=0
            for u in r:
                for (i,j,k) in ((b,c,e),(c,e,b),(e,b,c)):
                    if (u,i,j) in f3 and (a,u,k) in f3: s=s+f3[(u,i,j)]*f3[(a,u,k)]
            out[('J',a,b,c,e)]=s
    for b in r: out[('tr',b)]=sum((f3.get((a,a,b),0) for a in r),0)
    for k,v in dform(HT,3,ks(4)).items(): out[('dH',)+k]=v
    qs=([0,2,4]+[6]*(n>=6)) if 0 in Fs else ([1,3]+[5]*(n>=6))
    for q in qs:
        if q+1>n: continue
        dF=dform(FT.get(q,{}),q,ks(q+1)) if q else {}
        for k in ks(q+1):
            v=dF.get(k,0)
            if q>=2 and q-2 in FT: v=v-wed(HT,3,FT[q-2],q-2,k)
            if q: out[('BI',)+k]=v
    # variations: B->beta: dH=d beta, dF_{q+2}=beta^F_q ; C->gamma: dF_q=d gamma - H^gamma
    for b in ks(2):
        B=tensor({b:1}); dB=dform(B,2,ks(3)); s=sum((v*HT[k] for k,v in dB.items() if k in HT),0)
        for q,T in FT.items():
            if q+2 in FT: s=s+sum((wed(B,2,T,q,k)*FT[q+2][k] for k in ks(q+2) if k in FT[q+2]),0)
        out[('eH',)+b]=s
    for q in qs:
        if q:
            for c in ks(q-1):
                C=tensor({c:1}); s=0
                if q in FT and q>1: s=sum((v*FT[q][k] for k,v in dform(C,q-1,ks(q)).items() if k in FT[q]),0)
                if q+2 in FT: s=s-sum((wed(HT,3,C,q-1,k)*FT[q+2][k] for k in ks(q+2) if k in FT[q+2]),0)
                out[('eC',)+c]=s
    return out
