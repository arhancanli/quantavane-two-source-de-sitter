"""Second program for the solutions with one set of O-planes: appendix B of arXiv:2201.04152 (p between 4 and 7), written separately
from the text of that paper; no code shared with programs A to D.  Works for any scalar type (float, flint arb, flint fmpq).
Conventions: [E_b,E_c]=f^a_{bc}E_a, de^a=-1/2 f^a_{bc} e^b^e^c, *(e^A) with e^A ^ *e^A = vol, vol=e^123456.
g_s is absorbed in F and T.  Data: f[(a,b,c)] (b<c), H, F[q] dict of sorted tuples, src=[(directions,T10)].
"""
from itertools import combinations
def dv(x,n): return 0 if (isinstance(x,int) and x==0) else x/n
R6=range(1,7); FULL=(1,2,3,4,5,6)
def perm(t):
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]==t[j]: return 0,None
            if t[i]>t[j]: s=-s
    return s,tuple(sorted(t))
def add(A,B,c=1):
    C=dict(A)
    for k,v in B.items(): C[k]=(C[k]+v*c) if k in C else v*c
    return C
def wedge(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            s,k=perm(a+b)
            if s: C[k]=(C[k]+x*y*s) if k in C else x*y*s
    return C
def star(A):
    C={}
    for a,x in A.items():
        r=tuple(i for i in FULL if i not in a); s,_=perm(a+r); C[r]=x*s
    return C
def d1(f):
    D={a:{} for a in R6}
    for (a,b,c),v in f.items(): D[a]=add(D[a],{(b,c):-v})
    return D
def ext(A,D):
    """d of a form with constant coefficients, by the Leibniz rule"""
    C={}
    for a,x in A.items():
        for i,ai in enumerate(a):
            left={a[:i]:x*(-1)**i}
            C=add(C,wedge(wedge(left,D[ai]),{a[i+1:]:1}))
    return C
def comp(A,idx):
    s,k=perm(idx)
    return A[k]*s if (s and k in A) else 0
def nrm(A): return sum((v*v for v in A.values()),0)
def con(A,q,a,b):
    """(1/(q-1)!) A_{a...} A_b^{...}"""
    if q==0: return 0
    return sum((comp(A,(a,)+m)*comp(A,(b,)+m) for m in combinations(R6,q-1) if a not in m and b not in m),0)
def ricci(f):
    F=lambda a,b,c: (f.get((a,b,c),0) if b<c else -f.get((a,c,b),0)) if b!=c else 0
    # Levi-Civita: nabla_a E_b = G[c][a][b] E_c , 2G = <[a,b],c> - <[b,c],a> + <[c,a],b>
    G=[[[0]*7 for _ in range(7)] for _ in range(7)]
    for a in R6:
        for b in R6:
            for c in R6: G[c][a][b]=(F(c,a,b)-F(a,b,c)+F(b,c,a))
    # G is twice the connection, so Ric below is 4 Ric
    R={}
    for b in R6:
        for c in R6:           # Ric(b,c)=sum_a <R(a,b)c,a>
            s=0
            for a in R6:
                for e in R6:
                    x,y=G[e][b][c],G[a][a][e]
                    if not(isinstance(x,int) and x==0) and not(isinstance(y,int) and y==0): s=s+x*y
                    x,y=G[e][a][c],G[a][b][e]
                    if not(isinstance(x,int) and x==0) and not(isinstance(y,int) and y==0): s=s-x*y
                    x,y=F(e,a,b),G[a][e][c]
                    if not(isinstance(x,int) and x==0) and not(isinstance(y,int) and y==0): s=s-2*x*y
            R[b,c]=dv(s,4)
    return R
def volperp(par):
    r=tuple(i for i in FULL if i not in par); s,_=perm(tuple(par)+r); return {r:s}
def equations(f,H,F,src,theory):
    """returns dict name->residual (all components), and R4"""
    D=d1(f); E={}; F={q:F.get(q,{}) for q in range(8)}
    def put(n,A):
        for k,v in A.items():
            if not isinstance(v,int): E[n,k]=v
            elif v: raise ValueError((n,k,v))
    p=lambda S:len(S)+3
    tb=[(S,T/(p(S)+1)) for S,T in src]
    T10=sum((T for S,T in src),0)
    R4=sum((t for S,t in tb),0)-sum((nrm(F[q]) for q in range(7)),0)
    Ric=ricci(f); Rs=sum((Ric[a,a] for a in R6),0); h2=nrm(H)
    # H equation
    A=ext(star(H),D)
    for q in ((0,2,4) if theory=='A' else (1,3)): A=add(A,wedge(F[q],star(F[q+2])),-1)
    put('eomH',A)
    for q in ((2,4) if theory=='A' else (1,3,5)): put('eomF%d'%q,add(ext(star(F[q]),D),wedge(H,star(F[q+2])) if q<5 else {}))
    put('dH',ext(H,D))
    sg={8:-1,6:1,4:-1,7:-1,5:1,3:-1}
    for q in ((0,2,4) if theory=='A' else (1,3,5)):
        pp=8-q
        L=add(ext(F[q],D),wedge(H,F[q-2]) if q>=2 else {},-1)
        for S,t in tb:
            if p(S)==pp: L=add(L,volperp(S),t*(-sg[pp]))
        put('BI%d'%q,L)
    E['dil',()]=2*R4+2*Rs+sum((t for S,t in tb),0)-h2
    s=sum((t*(7-p(S)) for S,t in tb),0)-2*h2-4*R4
    if theory=='A': s=s+nrm(F[0])-nrm(F[2])-3*nrm(F[4])-5*nrm(F[6])
    else: s=s-2*nrm(F[3])-4*nrm(F[5])
    E['ein4',()]=s
    tr=-T10-2*h2
    if theory=='A': tr=tr+nrm(F[0])-nrm(F[2])-3*nrm(F[4])+3*nrm(F[6])
    else: tr=tr-2*nrm(F[3])
    s5=star(F[5])
    for a in R6:
        for b in range(a,7):
            r=dv(con(H,3,a,b),2)
            if theory=='A': r=r+dv(con(F[2],2,a,b)+con(F[4],4,a,b),2)
            else: r=r+dv(con(F[1],1,a,b)+con(F[3],3,a,b)+dv(con(F[5],5,a,b),2)-dv(comp(s5,(a,))*comp(s5,(b,)),2),2)
            if a==b: r=r+dv(tr,16)+dv(sum((t for S,t in tb if a in S),0),2)
            E['Ric',(a,b)]=Ric[a,b]-r
            if isinstance(E['Ric',(a,b)],int):
                assert E.pop(('Ric',(a,b)))==0
    for a in R6:
        A=ext(D[a],D)
        put('jac%d'%a,A)
    # unimodularity (needed for a compact quotient); basis choice f^a_{ac}=0 of (2.8)
    for c in R6:
        s=sum((f[a,b,cc]*(1 if cc==c else -1) for (a,b,cc) in f if (cc==c and a==b) or (b==c and a==cc)),0)
        if not isinstance(s,int): E['unim',(c,)]=s
    return E,R4,Rs
