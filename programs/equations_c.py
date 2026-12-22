"""Equations, program C: appendix B of arXiv:2201.04152, (B.1)-(B.26), written from that paper. Shares no code with programs A and B.
f[(a,b,c)] = f^a_{bc}, de^a = -1/2 f^a_{bc} e^b e^c ; eps_{123456}=1 ; *(e^A) = sign(A,A^c) e^{A^c} (1609.00385 (A.5)).
Extra to the paper: Ricci from the Levi-Civita connection (Koszul), and the un-reversed ten-dimensional Einstein equation from the action."""
import itertools
I6=range(1,7)
def srt(t):
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    return (0,()) if any(t[i]==t[i+1] for i in range(len(t)-1)) else (s,tuple(t))
def form(d):
    o={}
    for k,v in d.items():
        s,t=srt(k)
        if s: o[t]=o.get(t,0)+s*v
    return o
def add(*L):
    o={}
    for c,A in L:
        for k,v in A.items(): o[k]=o.get(k,0)+c*v
    return o
def wedge(A,B):
    o={}
    for a,x in A.items():
        for b,y in B.items():
            s,t=srt(a+b)
            if s: o[t]=o.get(t,0)+s*x*y
    return o
def star(A):
    o={}
    for a,x in A.items():
        c=tuple(i for i in I6 if i not in a); s,_=srt(a+c); o[c]=o.get(c,0)+s*x
    return o
def anti(f):
    g={}
    for (a,b,c),v in f.items(): g[a,b,c]=v; g[a,c,b]=-v
    return g
def dd(A,g):
    o={}
    for k,x in A.items():
        for i,a in enumerate(k):
            for (p,b,c),v in g.items():
                if p==a and b<c:
                    s,t=srt(k[:i]+(b,c)+k[i+1:])
                    if s: o[t]=o.get(t,0)-(-1)**i*s*x*v
    return o
def norm(A): return sum((x*x for x in A.values()),0)
def comp(A,idx):
    s,t=srt(idx); return s*A.get(t,0) if s else 0
def quad(A,q):      # A_{a i2..iq} A_b^{i2..iq}/(q-1)!
    M=[[0]*6 for _ in range(6)]
    if q==0: return M
    for rest in itertools.combinations(I6,q-1):
        v=[comp(A,(a,)+rest) for a in I6]
        for a in range(6):
            for b in range(6): M[a][b]+=v[a]*v[b]
    return M
def ricci(g):       # [e_b,e_c]=f^a_bc e_a, orthonormal; G[b][c][a]=<nabla_b e_c,e_a>
    F=lambda a,b,c: g.get((a,b,c),0)
    G=[[[(F(a,b,c)-F(b,c,a)+F(c,a,b))/2 for a in I6] for c in I6] for b in I6]
    R=[[0]*6 for _ in range(6)]; r6=range(6)
    for y in r6:
        for z in r6:
            s=0
            for a in r6:
                for m in r6:
                    s+=G[y][z][m]*G[a][m][a]-G[a][z][m]*G[y][m][a]-F(m+1,a+1,y+1)*G[m][z][a]
            R[y][z]=s
    return R
def ricci_paper(g): # (2.5) of 1902.10093
    F=lambda a,b,c: g.get((a,b,c),0); R=[[0]*6 for _ in range(6)]
    for c in I6:
        for d in I6:
            s=0
            for a in I6:
                for b in I6:
                    s+=-F(b,a,c)*F(a,b,d)-F(b,a,c)*F(b,a,d)
                    s+=F(c,a,b)*F(d,a,b)/2 if (c,a,b) in g else 0
            R[c-1][d-1]=s/2
    return R
def volperp(par):   # vol_par ^ vol_perp = vol_6
    c=tuple(i for i in I6 if i not in par); s,_=srt(tuple(par)+c); return {c:s}
def residuals(f,H,Fq,src,R4,sgn=None):
    """src = list of (p, parallel directions, gsT10). returns dict name->residual. Fq: dict q->form (times g_s)"""
    g=anti(f); H=form(H); F={q:form(Fq.get(q,{})) for q in range(7)}
    F[0]={():Fq.get(0,{}).get((),0)} ; out={}
    IIA=any(p%2==0 for p,_,_ in src); T=[(p,I,x,x/(p+1)) for p,I,x in src]; sgn=sgn or [1]*len(T)
    if IIA: assert not any(F[q] for q in (1,3,5))
    def put(n,A):
        for k,v in A.items(): out[n+''.join(map(str,k))]=v
    for a in I6: put('Jac%d_'%a, dd(dd({(a,):1},g),g))
    for b in I6: out['unimod%d'%b]=sum(g.get((a,a,b),0) for a in I6)
    S={q:star(F[q]) for q in F}
    put('eomH_',add((1,dd(star(H),g)),*[(-1,wedge(F[q],S[q+2])) for q in ((0,2,4) if IIA else (1,3))]))
    for q in ((2,4,6) if IIA else (1,3,5)): put('eomF%d_'%q,add((1,dd(S[q],g)),*([(1,wedge(H,S[q+2]))] if q<=4 and q+2<=6 else [])))
    put('biH_',dd(H,g))
    eps={7:-1,5:1,3:-1,6:1,4:-1,8:-1}
    for q in ((0,2,4,6) if IIA else (1,3,5)):
        L=[(1,dd(F[q],g))]+([(-1,wedge(H,F[q-2]))] if q>=2 else [])
        for (p,I,x,t),s in zip(T,sgn):
            if 8-p==q: L.append((-eps[p]*s*t,volperp(I)))
        put('bi%d_'%q,add(*L))
    Ric=ricci(g); R6=sum(Ric[i][i] for i in range(6)); H2=norm(H); n={q:norm(F[q]) for q in F}
    st=sum(t for *_,t in T); T10=sum(x for _,_,x,_ in T)
    out['dil']=2*R4+2*R6+st-H2
    out['R4_B1']=R4-(st-sum(n.values()))
    out['E4_B10']=4*R4-(sum((7-p)*t for p,_,_,t in T)-2*H2+((n[0]-n[2]-3*n[4]-5*n[6]) if IIA else -(2*n[3]+4*n[5])))
    Tab=[[sum((t for p,I,_,t in T if a==b and a in I),0) for b in I6] for a in I6]
    Q={q:quad(F[q],q) for q in range(1,7)}; QH=quad(H,3); s5=S[5]; v5=[s5.get((a,),0) for a in I6]
    for a in range(6):
        for b in range(a,6):
            dl=1 if a==b else 0
            if IIA:
                rhs=(Q[2][a][b]+Q[4][a][b])/2+QH[a][b]/2+Tab[a][b]/2+dl*(-T10-2*H2+n[0]-n[2]-3*n[4]+3*n[6])/16
                ten=(Q[2][a][b]+Q[4][a][b])/2-dl*(n[0]+n[2]+n[4]-n[6])/4
            else:
                rhs=(Q[1][a][b]+Q[3][a][b]+Q[5][a][b]/2-v5[a]*v5[b]/2)/2+QH[a][b]/2+Tab[a][b]/2+dl*(-T10-2*H2-2*n[3])/16
                ten=(Q[1][a][b]+Q[3][a][b])/2+(Q[5][a][b]-v5[a]*v5[b])/4-dl*(n[1]+n[3])/4
            out['E6_%d%d'%(a+1,b+1)]=Ric[a][b]-rhs
            # un-reversed equation, own derivation from S = int e^{-2phi}(R+4(dphi)^2-|H|^2/2)-1/2 sum|F|^2 + sources
            out['raw_%d%d'%(a+1,b+1)]=Ric[a][b]-dl*(R4+R6)/2-QH[a][b]/2+dl*H2/4-ten-Tab[a][b]/2
    out['raw_4d']=R4/4-(R4+R6)/2+H2/4-((-n[6]/2-(n[0]+n[2]+n[4]-n[6])/4) if IIA else (-(n[1]+n[3])/4-n[5]/4))-st/2
    for p,I,_ in src: put('dvol%s_'%''.join(map(str,I)),dd(volperp(I),g))
    inv=dict(R6=R6,H2=H2,**{'F%d'%q:n[q] for q in n if n[q]!=0},sumt=st)
    return out,inv
def parity_ok(f,H,Fq,p,I):
    """orientifold projection of an O_p along I (lists (2.8),(2.11),(2.18),(2.25)): number of legs along I"""
    par=lambda k: sum(i not in I for i in k)%2
    bad=[('f',k) for k,v in f.items() if v!=0 and par(k)]+[('H',k) for k,v in H.items() if v!=0 and not par(k)]
    base=par(volperp(I).popitem()[0])           # F_{8-p} must allow vol_perp ; F_{q+2} opposite to F_q
    for q,A in Fq.items():
        want=(base+((8-p-q)//2))%2
        bad+=[('F%d'%q,k) for k,v in A.items() if v!=0 and par(k)!=want]
    return bad
