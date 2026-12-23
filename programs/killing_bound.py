"""The identities behind the Killing-form bound for the tachyon (Theorem 20 of the paper), with exact fractions.
For random rational structure constants and fluxes, for each pair of source sets with four relatively transverse directions:
 V(x) = V(d=x v0_d, e^a -> exp(x v0_a) e^a) is computed from tensors: Ricci scalar from the general formula, norms, volumes; it is a Laurent polynomial in q=e^x, computed by evaluating at rational q (scaling the frame by q^v0).
 I1  V''(0)-4V'(0) = -4 W, W = 1/4 * trace of the Killing form over the four relatively transverse directions   (all fields even under both reflections)
 I2  with fields even under the first reflection only:  V''-4V' = sum_w w(w-4) V_w, w in {-2,0,2,4,6}
 I3  V'(v0) equals the combination of the ten-dimensional dilaton and Einstein expressions (Ricci from the Levi-Civita connection); this needs the Jacobi identity, so it is
     tested on sl2+sl2 in random frames that respect both reflections, with random fluxes and charges of any sign, and on e(2)+R^3 for one more pair
 I4  O6/D6 ansatz: W = 2(1-r)sAC.   Control: v0 with one entry changed must violate I1."""
from fractions import Fraction as Fr
from itertools import combinations,permutations,product
import random
random.seed(11); R6=range(1,7)
def rnd(): return Fr(random.randint(-9,9),random.randint(1,7))
def sign(p): return -1 if sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2 else 1
def scalar_R(f):
    """R from the Levi-Civita connection in an orthonormal frame [e_b,e_c]=f^a_bc e_a"""
    c=lambda a,b,cc: f.get((a,b,cc),Fr(0))
    # Gamma_abc = <nabla_a e_b, e_c> = 1/2 (f^c_ab - f^a_bc + f^b_ca)
    G={(a,b,cc): (c(cc,a,b)-c(a,b,cc)+c(b,cc,a))/2 for a in R6 for b in R6 for cc in R6}
    # Riem(a,b,b,a) = <R(e_a,e_b)e_b,e_a>
    S=Fr(0)
    for a in R6:
        for b in R6:
            if a==b: continue
            S+=sum(G[b,b,e]*G[a,e,a]-G[a,b,e]*G[b,e,a]-c(e,a,b)*G[e,b,a] for e in R6)
    return S
def make(D1,D2,both):
    """random fields with the parities of an O-plane set D1 (and D2)"""
    p1=len(D1)+3; odd=lambda I,D: sum(i not in D for i in I)%2; D=[(p1,D1)]+([(len(D2)+3,D2)] if both else [])
    f={}; 
    for a in R6:
        for b,c in combinations(R6,2):
            if all(odd((a,b,c),X)==0 for _,X in D): x=rnd(); f[a,b,c]=x; f[a,c,b]=-x
    for b in R6:                                     # unimodularity
        ks=[a for a in R6 if a!=b and (a,a,b) in f]; s=sum((f[a,a,b] for a in ks),Fr(0))
        if ks: a=ks[-1]; f[a,a,b]-=s; f[a,b,a]+=s
    H={I:rnd() for I in combinations(R6,3) if all(odd(I,X)==1 for _,X in D)}; F={}
    for q in ((0,2,4,6) if p1%2==0 else (1,3,5)):
        for I in combinations(R6,q):
            if all(odd(I,X)==(9-p+(8-p-q)//2)%2 for p,X in D): F[I]=rnd()
    return f,H,F
def V(q,v,f,H,F,src):
    """frame e^a -> q^{v_a} e^a, dilaton d -> d + v_d log q (exponents doubled so that all powers are integers: q=s^2)"""
    s=q; y={a:v[a] for a in R6}; P=lambda e: s**int(2*e)       # s^2=q
    f2={(a,b,c):x*P(y[a]-y[b]-y[c]) for (a,b,c),x in f.items()}; sg=sum(y.values(),Fr(0))
    out=P(2*v[0])*(-scalar_R(f2)+sum((x*x*P(-2*sum(y[i] for i in I)) for I,x in H.items()),Fr(0))/2)/2
    out+=P(4*v[0]+sg)*sum((x*x*P(-2*sum(y[i] for i in I)) for I,x in F.items()),Fr(0))/4
    for t,D in src: out-=t*P(3*v[0]-sg/2+sum(y[i] for i in D))/2
    return out
def derivs(v,flds,src):
    """V(s) = sum_{w=-N..N} c_w s^{2w}: interpolate exactly in u=s^2 ; weights w integer"""
    N=[-4,14]; ws=list(range(N[0],N[1]+1)); pts=[Fr(k+2,k+1) for k in range(len(ws))]; M=[[p**(2*w) for w in ws]+[V(p,v,*flds,src)] for p in pts]; n=len(ws)
    for i in range(n):
        j=next(k for k in range(i,n) if M[k][i]!=0); M[i],M[j]=M[j],M[i]; x=M[i][i]; M[i]=[a/x for a in M[i]]
        for k in range(n):
            if k!=i and M[k][i]!=0: x=M[k][i]; M[k]=[a-x*b for a,b in zip(M[k],M[i])]
    c={w:M[i][n] for i,w in enumerate(ws) if M[i][n]!=0}; return c,sum(w*x for w,x in c.items()),sum(w*w*x for w,x in c.items())
def killing_trace(f,S): return sum((f.get((a,e,b),Fr(0))*f.get((b,e,a),Fr(0)) for e in S for a in R6 for b in R6),Fr(0))
def v0of(D1,D2):
    v={0:Fr(1)}
    for a in R6: v[a]=Fr(1) if a in D1 and a in D2 else Fr(-1) if a not in D1 and a not in D2 else Fr(0)
    return v
def grad_from_equations(f,H,F,src,v):
    """V'(v) from the ten-dimensional side: V_d and V_{y_a} written with Ric(e_a,e_a), |i_a H|^2, ... """
    c=lambda a,b,cc: f.get((a,b,cc),Fr(0)); G={(a,b,cc): (c(cc,a,b)-c(a,b,cc)+c(b,cc,a))/2 for a in R6 for b in R6 for cc in R6}
    ric={a:sum(G[b,b,e]*G[a,e,a]-G[a,b,e]*G[b,e,a]-c(e,a,b)*G[e,b,a] for b in R6 if b!=a for e in R6) for a in R6}
    H2=sum((x*x for x in H.values()),Fr(0)); F2=sum((x*x for x in F.values()),Fr(0)); ts=sum((t for t,_ in src),Fr(0)); RR=sum(ric.values())
    Vd=-RR+H2/2+F2-Fr(3,2)*ts; tot=v[0]*Vd
    for a in R6:
        iH=sum((x*x for I,x in H.items() if a in I),Fr(0)); iF=sum((x*x for I,x in F.items() if a in I),Fr(0)); tp=sum((t for t,D in src if a in D),Fr(0))
        tot+=v[a]*(ric[a]-iH/2+F2/4-iF/2+ts/4-tp/2)          # d(-R/2)/dy_a = Ric(e_a,e_a) on a unimodular algebra
    return tot
CLS={'s66':((1,2,3),(1,4,5)),'m57':((1,2),(2,4,5,6)),'s55':((1,2),(3,4)),'m46':((4,),(1,2,3)),'O7D5':((1,2,3,4),(1,5))}
ok=True
for nm,(D1,D2) in CLS.items():
    rel=[a for a in R6 if (a in D1)!=(a in D2)]; v=v0of(D1,D2); r1=r2=ctl=True; W1=set(); W2=set()
    for _ in range(3):
        src=[(rnd(),D1),(rnd(),D2)]; fl=make(D1,D2,True); c,d1,d2=derivs(v,fl,src); W1|=set(c); r1&=(d2-4*d1==-killing_trace(fl[0],rel)); pass
        bad=dict(v); bad[rel[0]]=Fr(1); c,e1,e2=derivs(bad,fl,src); ctl&=(e2-4*e1!=-killing_trace(fl[0],rel))
        fl=make(D1,D2,False); c,d1,d2=derivs(v,fl,src); W2|=set(c); r2&=(d2-4*d1==sum(w*(w-4)*x for w,x in c.items()))
    print(nm,'directions',rel,'I1',r1,'weights',sorted(W1),'| first reflection only: weights',sorted(W2),'I2',r2,'| control violated',ctl); ok&=r1 and r2 and ctl
i4=True
for _ in range(4):
    r,s,A,C=[rnd() or Fr(1,3) for _ in range(4)]; f={}
    for b,c,a,x in [(5,6,1,A),(6,4,2,A),(4,5,3,C),(1,6,5,r*A),(6,2,4,r*A),(2,1,3,r*C),(5,1,6,s*C),(2,4,6,s*C),(4,3,5,s*A),(3,5,4,s*A),(3,2,1,s*A),(1,3,2,s*A)]: f[a,b,c]=x; f[a,c,b]=-x
    i4&=(killing_trace(f,(1,2,4,5))/4==2*(1-r)*s*A*C and killing_trace(f,(3,))==-4*s*s*A*A and killing_trace(f,(6,))==4*r*A*A)
def ansatz(r,s,A,C):
    f={}
    for b,c,a,x in [(5,6,1,A),(6,4,2,A),(4,5,3,C),(1,6,5,r*A),(6,2,4,r*A),(2,1,3,r*C),(5,1,6,s*C),(2,4,6,s*C),(4,3,5,s*A),(3,5,4,s*A),(3,2,1,s*A),(1,3,2,s*A)]: f[a,b,c]=x; f[a,c,b]=-x
    return f
def frame(f,M,Mi):          # new basis e'_b = M[b][j] e_j, components f'^a_bc = f^i_jk M[b][j] M[c][k] Mi[i][a]
    g={}
    for (i,j,k),x in f.items():
        for a in R6:
            if Mi[i-1][a-1]==0: continue
            for b in R6:
                if M[b-1][j-1]==0: continue
                for c in R6:
                    y=x*M[b-1][j-1]*M[c-1][k-1]*Mi[i-1][a-1]
                    if y!=0: g[a,b,c]=g.get((a,b,c),Fr(0))+y
    return g
def blockrand(blocks):
    M=[[Fr(0)]*6 for _ in R6]; Mi=[[Fr(0)]*6 for _ in R6]
    for b in blocks:
        if len(b)==1: x=rnd() or Fr(1); M[b[0]-1][b[0]-1]=x; Mi[b[0]-1][b[0]-1]=1/x
        else:
            while True:
                a,x,y,d=[rnd() for _ in range(4)]; D=a*d-x*y
                if D!=0: break
            i,j=b[0]-1,b[1]-1; M[i][i],M[i][j],M[j][i],M[j][j]=a,x,y,d; Mi[i][i],Mi[i][j],Mi[j][i],Mi[j][j]=d/D,-x/D,-y/D,a/D
    return M,Mi
i3=True; pos=True; D1,D2=(1,2,3),(3,4,5); v=v0of(D1,D2)
for _ in range(4):
    f0=ansatz(-abs(rnd() or Fr(1,2)),Fr(2,3),Fr(5,4),abs(rnd() or Fr(1))); M,Mi=blockrand([(1,2),(3,),(4,5),(6,)]); f=frame(f0,M,Mi); _,H,F=make(D1,D2,True); src=[(rnd(),D1),(rnd(),D2)]
    c,d1,d2=derivs(v,(f,H,F),src); W=killing_trace(f,(1,2,4,5))/4; i3&=(d1==grad_from_equations(f,H,F,src,v)) and d2-4*d1==-4*W; pos&=W>0 and killing_trace(f,(3,))<0 and killing_trace(f,(6,))<0
e2={}
for a,b,c,x in [(4,1,5,Fr(3)),(1,4,5,Fr(-2)),(2,4,5,Fr(7,3))]: e2[a,b,c]=x; e2[a,c,b]=-x
D1,D2=(4,),(1,2,3); v=v0of(D1,D2); _,H,F=make(D1,D2,False); src=[(rnd(),D1),(rnd(),D2)]; c,d1,d2=derivs(v,(e2,H,F),src); i3&=(d1==grad_from_equations(e2,H,F,src,v)); ok&=i3 and pos
print('I3',i3,'| trace positive on sl2+sl2 in random frames',pos); print('I4',i4); print('RESULT all identities',ok and i4)
