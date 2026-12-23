"""Program 1 (exact rational arithmetic, Python standard library only).
The metric perturbation rebuilt from a solution u of the master equation solves the linearised
vacuum Einstein equations R_MN = (n+1) lambda g_MN.  Nothing is taken from the literature on trust:
the full metric (background + epsilon * perturbation) is written down on the warped product
(t, r, theta) x S^(n-1), and its Ricci tensor is computed to first order in epsilon from Taylor
coefficients that are exact rationals.  K = 1, 0, -1 (theta-part sin, id, sinh).
For every n and K one growing mode (sigma > 0) and one static mode (sigma = 0) are tested.
Usage: check_einstein.py [seed] [largest n]; the default is n = 2 to 10.
Control: with a slightly changed potential the Einstein equations must fail."""
from fractions import Fraction as Q
from itertools import product
import random, sys
IDX=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if a+b+c<=2]; POS={i:j for j,i in enumerate(IDX)}
MUL=[(i,j,POS[tuple(x+y for x,y in zip(IDX[i],IDX[j]))]) for i in range(10) for j in range(10) if sum(IDX[i])+sum(IDX[j])<=2]
class T:                                   # truncated Taylor polynomial (degree 2 in t,r,theta), first order in epsilon
    __slots__=('a','b')
    def __init__(s,a=None,b=None): s.a=a or [Q(0)]*10; s.b=b or [Q(0)]*10
    def __add__(s,o): o=lift(o); return T([x+y for x,y in zip(s.a,o.a)],[x+y for x,y in zip(s.b,o.b)])
    __radd__=__add__
    def __neg__(s): return T([-x for x in s.a],[-x for x in s.b])
    def __sub__(s,o): return s+(-lift(o))
    def __rsub__(s,o): return lift(o)+(-s)
    def __mul__(s,o):
        o=lift(o); a=[Q(0)]*10; b=[Q(0)]*10
        for i,j,k in MUL:
            if s.a[i]:
                if o.a[j]: a[k]+=s.a[i]*o.a[j]
                if o.b[j]: b[k]+=s.a[i]*o.b[j]
            if s.b[i] and o.a[j]: b[k]+=s.b[i]*o.a[j]
        return T(a,b)
    __rmul__=__mul__
    def inv(s):
        c=1/s.a[0]; y=T([c]+[Q(0)]*9)      # Newton iteration, exact after 3 steps (degree 2, epsilon^1)
        for _ in range(3): y=y*(2-s*y)
        return y
    def d(s,v):
        r=T()
        for i,e in enumerate(IDX):
            if e[v]:
                f=list(e); f[v]-=1; k=POS[tuple(f)]; r.a[k]+=e[v]*s.a[i]; r.b[k]+=e[v]*s.b[i]
        return r
def lift(o):
    return o if isinstance(o,T) else T([Q(o)]+[Q(0)]*9)
def ser(v,cs):                             # Taylor polynomial in one variable
    r=T()
    for j,c in enumerate(cs[:3]): e=[0,0,0]; e[v]=j; r.a[POS[tuple(e)]]=Q(c)
    return r
def eps(x): return T([Q(0)]*10,list(x.a))
# one-variable series in (r-r0), degree 6
L=7
def pm(a,b): 
    c=[Q(0)]*L
    for i,x in enumerate(a):
        if x:
            for j in range(L-i): c[i+j]+=x*b[j]
    return c
def pi(a):
    c=[Q(0)]*L; c[0]=1/a[0]
    for k in range(1,L): c[k]=-sum(a[j]*c[k-j] for j in range(1,k+1))/a[0]
    return c
def pd(a): return [(j+1)*a[j+1] for j in range(L-1)]+[Q(0)]
def pa(*t): return [sum(z) for z in zip(*t)]
def ps(k,a): return [Q(k)*x for x in a]
def residual(n,K,lam,M2,k2,sig,r0,th,u0,u1,S0,S1,spoil=0):
    N=n-1; r=[Q(r0),Q(1)]+[Q(0)]*(L-2); ri=pi(r); one=[Q(1)]+[Q(0)]*(L-1)
    def rp(k):
        z=one
        for _ in range(abs(k)): z=pm(z,r if k>0 else ri)
        return z
    x=ps(M2,rp(-N)); f=pa(ps(K,one),ps(-lam,rp(2)),ps(-1,x)); m=k2-n*K; H=pa(ps(m,one),ps(Q(n*(n+1),2),x)); Hi=pi(H); fi=pi(f)
    # master equation for u = r^(n/2-1) H Phi :  f^2 u'' + (f f' - 2 f^2 h'/h) u' = (V1 + sig^2) u ,  V1 = f k2 [2m-(n+1)(n-2)x]/(2 r^2 H)
    V1=ps(Q(k2)/2,pm(pm(f,pm(rp(-2),Hi)),pa(ps(2*m,one),ps(-(n+1)*(n-2)+spoil,x))))
    hh=pa(ps(Q(n,2)-1,ri),pm(pd(H),Hi)); g1=pa(ps(2,hh),ps(-1,pm(pd(f),fi))); g0=pm(pa(V1,ps(sig*sig,one)),pm(fi,fi))
    u=[Q(0)]*L; u[0]=Q(u0); u[1]=Q(u1)
    for k in range(L-2): u[k+2]=(sum(g1[j]*(k-j+1)*u[k-j+1] for j in range(k+1))+sum(g0[j]*u[k-j] for j in range(k+1)))/((k+2)*(k+1))
    Om=pm(r,u); Om1=pd(Om); Om2=pd(Om1); fp=pd(f)
    # F~ = [ (2H - n r f') Om + 2 n r f Om' ]/(4 n r^2 H),  F~_ab = -(n-2)F~ g_ab + (D_aD_b Om - g_ab Box Om/2)/H
    Ft=pm(ps(Q(1,4*n),pm(rp(-2),Hi)),pa(pm(pa(ps(2,H),ps(-n,pm(r,fp))),Om),ps(2*n,pm(r,pm(f,Om1)))))
    Ttt=ps(Q(-1,2),pa(ps(sig*sig,pm(Om,fi)),pm(f,Om2)))                    # mixed component T^t_t = -T^r_r
    Trt=ps(sig,pa(Om1,ps(Q(-1,2),pm(pm(fp,fi),Om))))                       # T_rt
    w=rp(2-n); F=pm(w,Ft); FTT=pm(w,pa(pm(Ttt,Hi),ps(-(n-2),Ft))); FRR=pm(w,pa(ps(-1,pm(Ttt,Hi)),ps(-(n-2),Ft))); FRT=pm(w,pm(Trt,Hi))
    s0,c0=th; s=ser(2,[s0,c0,Q(-K)*s0/2]); S=ser(2,[S0,S1,(-N*Q(c0)/s0*S1-k2*S0)/2]); ex=ser(0,[1,sig,Q(sig)**2/2]); R=lambda a:ser(1,a)
    Z=ex*S; rr=R(r); g=[[None]*3 for _ in range(3)]
    g[0][0]=-R(f)+eps(-(R(f)*R(FTT)*Z)); g[1][1]=R(fi)+eps(R(fi)*R(FRR)*Z); g[0][1]=g[1][0]=eps(R(FRT)*Z)
    g[2][2]=rr*rr+eps(2*(rr*rr*R(F)*Z)); g[0][2]=g[2][0]=g[1][2]=g[2][1]=T(); W=rr*s; W=W+eps(W*R(F)*Z)
    det=g[2][2]*(g[0][0]*g[1][1]-g[0][1]*g[0][1]); di=(g[0][0]*g[1][1]-g[0][1]*g[0][1]).inv()
    G=[[g[1][1]*di,-(g[0][1]*di),T()],[-(g[0][1]*di),g[0][0]*di,T()],[T(),T(),g[2][2].inv()]]
    dg=[[[g[i][j].d(k) for k in range(3)] for j in range(3)] for i in range(3)]
    Ga=[[[Q(1,2)*sum((G[i][l]*(dg[l][j][k]+dg[l][k][j]-dg[j][k][l]) for l in range(3)),T()) for k in range(3)] for j in range(3)] for i in range(3)]
    dW=[W.d(i) for i in range(3)]; Wi=W.inv(); bad=[]
    hess=[[dW[i].d(j)-sum((Ga[l][i][j]*dW[l] for l in range(3)),T()) for j in range(3)] for i in range(3)]
    def z0(e,name):
        if e.a[0]!=0: bad.append(('background',name))
        if e.b[0]!=0: bad.append(('perturbation',name))
    for i in range(3):
        for j in range(i,3):
            Ric=sum((Ga[l][i][j].d(l)-Ga[l][i][l].d(j)+sum((Ga[l][l][q]*Ga[q][i][j]-Ga[l][j][q]*Ga[q][i][l] for q in range(3)),T()) for l in range(3)),T())
            z0(Ric-N*(hess[i][j]*Wi)-(n+1)*Q(lam)*g[i][j],(i,j))
    box=sum((G[i][j]*hess[i][j] for i in range(3) for j in range(3)),T()); gr=sum((G[i][j]*dW[i]*dW[j] for i in range(3) for j in range(3)),T())
    z0((N-1)*(1-gr)-W*box-(n+1)*Q(lam)*W*W,'fibre'); return bad
if __name__=='__main__':
    rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 7); q=lambda a=1,b=9:Q(rnd.randint(a,b),rnd.randint(1,7)); cnt=0; caught=0; st=0
    TH={1:(Q(3,5),Q(4,5)),0:(Q(5,3),Q(1)),-1:(Q(3,4),Q(5,4))}
    top=int(sys.argv[2]) if len(sys.argv)>2 else 10
    for n in range(2,top+1):
        for K in (1,0,-1):
            a=[n,K,q()*rnd.choice([-1,1]),q(),n+q(),q(),q()+Q(1,97),TH[K],q(),-q(),q(),q()]
            b=residual(*a); assert not b,(n,K,b); cnt+=1
            a0=a[:5]+[Q(0)]+a[6:]; b=residual(*a0); assert not b,(n,K,'static',b); st+=1
            if n in (3,5): assert residual(*a,spoil=Q(1,100)),'control not caught'; caught+=1
    print('linearised Einstein equations hold exactly in',cnt,'random cases with sigma > 0 and',st,'static ones, n = 2 to',top,', K=1,0,-1')
    print('control: the changed potential is rejected in',caught,'of',caught,'cases')
    print('RESULT ALL CHECKS PASSED')
