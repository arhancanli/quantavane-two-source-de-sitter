"""Program 1 of 4. The integral identity (3) of the paper and Lemma 1 (rotation), computed with truncated power series ("jets").
Parts A and B: exact rational arithmetic on random metrics. Part C: floating point, integrals over a slice without symmetry
in the polar angle and with two horizons. Needs numpy."""
import itertools, random, sys
from fractions import Fraction as Fr
import numpy as np
failures=0
def report(ok,text):
    global failures
    failures+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
class J:
    nv=3; D=3
    __slots__=('c',)
    def __init__(s,c): s.c=c
    @staticmethod
    def const(a): return J({(0,)*J.nv:a})
    def __add__(s,o):
        if not isinstance(o,J): o=J.const(o)
        r=dict(s.c)
        for k,v in o.c.items(): r[k]=r[k]+v if k in r else v
        return J(r)
    __radd__=__add__
    def __neg__(s): return J({k:-v for k,v in s.c.items()})
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,J): return J({k:v*o for k,v in s.c.items()})
        r={}
        for k,v in s.c.items():
            dk=sum(k)
            for l,w in o.c.items():
                if dk+sum(l)<=J.D:
                    m=tuple(map(int.__add__,k,l)); r[m]=r[m]+v*w if m in r else v*w
        return J(r)
    __rmul__=__mul__
    def d(s,i):
        r={}
        for k,v in s.c.items():
            if k[i]: m=list(k); m[i]-=1; r[tuple(m)]=v*k[i]
        return J(r)
    def v(s): return s.c.get((0,)*J.nv,0)
    def inv(s):
        a=s.v(); h=J({k:-(w/a) for k,w in s.c.items() if any(k)}); r=J.const(1); p=r
        for _ in range(J.D): p=p*h; r=r+p
        return J({k:w/a for k,w in r.c.items()})
def minv(g):
    n=len(g)
    if n==1: return [[g[0][0].inv()]]
    # Gauss-Jordan over jets
    A=[[g[i][j] for j in range(n)]+[J.const(1) if i==j else J.const(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        p=A[i][i].inv(); A[i]=[x*p for x in A[i]]
        for k in range(n):
            if k!=i: f=A[k][i]; A[k]=[x-f*y for x,y in zip(A[k],A[i])]
    return [r[n:] for r in A]
def chris(g,gi):
    n=len(g); R=range(n); dg=[[[g[i][j].d(k) for k in R] for j in R] for i in R]; low=[[[ (dg[l][i][j]+dg[l][j][i]-dg[i][j][l]) for j in R] for i in R] for l in R]
    hf=Fr(1,2) if EX else .5
    return [[[ sum((gi[k][l]*low[l][i][j] for l in R),J.const(0))*hf for j in R] for i in R] for k in R]
def ricci(G):
    R=range(len(G)); n=len(G)
    return [[ (sum((G[k][i][j].d(k)-G[k][i][k].d(j) for k in R),J.const(0))+sum((G[k][k][l]*G[l][i][j]-G[k][j][l]*G[l][i][k] for k in R for l in R),J.const(0))).v() if j>=i else None for j in R] for i in R]
def sym(M): return [[M[min(i,j)][max(i,j)] for j in range(len(M))] for i in range(len(M))]
def hess(f,G): R=range(len(G)); return [[ f.d(i).d(j)-sum((G[k][i][j]*f.d(k) for k in R),J.const(0)) for j in R] for i in R]
EX=True
rnd=random.Random(7)
def rpoly(vars_,deg,c0=None,sc=5):
    c={}
    for k in itertools.product(range(deg+1),repeat=J.nv):
        if sum(k)<=deg and all(k[i]==0 or i in vars_ for i in range(J.nv)): c[k]=Fr(rnd.randint(-4,4),sc)
    if c0 is not None: c[(0,)*J.nv]=Fr(c0)
    return J(c)
def pointwise(g,V,u):
    """returns LHS-RHS of  div(P(Vdu-udV)) = V|P|^2 + V^2 S(dy,dy) + V^2<dw,dy>,  y=u/V, w=Lap u - (Lap V/V)u ; and pieces"""
    n=len(g); R=range(n); gi=minv(g); G=chris(g,gi); Ri=sym(ricci(G))
    Hu,HV=hess(u,G),hess(V,G); y=u*V.inv(); P=[[Hu[i][j]-y*HV[i][j] for j in R] for i in R]
    LV=sum((gi[i][j]*HV[i][j] for i in R for j in R),J.const(0)); w=sum((gi[i][j]*P[i][j] for i in R for j in R),J.const(0))
    X=[V*u.d(i)-u*V.d(i) for i in R]
    Pu=[[sum((gi[i][k]*P[k][j] for k in R),J.const(0)) for j in R] for i in R]     # P^i_j
    Z=[sum((Pu[i][j]*gi[j][k]*X[k] for j in R for k in R),J.const(0)) for i in R]   # vector P(X)
    div=sum((Z[i].d(i) for i in R),J.const(0))+sum((G[k][k][i]*Z[i] for i in R for k in R),J.const(0))
    gv=[[gi[i][j].v() for j in R] for i in R]; dy=[y.d(i).v() for i in R]; up=[sum(gv[i][j]*dy[j] for j in R) for i in R]
    P2=sum(Pu[i][j].v()*Pu[j][i].v() for i in R for j in R)
    S=[[V.v()*Ri[i][j]-HV[i][j].v()+LV.v()*g[i][j].v() for j in R] for i in R]
    SS=sum(S[i][j]*up[i]*up[j] for i in R for j in R); dw=sum(w.d(i).v()*up[i] for i in R)
    vv=V.v(); return div.v()-vv*P2-vv*vv*(SS+dw), vv*P2, vv*vv*SS, vv*vv*dw, w, Ri, S

def part_a():
    """div(P(V du - u dV)) = V|P|^2 + V^2 S(dy,dy) + V^2 <d(tr P),dy>, y = u/V, P = Hess u - y Hess V, for any g, V, u"""
    J.nv=3; J.D=3
    for t in range(2):
        g=[[None]*3 for _ in range(3)]
        for i in range(3):
            for j in range(i,3): g[i][j]=g[j][i]=rpoly((0,1,2),2,c0=(3+i if i==j else Fr(1,2)))
        r=pointwise(g,rpoly((0,1,2),3,c0=2),rpoly((0,1,2),3))
        report(r[0]==0,'A%d  pointwise identity, random 3-metric, exact defect %s'%(t+1,r[0]))
        report(r[0]+r[2]!=0,'A%d  control: without the term with S the defect is not zero'%(t+1))
def part_b():
    """Lemma 1 for random metrics with the (t,phi) reflection symmetry; coordinates (t,x,y,phi), slice (x,y,phi)"""
    for t in range(2):
        J.nv=4; J.D=2
        a,b,c=rpoly((1,2),2,c0=3),rpoly((1,2),2,c0=Fr(1,3)),rpoly((1,2),2,c0=2); V=rpoly((1,2),2,c0=Fr(3,2)); ps=rpoly((1,2),2,c0=Fr(5,3)); w=rpoly((1,2),2)
        O=J.const(Fr(0))
        g4=[[ps*w*w-V*V,O,O,-(ps*w)],[O,a,b,O],[O,b,c,O],[-(ps*w),O,O,ps]]
        g4i=minv(g4); Ri4=sym(ricci(chris(g4,g4i))); nn=[1/V.v(),0,0,w.v()/V.v()]
        R4=lambda X:sum(Ri4[i][j]*X[i]*X[j] for i in range(4) for j in range(4))
        R4s=sum(g4i[i][j].v()*Ri4[i][j] for i in range(4) for j in range(4))
        low=lambda f:J({k[1:]:x for k,x in f.c.items()}); p=ps.v()
        h=[[low(g4[i][j]) for j in (1,2,3)] for i in (1,2,3)]; V3,w3=low(V),low(w); J.nv=3
        hij=minv(h); G=chris(h,hij); Ri=sym(ricci(G)); H=hess(V3,G); hi=[[x.v() for x in r] for r in hij]; T=range(3)
        lap=sum(hi[i][j]*H[i][j].v() for i in T for j in T); v=V3.v()
        S=[[v*Ri[i][j]-H[i][j].v()+lap*h[i][j].v() for j in T] for i in T]; Rs=sum(hi[i][j]*Ri[i][j] for i in T for j in T)
        dw=[w3.d(i).v() for i in T]; dw2=sum(hi[i][j]*dw[i]*dw[j] for i in T for j in T); rnn=R4(nn)
        bad=[]; ctl=[]
        for e in ((Fr(2),Fr(-3)),(Fr(1),Fr(4))):
            e2=sum(h[i][j].v()*e[i]*e[j] for i in range(2) for j in range(2)); ew=e[0]*dw[0]+e[1]*dw[1]
            See=sum(S[i][j]*e[i]*e[j] for i in range(2) for j in range(2)); base=v*(rnn*e2+R4([0,*e,0]))
            bad.append(See-base-p/(2*v)*(dw2*e2-ew**2)); ctl.append(See-base-p/(2*v)*(dw2*e2+ew**2))
        bad+=[S[2][2]-v*(rnn*p+Ri4[3][3])-p*p/v*dw2,S[0][2],S[1][2],Rs-2*(rnn+R4s/2)-p*dw2/(2*v*v)]
        report(all(x==0 for x in bad),'B%d  Lemma 1: S(e,e) twice, S(phi,phi), S(e,phi), scalar curvature; exact defects %s'%(t+1,[str(x) for x in bad]))
        report(all(x!=0 for x in ctl),'B%d  control: with the opposite sign of e(w)^2 the defects are not zero'%(t+1))
def part_c(ns=36,nx=20):
    """identity (3) on a slice [0,pi] x S^2 without spherical symmetry, two horizons, S of both signs. The test function u is arbitrary,
    so the source w = tr P is not zero; it adds the term with <dw,dy> inside and the term kappa f w on the horizons."""
    global EX; EX=False; J.nv=3; J.D=3
    ys,ws=np.polynomial.legendre.leggauss(ns); xs,wx=np.polynomial.legendre.leggauss(nx); s0=np.repeat((ys+1)*np.pi/2,nx); x0=np.tile(xs,ns); W=np.repeat(ws*np.pi/2,nx)*np.tile(wx,ns)
    def fields(s0,x0):
        cs,sn=np.cos(s0),np.sin(s0); s=J({(0,0,0):sn,(1,0,0):cs,(2,0,0):-sn/2,(3,0,0):-cs/6}); c=J({(0,0,0):cs,(1,0,0):-sn,(2,0,0):-cs/2,(3,0,0):sn/6}); x=J({(0,0,0):x0,(0,1,0):np.ones_like(x0)})
        q=1-x*x; al=1.3+.3*c+.2*x*c*c+.25*x*x; be=al+q*(.3+.2*c*x); V=s*(1+.3*c+(s*s)*(.2*x+.15*c)); u=(.4+.7*x+.5*c*x*x-.3*c)+s*(.6-.5*x*c+.2*x*x)
        O=J.const(0*s0); g=[[J.const(1+0*s0),O,O],[O,al*q.inv(),O],[O,O,be*q]]
        return g,V,u,al,be
    g,V,u,al,be=fields(s0,x0); r=pointwise(g,V,u); dA=np.sqrt(al.v()*be.v())
    I=[2*np.pi*np.sum(W*dA*r[k]) for k in (1,2,3)]; lhs=0; Is=[]
    for s1 in (0.,np.pi):
        gb,Vb,ub,alb,beb=fields(np.full(nx,s1)+(1e-9 if s1==0 else -1e-9),xs)
        k=abs(Vb.d(0).v()); f=ub.v(); fx=ub.d(1).v(); m=np.sqrt(alb.v()*beb.v())
        # Ric(nu,nu) from the metric; w on the horizon from interior jets (w regular)
        Gi=minv(gb); G=chris(gb,Gi); Ric=ricci(G)[0][0]
        sg=1 if s1==0 else -1; ww=[pointwise(*fields(np.full(nx,s1)+sg*h,xs)[:3])[4].v() for h in (1e-2,2e-2,3e-2,4e-2)]; wv=4*ww[0]-6*ww[1]+4*ww[2]-ww[3]
        ii=2*np.pi*np.sum(wx*m*(fx**2*(1-xs**2)/alb.v()-Ric*f*f)); Is.append((k.mean().round(6),np.ptp(k).round(9),ii.round(6))); lhs+=k.mean()*(ii+2*np.pi*np.sum(wx*m*f*wv))
    rhs=sum(I); err=abs(lhs-rhs)/abs(rhs)
    report(np.max(np.abs(r[0]))<1e-8,'C   pointwise identity at %d points, largest defect %.0e'%(len(W),np.max(np.abs(r[0]))))
    report(err<2e-6,'C   integrated: horizons %.6f, inside %.6f (V|P|^2 %.4f, term with S %.4f, source %.4f)'%(lhs,rhs,*I))
    report(abs(lhs-rhs+I[1])/abs(rhs)>1e-2,'C   control: without the term with S the two sides differ by %.3f'%abs(lhs-rhs+I[1]))
part_a(); part_b(); part_c()
print('RESULT ALL CHECKS PASSED' if not failures else 'RESULT %d checks FAILED'%failures); sys.exit(failures>0)
