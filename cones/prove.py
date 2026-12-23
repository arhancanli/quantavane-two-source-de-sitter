"""Rigorous check of polynomial inequalities in four letters z0..z3 >= 0 (homogeneous). numpy only. No local paths.
usage: python prove.py REGION MODE [SECONDS] [CONTROL]     REGION in P, M1, M2, N ; MODE = sample | prove | info | fbar ; CONTROL = 1: kappa bound too small (must fail), 2: rho too large (must fail)
Method: exact integer polynomials; the orthant is cut into the 24 orderings of the letters; in an ordering z=(1,r1,r1r2,r1r2r3), 0<=r<=1; Bernstein coefficients on boxes
(floating point with an elementwise error array, no change of the rounding mode); a box is done when for every claim one option has all coefficients >= error."""
import sys,time,itertools
from fractions import Fraction as Fr
from math import comb,gcd
import numpy as np
REGION=sys.argv[1]; MODE=sys.argv[2]; TL=float(sys.argv[3]) if len(sys.argv)>3 else 1e9; CONTROL=int(sys.argv[4]) if len(sys.argv)>4 else 0
# ---------- polynomials: dict exponent->int, common denominator
class P:
    __slots__='c','d'
    def __init__(s,c,d=1): s.c={k:v for k,v in c.items() if v}; s.d=d
    def __mul__(s,o):
        if not isinstance(o,P): o=Fr(o); return P({k:v*o.numerator for k,v in s.c.items()},s.d*o.denominator)
        r={}; b=list(o.c.items())
        for (a0,a1,a2,a3),u in s.c.items():
            for (b0,b1,b2,b3),v in b: k=(a0+b0,a1+b1,a2+b2,a3+b3); r[k]=r.get(k,0)+u*v
        return P(r,s.d*o.d)
    __rmul__=__mul__
    def __add__(s,o):
        g=gcd(s.d,o.d); f1=o.d//g; f2=s.d//g; r={k:v*f1 for k,v in s.c.items()}
        for k,v in o.c.items(): r[k]=r.get(k,0)+v*f2
        return P(r,s.d*f1)
    def red(s):
        g=s.d
        for v in s.c.values(): g=gcd(g,v)
        return P({k:v//g for k,v in s.c.items()},s.d//g) if g>1 else s
def lin(*a): return P({tuple(int(i==m) for i in range(4)):a[m] for m in range(4)})
ONE=P({(0,0,0,0):1}); FAC={}
def reg(name,p):   # factor with a definite sign: all coefficients of one sign (exact), else sign '+' is claimed and must be certified
    sg={v>0 for v in p.c.values()}; FAC[name]=(p,(1 if sg=={True} else -1 if sg=={False} else 0)); return name
UNK={}
def regR(name,q,claim=True):
    """q is an R that is claimed to be > 0. Sign of its polynomial part = product of the signs of its factors; checked by coefficients or put on the list UNK."""
    if name in FAC: return
    reg(name,q.p); t=1
    for k,v_ in q.e.items():
        if FAC[k][1]==-1 and v_%2: t=-t
    if FAC[name][1]==0:
        FAC[name]=(q.p,t)
        if claim: UNK[name]=(q.p*t).red()
    else: assert FAC[name][1]==t,'factor '+name+' has the wrong sign'
class R:   # p * product of factors^e
    __slots__='p','e'
    def __init__(s,p,e=None): s.p=p; s.e={k:v for k,v in (e or {}).items() if v}
    def __mul__(s,o):
        if not isinstance(o,R): return R(s.p*o,s.e)
        e=dict(s.e)
        for k,v in o.e.items(): e[k]=e.get(k,0)+v
        return R(s.p*o.p,e)
    __rmul__=__mul__
    def __add__(s,o):
        if not s.p.c: return o
        if not o.p.c: return s
        e={k:min(s.e.get(k,0),o.e.get(k,0)) for k in set(s.e)|set(o.e)}; a,b=s.p,o.p
        for k in e:
            for _ in range(s.e.get(k,0)-e[k]): a=a*FAC[k][0]
            for _ in range(o.e.get(k,0)-e[k]): b=b*FAC[k][0]
        return R((a+b).red(),e)
    def __neg__(s): return R(s.p*(-1),s.e)
    def __sub__(s,o): return s+(-o)
def F_(**e): return R(ONE,e)
def sgn(r):   # polynomial with the same sign as r on the region (factors of unknown sign count as + and are certified separately)
    q=1
    for k,v in r.e.items():
        if FAC[k][1]==-1 and v%2: q=-q
    return (r.p*q).red()
# ---------- letters.  P: x>0 ; M: x1<0<x2,x3, 1+x1+x2+x3<0 ; N: X<0, x1+x2+x3<1
one4=(1,1,1,1)
if REGION=='P': EP=1; U=lin(1,0,0,0); X=[lin(0,1,0,0),lin(0,0,1,0),lin(0,0,0,1)]
if REGION=='N': EP=-1; U=lin(*one4); X=[lin(0,1,0,0),lin(0,0,1,0),lin(0,0,0,1)]
# M: c_1<0. xi=-x1=1+x2+x3+w0, e=1+U/w0. M1: e>=3 (U=2 w0+z1) ; M2: e<=3 (U=2 z1, w0=z0+z1)
if REGION=='M1': EP=1; U=lin(2,1,0,0); W0=lin(1,0,0,0)
if REGION=='M2': EP=1; U=lin(0,2,0,0); W0=lin(1,1,0,0)
if REGION[0]=='M': X=[(U+lin(0,0,1,1)+W0)*(-1),lin(0,0,1,0),lin(0,0,0,1)]
S_=X[0]+X[1]+X[2]; reg('U',U); reg('S',S_); reg('T',U+S_*EP)
for a in range(3): reg('x%d'%a,X[a]); reg('r%d'%a,U+X[a]*EP)
for a in range(3): b,c=(a+1)%3,(a+2)%3; reg('s%d'%a,X[b]+X[c]); reg('v%d'%a,U+(X[b]+X[c])*EP)   # pair opposite to a
x=[R(ONE,{'x%d'%a:1,'U':-1}) for a in range(3)]; r=[R(ONE,{'r%d'%a:1,'U':-1}) for a in range(3)]
ix=[R(ONE,{'x%d'%a:-1,'U':1}) for a in range(3)]; ir=[R(ONE,{'r%d'%a:-1,'U':1}) for a in range(3)]
s=[R(ONE,{'s%d'%a:1,'U':-1}) for a in range(3)]; v=[R(ONE,{'v%d'%a:1,'U':-1}) for a in range(3)]; one=R(ONE); zero=R(P({}))
e=F_(S=1,T=-1)
def sq(c): return Fr(c,100)**2
PAIRS={'P':[(Fr(5,4),Fr(89,10),Fr(1),(1,))],
 'M2':[(sq(c),Fr(n,100),Fr(1),(1,)) for c,n in ((115,910),(120,945),(125,982),(130,1022),(135,1075))],
 'M1':[(sq(115),Fr(91,10),Fr(1),(1,)),(sq(135),Fr(1075,100),Fr(4,5),(1,)),(sq(160),Fr(147,10),Fr(1,2),(1,Fr(1,2),0))],
 'N':[(sq(135),Fr(1075,100),Fr(1),(1,)),(sq(160),Fr(147,10),Fr(1,2),(1,Fr(1,2),0))]}[REGION]
if CONTROL==1: PAIRS=[(k*Fr(7,10),n,l,ph) for k,n,l,ph in PAIRS]
T1=Fr(16547,10000); MUA=Fr(58,10); QN=Fr(45,100)
def rho_of(mx):   # mx: index of the largest x (region P only)
    if REGION in ('N','M1'): q=e*Fr(2,3)
    elif REGION=='P':     # d=1/(3+s+11s/(s+9/4)), s = sum of the two smaller x
        i,j=[a for a in range(3) if a!=mx]; sm=X[i]+X[j]; f=sm*4+U*9; den=(U*3+sm)*f+sm*U*44; reg('d%d'%mx,den); q=e*R(den+f*U*(-1),{'d%d'%mx:-1})
    else:                 # M2: d=[w^2+w+4s w^2/(2w+s)]/[(1+w)((s+w)(1+s)+2w)+11 s w^2/(s+9/4)], s=x2+x3, w=W0
        sm=X[1]+X[2]; w=W0; f=sm*4+U*9; g=w*2+sm; num=f*((w*w+w*U)*g+sm*w*w*4)*U; den=g*(f*(U+w)*((sm+w)*(U+sm)+w*U*2)+sm*w*w*U*44); reg('d0',den); q=e*R(den+num*(-1),{'d0':-1})
    return q*Fr(3,2) if CONTROL==2 else q
def quad(a,b,C): return [C[0]*a[0]*a[0]+C[1]*b[0]*b[0]+C[2]*a[0]*b[0]*2,C[0]*a[1]*a[1]+C[1]*b[1]*b[1]+C[2]*a[1]*b[1]*2,C[0]*a[0]*a[1]+C[1]*b[0]*b[1]+C[2]*(a[0]*b[1]+a[1]*b[0])]
def had(p,q): return [p[m]*q[m] for m in range(3)]
def add(p,q): return [p[m]+q[m] for m in range(3)]
def scal(p,c): return [q*c for q in p]
def psd(C): return [sgn(C[0]),sgn(C[1]),sgn(C[0]*C[1]-C[2]*C[2])]
def inv(M,name):
    d=M[0]*M[1]-M[2]*M[2]
    regR(name,d,name[0]!='M')      # M.. > 0 follows from the K conditions of the same pair (M >= n l e F, F > 0)
    di=R(ONE,{**{k:-q for k,q in d.e.items()},name:-1}); return [M[1]*di,M[0]*di,M[2]*di*(-1)]
A={};Nu={};Sm={};FF={};BB={}
for k in range(3):
    i,j=(k+1)%3,(k+2)%3     # row k, basis (m_ki,m_kj)
    A[k]=[s[j]*r[i]*ix[k],s[i]*r[j]*ix[k],x[i]*x[j]*ix[k]*EP]; Nu[k]=([v[j]*ir[k],x[j]*ir[k]*EP],[x[i]*ir[k]*EP,v[i]*ir[k]]); Sm[k]=[v[j]*ix[i]*ir[k],v[i]*ix[j]*ir[k],ir[k]*EP]
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    FF[i]=[x[j]*v[k]*ix[i],x[k]*v[j]*ix[i],x[j]*x[k]*ix[i]*EP]; i2=ix[i]*ix[i]
    BB[i]=[r[i]*r[j]*x[j]*i2+x[j]+v[k]*ix[k]*ix[i]*x[j],r[i]*r[k]*x[k]*i2+x[k]+v[j]*ix[j]*ix[i]*x[k],r[i]*x[j]*x[k]*i2*EP]
AND=lambda *q:('and',list(q)); OR=lambda *q:('or',list(q)); LAZY=lambda f:('lazy',f)
def leaf(nm,L): return AND(*[('leaf',nm,p) for p in L])
def part(i,mx):
    j,k=(i+1)%3,(i+2)%3; rho=rho_of(mx); mm=[one,one*(-1)]; njk,nji=Nu[j]; nki,nkj=Nu[k]; Fi=inv(FF[i],'F%d'%i)
    a1=[q*r[j]*(-1) for q in nji]; b1=[q*r[k] for q in mm]; a2=[q*r[j] for q in mm]; b2=[q*r[k] for q in nki]; c1=[q*r[k] for q in njk]; c2=[q*r[j]*(-1) for q in nkj]; fk,fj=x[k]*ir[k],x[j]*ir[j]
    def L2(l): return AND(*[leaf('L2 i%d row%d l%s'%(i,row,l),psd(add(scal(A[row],e*l),scal(quad(a,b,scal(Fi,f)),-1)))) for a,b,f,row in ((a1,b1,fk,j),(a2,b2,fj,k))])
    cov=lambda u,w,Ai:[u[0]*u[0]*Ai[0]+u[1]*u[1]*Ai[1]+u[0]*u[1]*Ai[2]*2,w[0]*w[0]*Ai[0]+w[1]*w[1]*Ai[1]+w[0]*w[1]*Ai[2]*2,u[0]*w[0]*Ai[0]+u[1]*w[1]*Ai[1]+(u[0]*w[1]+u[1]*w[0])*Ai[2]]
    TA=quad(a1,c1,had(Fi,cov(nkj,nki,inv(A[k],'A%d'%k)))); TB=quad(c2,b2,had(Fi,cov(nji,njk,inv(A[j],'A%d'%j))))
    def kap(K): return OR(leaf('kap i%d K2=%s'%(i,K),psd(add(scal(A[j],K),scal(TA,-1)))),leaf("kap' i%d K2=%s"%(i,K),psd(add(scal(A[k],K),scal(TB,-1)))))
    XX=add(BB[i],scal(FF[i],Fr(-2*EP)))
    def nodes(N): return [(Fr(1),rho*Fr(4,3),1/MUA,'a'),(Fr(20,3),e*Fr(20,9)+rho*Fr(100,9),N*QN,'b'),(10-3*T1,e*(2*T1)+rho*(10+T1),N,'c'),(Fr(0),e*Fr(20,3)+rho*Fr(40,3),N,'d')]
    def K(N,l): return AND(*[leaf('K%s i%d N=%s l=%s'%(nm,i,N,l),psd(add(scal(XX,c0),scal(FF[i],c1_-e*(n*l)))) if c0 else [sgn(c1_-e*(n*l))]) for c0,c1_,n,nm in nodes(N)])
    def half(N,c):
        L=[]; Sk=[Sm[k][1],Sm[k][0],Sm[k][2]]; Sj=[Sm[j][1],Sm[j][0],Sm[j][2]]
        for c0,c1_,n,nm in nodes(N):
            Mi=inv(add(scal(XX,c0),scal(FF[i],c1_)) if c0 else scal(FF[i],c1_),'M%d%s%d'%(i,nm,mx))
            for (a,b,f,row,p,q,Sx) in ((a1,b1,fk,j,a1,c1,Sk),(a2,b2,fj,k,c2,b2,Sj)): L.append(leaf('half%s i%d row%d c=%s'%(nm,i,row,c),psd(add(A[row],scal(add(quad(a,b,scal(Mi,f)),scal(quad(p,q,had(Mi,Sx)),c)),-n)))))
        return AND(*L)
    C=[]
    for fr in (Fr(1),Fr(2,3)):       # C_rho >= 0 at rho and 2 rho/3 (copositivity)
        al=(e*2-rho*fr); regR('al%d%s'%(mx,fr),al); ia=R(ONE,{**{q:-w for q,w in al.e.items()},'al%d%s'%(mx,fr):-1})
        kk=[(v[a]-s[a]*ia)*ir[(a+1)%3]*ir[(a+2)%3] for a in range(3)]; ok=[one-kk[a] for a in range(3)]; su=(kk[j]+kk[k])*2-kk[i]; st=kk[0]+kk[1]+kk[2]-one*2
        C+=[leaf('k in [0,1] i%d %s'%(i,fr),[sgn(kk[i]),sgn(ok[i])]),OR(leaf('mix1 i%d %s'%(i,fr),[sgn(su)]),leaf('mix2 i%d %s'%(i,fr),[sgn(kk[j]*kk[k]*ok[i]*16-su*su)]))]
        if i==0: C.append(OR(leaf('same1 %s'%fr,[sgn(st*(-1))]),leaf('same2 %s'%fr,[sgn(ok[0]*ok[1]*ok[2]*4-st*st)])))
    def nn(K0,N,ph):
        o=[]
        for f in ph:
            f=Fr(f); c=((1-f)/2)**2
            if f==1: o.append(kap(K0))
            elif f>0: o.append(LAZY(lambda f=f,c=c: AND(kap(K0/f**2),half(N,c))))
            else: o.append(LAZY(lambda c=c: half(N,c)))
        return OR(*o)
    return L2,K,nn,AND(*C)
def tree(I,mx):
    pt=[part(i,mx) for i in I]; sg=AND(*[leaf('sign of '+k,[UNK[k]]) for k in list(UNK)]); UNK.clear(); hc=hform() if REGION[0]=='M' else []
    prs=OR(*[AND(*[AND(q[0](l),q[1](N,l),q[2](K0,N,ph)) for q in pt]) for K0,N,l,ph in PAIRS])
    return AND(sg,*[q[3] for q in pt],*hc,prs)
def hform():
    """Sum c_i R_H,i >= 0 for c_1<0: row a of Hr gives T_a, order (a,l,m): T_aa=2e p_a, T_al=2e+w_a+w_l, T_ll=p_l(2e+w_a+w_l), T_lm=2e+w_1+w_2+w_3 ; leading minors."""
    p=[r[a]*ix[a] for a in range(3)]; E=e*2; o=[]; sw=ix[0]+ix[1]+ix[2]
    for a in range(3):
        l,m=(a+1)%3,(a+2)%3; al,am=E+ix[a]+ix[l],E+ix[a]+ix[m]; t11=E*p[a]; t22=p[l]*al; t33=p[m]*am; t23=E+sw
        o.append(leaf('H row%d'%a,[sgn(t11),sgn(t11*t22-al*al),sgn(t11*t33-am*am),sgn(t11*(t22*t33-t23*t23)-al*(al*t33-t23*am)+am*(al*t23-t22*am))]))
    return o
# ---------- Bernstein on [0,1]^3
u_=2.0**-52
def tensor(p,order):   # z_order[0]=1 >= ...
    D={}
    for ex,c in p.c.items():
        a=[ex[order[m]] for m in range(4)]; D[(a[1]+a[2]+a[3],a[2]+a[3],a[3])]=c     # homogeneous: injective
    if not D: return None
    lo=[min(q[m] for q in D) for m in range(3)]; dg=[max(q[m] for q in D)-lo[m] for m in range(3)]; C=np.zeros([d+1 for d in dg],dtype=object); C[...]=0
    for q,c in D.items(): C[q[0]-lo[0],q[1]-lo[1],q[2]-lo[2]]=c
    for ax,d in enumerate(dg):   # b_i=Sum_k comb(i,k)/comb(d,k) a_k ; multiply by lcm of comb(d,k)
        L=1
        for q in range(d+1): L=L*comb(d,q)//gcd(L,comb(d,q))
        M=np.array([[comb(a,b)*(L//comb(d,b)) if b<=a else 0 for b in range(d+1)] for a in range(d+1)],dtype=object); C=np.moveaxis(np.tensordot(M,C,axes=(1,ax)),0,ax)
    big=2**max(abs(int(q)) for q in C.ravel()).bit_length()
    V0=np.array([int(q)/big for q in C.ravel()]).reshape(C.shape)      # int/int is correctly rounded in Python
    nz=np.array([int(q)!=0 for q in C.ravel()]).reshape(C.shape)
    return V0,np.where(nz,np.abs(V0)*u_+1e-300,0.)                     # exact zeros have error zero
def split(T,ax):
    V,E=T; V=np.moveaxis(V,ax,0); E=np.moveaxis(E,ax,0); d=V.shape[0]-1; L=np.empty_like(V); LE=np.empty_like(E); V=V.copy();E=E.copy(); L[0]=V[0];LE[0]=E[0]
    for q in range(1,d+1): V[:d+1-q]=.5*(V[:d+1-q]+V[1:d+2-q]); E[:d+1-q]=(.5*(E[:d+1-q]+E[1:d+2-q])+np.abs(V[:d+1-q])*u_)*(1+4*u_); L[q]=V[0]; LE[q]=E[0]
    return (np.moveaxis(L,0,ax),np.moveaxis(LE,0,ax)),(np.moveaxis(V,0,ax),np.moveaxis(E,0,ax))
def fbar():
    """W<1: on [10/9,t1] with f<=beta/sqrt3, on [t1,10/3] with f^2(1+k/5)<=k(7/5-3b/5)-9k^2/5+2k^3/5, k in [0,3/2]. Exact, Bernstein in (b,k)."""
    for K2,NN,_,_ in PAIRS: fbar1(K2,NN)
def fbar1(K2,NN):
    N1=NN*QN; Ku=Fr(int((float(K2)**.5)*10**6)+1,10**6); assert Ku*Ku>=K2; l0,l1=1/N1,1/NN; a,b=Fr(10,9),T1
    # one letter u in [0,1], t=a+(b-a)u : q=1-(4/3)(t-1)(10-3t)l-(2/3)Ku(t-1)
    pm=lambda p,q:[sum(p[i]*q[n-i] for i in range(len(p)) if 0<=n-i<len(q)) for n in range(len(p)+len(q)-1)]
    t=[a,b-a]; q=pm(pm([t[0]-1,t[1]],[10-3*t[0],-3*t[1]]),[l0,l1-l0]); q=[-Fr(4,3)*c for c in q]; q[0]+=1-Fr(2,3)*Ku*(a-1); q[1]-=Fr(2,3)*Ku*(b-a)
    def ber(p): d=len(p)-1; return [sum(Fr(comb(i,k),comb(d,k))*p[k] for k in range(i+1)) for i in range(d+1)]
    def dc(c): 
        L=[c[0]];H=[c[-1]]
        while len(c)>1: c=[(c[i]+c[i+1])/2 for i in range(len(c)-1)]; L.append(c[0]); H.append(c[-1])
        return L,H[::-1]
    st=[ber(q)]; n1=0
    while st and n1<10000:
        c=st.pop(); n1+=1
        if min(c)>0: continue
        assert max(c)>0,'fails'; st+=list(dc(c))
    ok1=not st
    # node t in (1,10/9): 
    ok0=Fr(4,3)*Fr(1,9)*MUA+Fr(2,3)*Ku*Fr(1,9)<1
    # two letters: b=b0+(7/3-b0)u, k=3w/2 ; G=1-(4/3)b(7-3b)/N >0 and G^2(1+k/5)-(4/3)K2(...)>0
    b0=T1-1; B=[b0,Fr(7,3)-b0]; G=[-Fr(4,3)/NN*c for c in pm(B,[7-3*B[0],-3*B[1]])]; G[0]+=1; G2=pm(G,G)
    Q=[[Fr(0)]*4 for _ in range(5)]; h=Fr(3,2)
    for i in range(5): Q[i][0]+=G2[i]; Q[i][1]+=G2[i]*h/5
    for i,c in enumerate([Fr(7,5)-Fr(3,5)*B[0],-Fr(3,5)*B[1]]): Q[i][1]-=Fr(4,3)*K2*c*h
    Q[0][2]+=Fr(4,3)*K2*Fr(9,5)*h*h; Q[0][3]-=Fr(4,3)*K2*Fr(2,5)*h**3
    C=[ber(r_) for r_ in Q]; C=[list(r_) for r_ in zip(*[ber(list(col)) for col in zip(*C)])]; st=[(C,0)]; n2=0; low=min(ber(G))
    while st and n2<20000:
        C,dep=st.pop(); n2+=1
        if min(min(r_) for r_ in C)>0: continue
        assert max(max(r_) for r_ in C)>0,'fails'
        if dep%2: hh=[dc(r_) for r_ in C]; st+=[([q[0] for q in hh],dep+1),([q[1] for q in hh],dep+1)]
        else: hh=[dc(list(col)) for col in zip(*C)]; st+=[([list(r_) for r_ in zip(*[q[0] for q in hh])],dep+1),([list(r_) for r_ in zip(*[q[1] for q in hh])],dep+1)]
    print('FBAR',REGION,'K0^2',K2,'N',NN,'t<=10/9',ok0,'[10/9,t1]',ok1,n1,'boxes; [t1,10/3]',not st,n2,'boxes; G>0',low>0)
def simp(T):      # returns True, False or a reduced tree
    k=T[0]
    if k=='leaf':
        q=T[2]
        if q is None or bool((q[0]>=q[1]).all()): return True
        if bool((q[0]<-q[1]).all()): return False
        return T
    if k=='lazy': return T
    L=[]
    for c in T[1]:
        c=simp(c)
        if c is (k=='or'): return c
        if c is not True and c is not False: L.append(c)
    return (k=='and') if not L else (L[0] if len(L)==1 else (k,L))
def lmap(T,f): return f(T) if T[0]=='leaf' else T if T[0]=='lazy' else (T[0],[lmap(c,f) for c in T[1]])
def splitT(T,ax):
    if T[0]=='leaf': h=split(T[2],ax); return ('leaf',T[1],h[0]),('leaf',T[1],h[1])
    if T[0]=='lazy': return T,T
    h=[splitT(c,ax) for c in T[1]]; return (T[0],[q[0] for q in h]),(T[0],[q[1] for q in h])
def restrict(T,lo,dep):   # tensor on the cube -> tensor on the box
    def f(L):
        q=L[2]
        for d in range(dep):
            if q is None: break
            ax=d%3; w=2.0**-(d//3+1); q=split(q,ax)[1 if (lo[ax]/w)%2>=1 else 0]
        return ('leaf',L[1],q)
    return lmap(T,f)
def names(T): return [T[1]] if T[0]=='leaf' else ['lazy'] if T[0]=='lazy' else sum((names(c) for c in T[1]),[])
def expand(T,order,lo,dep):   # build the lazy parts, once per ordering
    if T[0]=='leaf': return T
    if T[0]=='lazy':
        key=(id(T[1]),order)
        if key not in EXP: EXP[key]=lmap(T[1](),lambda L:('leaf',L[1],tensor(L[2],order)))
        return restrict(EXP[key],lo,dep)
    return (T[0],[expand(c,order,lo,dep) for c in T[1]])
EXP={}
def main():
    t0=time.time(); sym=REGION in ('P','N'); I=[0] if REGION=='P' else [0,1,2]; bx=op=0; TR={}; worst=(9,)
    for order in itertools.permutations(range(4)):
        if REGION!='P' and order.index(2)>order.index(3): continue          # x2 <-> x3 (for N one of the six permutations)
        if REGION=='N' and not order.index(1)<order.index(2)<order.index(3): continue
        mx=next(q for q in order if q>0)-1 if REGION=='P' else 0
        if mx not in TR: TR[mx]=tree(I,mx); print('built',REGION,mx,len(names(TR[mx])),'leaves, max degree',max(max((sum(next(iter(L[2].c))) for L in [L_] if L[2].c),default=0) for L_ in flat(TR[mx])),'%.1fs'%(time.time()-t0),flush=True)
        if MODE=='info': continue
        if MODE=='sample':
            g=np.random.default_rng(7+sum(q*10**m for m,q in enumerate(order))); K=1500; rr=np.minimum(1,10**(-g.random((3,K))*g.choice([.3,1,3,8],size=(3,K)))); z=np.ones((4,K)); z[order[1]]=rr[0]; z[order[2]]=rr[0]*rr[1]; z[order[3]]=rr[0]*rr[1]*rr[2]; lz=np.log(z)
            def val(T):
                if T[0]=='leaf':
                    p=T[2]
                    if not p.c: return np.zeros(K)
                    ex=np.array(list(p.c),float); m=max(map(abs,p.c.values())); cf=np.array([c/m for c in p.c.values()]); q=np.exp(ex@lz)*cf[:,None]; return q.sum(0)/np.abs(q).sum(0)
                if T[0]=='lazy':
                    if id(T[1]) not in EXP: EXP[id(T[1])]=T[1]()
                    return val(EXP[id(T[1])])
                V=[val(c) for c in T[1]]; return np.min(V,0) if T[0]=='and' else np.max(V,0)
            for c in TR[mx][1]:
                w=val(c); q=int(w.argmin()); print('  %s min %.2e'%(','.join(sorted(set(names(c))))[:60],w[q]),'neg share %.4f'%np.mean(w<-1e-12),order,z[:,q].round(6).tolist() if w[q]<-1e-12 else '',flush=True)
            if time.time()-t0>TL: return
            continue
        T=lmap(TR[mx],lambda L:('leaf',L[1],tensor(L[2],order))); st=[((0.,0.,0.),0,T)]; nb=no=0
        while st:
            lo,dep,T=st.pop(); nb+=1; T=simp(T)
            if T is True: continue
            if T is not False and 'lazy' in names(T) and dep>=LZ: T=simp(expand(T,order,lo,dep))
            if T is True: continue
            if T is False or dep>=42 or time.time()-t0>TL:
                no+=1; print('OPEN' if T is not False else 'FALSE',REGION,order,lo,dep,[] if T is False else names(T)[:6],flush=True)
                if no>5: break
                continue
            ax=dep%3; a_,b_=splitT(T,ax); hi=list(lo); hi[ax]+=2.0**-(dep//3+1); st+=[(tuple(hi),dep+1,b_),(lo,dep+1,a_)]
        bx+=nb; op+=no; print('RESULT',REGION,'order',order,'boxes',nb,'open',no,'time %.1f'%(time.time()-t0),flush=True)
    if MODE=='prove': print('TOTAL',REGION,'control',CONTROL,'boxes',bx,'open',op,'PROVED' if op==0 else 'NOT PROVED')
LZ=6
def flat(T): return [T] if T[0]=='leaf' else [] if T[0]=='lazy' else sum((flat(c) for c in T[1]),[])
if __name__=='__main__': fbar() if MODE=='fbar' else main()
