"""First program for the theorem on one set of O6-planes: sign conditions for polynomials in four letters. Needs numpy; reads no other file.
usage: python prove1.py REGION MODE [--part A/B] [--cut D] [--seconds S] [--control C] [--stop N] [--near z0,z1,z2,z3] [--expect-fail]
 REGION  P, M1, M2, N, or all (one after the other). The regions, the conditions and the constants are those of the section on the criterion in the paper; README.txt has the list.
 MODE    prove | fbar (the scalar inequality, exact fractions) | sample (random points, decides nothing) | info
 --part A/B     only the starting boxes number A, A+B, A+2B, ... ; the region is proved when all B parts are.
 --cut D        cut every ordering D times before the work is divided into parts (default 0: the starting boxes are the orderings).
 --seconds S    time limit by a signal. The result is then NOT PROVED, also with --expect-fail.
 --stop N       give up an ordering after N open boxes (default: never).
 --control C    1: factor 0.7 in the bound (kap); 2: rho times 1.5; 3: factor 0.8 in the bound (L2); 4: factor 0.1 in the bound (half); 5: factor 1.5 in the entry T_lm of (H).
 --near z       only the boxes around one point, down to --depth. Proves nothing for the region; used for the controls.
Exit code 0 if and only if PROVED (with --expect-fail: if and only if NOT PROVED). The last line is always LAST ... ALL=True or ALL=False.
Method. All conditions are signs of integer polynomials, homogeneous in four letters z >= 0. The orthant is cut into the orderings of the letters; in one ordering
z = (1,r1,r1r2,r1r2r3) with 0 <= r <= 1. A polynomial is >= 0 on a box if its Bernstein coefficients there are >= the error bound (floating point with an
error array for each coefficient, no change of the rounding mode; coefficients that are exactly zero have error zero). The constants (K0,N), lambda_i, theta_i are guessed at the
centre of the box, and at points near to the faces r_a = 0 if the box touches them. The guess proves nothing: every condition for these constants is then certified on the whole box, otherwise the box is cut in two."""
import sys,time,itertools,math,subprocess,argparse,signal
from decimal import Decimal as Dc,getcontext
from fractions import Fraction as Fr
from math import comb,gcd
import numpy as np
ap=argparse.ArgumentParser(); ap.add_argument('region',choices=['P','M1','M2','N','all']); ap.add_argument('mode',choices=['prove','fbar','sample','info'])
ap.add_argument('--seconds',type=float,default=1e9); ap.add_argument('--control',type=int,default=0); ap.add_argument('--stop',type=int,default=10**9); ap.add_argument('--expect-fail',action='store_true'); ap.add_argument('--depth',type=int,default=60); ap.add_argument('--points',type=int,default=600)
ap.add_argument('--part',default='0/1'); ap.add_argument('--cut',type=int,default=0); ap.add_argument('--near',default='')
ARG=ap.parse_args(); REGION=ARG.region; MODE=ARG.mode; TL=ARG.seconds; CONTROL=ARG.control; PA,PB=map(int,ARG.part.split('/')); assert 0<=PA<PB
def finish(ok,text):
    good=(not ok) if ARG.expect_fail else ok
    print('LAST first',REGION,MODE,'part',ARG.part,'cut',ARG.cut,'control',CONTROL,'near '+ARG.near if ARG.near else '',text,'(a failure is expected)' if ARG.expect_fail else '','ALL=%s'%good,flush=True); sys.exit(0 if good else 1)
if REGION=='all':
    res=[]
    for rg in ('P','M1','M2','N'):
        c=[sys.executable,sys.argv[0],rg]+sys.argv[2:]; res.append(subprocess.run(c).returncode==0)
    print('LAST all',MODE,'control',CONTROL,dict(zip(('P','M1','M2','N'),res)),'ALL=%s'%all(res)); sys.exit(0 if all(res) else 1)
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
# (K0^2, N): each pair is certified by the mode fbar. Region P uses one pair only (there only i = 0 is computed, the rest is cyclic symmetry).
def sq(c): return Fr(c,1000)**2
TABLE=[(sq(800),Fr(740,100)),(sq(1000),Fr(824,100)),(Fr(5,4),Fr(89,10)),(sq(1135),Fr(899,100)),(sq(1150),Fr(910,100)),(sq(1170),Fr(923,100)),(sq(1190),Fr(937,100)),(sq(1210),Fr(951,100)),(sq(1240),Fr(974,100)),
 (sq(1270),Fr(998,100)),(sq(1300),Fr(1024,100)),(sq(1350),Fr(1075,100)),(sq(1420),Fr(1161,100)),(sq(1500),Fr(1278,100)),(sq(1600),Fr(1470,100))]
if REGION=='P': TABLE=TABLE[2:3]
LAM=[Fr(q,100) for q in (100,97,94,90,85,80,75,70,60,50,40,30,20,10)]
PH=(Fr(1),Fr(1,2),Fr(0))          # theta: the part of the product term that is paid with K0
HALF=REGION in ('M1','N'); HROWS=(2,8,11,14)     # theta < 1 only there, and only with these rows of TABLE
CF=Fr(7,10) if CONTROL==1 else Fr(1); CL=Fr(8,10) if CONTROL==3 else Fr(1); CH=Fr(1,10) if CONTROL==4 else Fr(1); CT=Fr(3,2) if CONTROL==5 else Fr(1)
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
class Inv:      # exact inverse with a registered determinant
    def __call__(s,M,name):
        d=M[0]*M[1]-M[2]*M[2]; regR(name,d,name[0]!='M')      # M.. > 0 follows from the (K) conditions of the same box (M >= n lam e F, F > 0)
        di=R(ONE,{**{k:-q for k,q in d.e.items()},name:-1}); return [M[1]*di,M[0]*di,M[2]*di*(-1)]
def finv(M,name): d=M[0]*M[1]-M[2]*M[2]; return [M[1]/d,M[0]/d,-M[2]/d]
getcontext().prec=100
dec=lambda q:Dc(q.numerator)/Dc(q.denominator)
def nodes(rho,e,cv=lambda q:q):  # (factor of B-2 eps F, factor of F, unit of n, does n scale with N)
    return {'a':(cv(Fr(1)),rho*cv(Fr(4,3)),1/MUA,0),'b':(cv(Fr(20,3)),e*cv(Fr(20,9))+rho*cv(Fr(100,9)),QN,1),'c':(cv(10-3*T1),e*cv(2*T1)+rho*cv(10+T1),Fr(1),1),'d':(cv(Fr(0)),e*cv(Fr(20,3))+rho*cv(Fr(40,3)),Fr(1),1)}
class Geo:
    """All matrices for exact letters (class R) or for 60-digit decimals (the guess); the same lines are used for both."""
    def __init__(g,x,r,ix,ir,s,v,e,rho,one,inv,I,tag,cv=lambda q:q):
        A={};Nu={};Sm={}; g.A=A; g.e=e; g.rho=rho; g.inv=inv; g.tag=tag; g.nd=nodes(rho,e,cv); g.row={}; g.F={}; g.XX={}; g.T={}; g.H={}
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3     # row k, basis (m_ki,m_kj)
            A[k]=[s[j]*r[i]*ix[k],s[i]*r[j]*ix[k],x[i]*x[j]*ix[k]*EP]; Nu[k]=([v[j]*ir[k],x[j]*ir[k]*EP],[x[i]*ir[k]*EP,v[i]*ir[k]]); Sm[k]=[v[j]*ix[i]*ir[k],v[i]*ix[j]*ir[k],ir[k]*EP]
        for i in I:
            j,k=(i+1)%3,(i+2)%3; i2=ix[i]*ix[i]; g.F[i]=F=[x[j]*v[k]*ix[i],x[k]*v[j]*ix[i],x[j]*x[k]*ix[i]*EP]
            B=[r[i]*r[j]*x[j]*i2+x[j]+v[k]*ix[k]*ix[i]*x[j],r[i]*r[k]*x[k]*i2+x[k]+v[j]*ix[j]*ix[i]*x[k],r[i]*x[j]*x[k]*i2*EP]
            g.XX[i]=add(B,scal(F,-2*EP)); mm=[one,one*(-1)]; njk,nji=Nu[j]; nki,nkj=Nu[k]; Fi=inv(F,'F%d'%i)
            a1=[q*r[j]*(-1) for q in nji]; b1=[q*r[k] for q in mm]; a2=[q*r[j] for q in mm]; b2=[q*r[k] for q in nki]; c1=[q*r[k] for q in njk]; c2=[q*r[j]*(-1) for q in nkj]; fk,fj=x[k]*ir[k],x[j]*ir[j]
            g.row[i]={j:quad(a1,b1,scal(Fi,fk)),k:quad(a2,b2,scal(Fi,fj))}      # (L2): row n_j with h_k, and the mirror image
            cov=lambda u,w,Ai:[u[0]*u[0]*Ai[0]+u[1]*u[1]*Ai[1]+u[0]*u[1]*Ai[2]*2,w[0]*w[0]*Ai[0]+w[1]*w[1]*Ai[1]+w[0]*w[1]*Ai[2]*2,u[0]*w[0]*Ai[0]+u[1]*w[1]*Ai[1]+(u[0]*w[1]+u[1]*w[0])*Ai[2]]
            g.T[i]={j:quad(a1,c1,had(Fi,cov(nkj,nki,inv(A[k],'A%d'%k)))),k:quad(c2,b2,had(Fi,cov(nji,njk,inv(A[j],'A%d'%j))))}
            g.H[i]={j:(a1,b1,fk,a1,c1,[Sm[k][1],Sm[k][0],Sm[k][2]]),k:(a2,b2,fj,c2,b2,[Sm[j][1],Sm[j][0],Sm[j][2]])}
    def M(g,i,nm): c0,c1,_,_=g.nd[nm]; return add(scal(g.XX[i],c0),scal(g.F[i],c1)) if c0 else scal(g.F[i],c1)
    def half(g,i,nm,row,c):       # trace form of the pair (row, node) without the factor n
        Mi=g.inv(g.M(i,nm),'M%d%s%s'%(i,nm,g.tag)); a,b,f,p,q,Sx=g.H[i][row]; return add(quad(a,b,scal(Mi,f)),scal(quad(p,q,had(Mi,Sx)),c))
def conds(g,key,N=None):
    """The condition with this key as a list of polynomials that must be >= 0."""
    t=key[0]
    if t=='L2': _,i,row,l=key; return psd(add(scal(g.A[row],g.e*(l*CL)),scal(g.row[i][row],-1)))
    if t=='kap': _,i,row,K2=key; return psd(add(scal(g.A[row],K2*CF),scal(g.T[i][row],-1)))
    if t=='K':
        _,i,nm,n=key; c0,c1,_,_=g.nd[nm]      # n = unit * (N if it scales) * lam
        return psd(add(scal(g.XX[i],c0),scal(g.F[i],c1-g.e*n))) if c0 else [sgn(c1-g.e*n)]
    if t=='half': _,i,nm,row,c,n=key; return psd(add(scal(g.A[row],CH),scal(g.half(i,nm,row,c),-n)))
AND=lambda *q:('and',list(q)); OR=lambda *q:('or',list(q))
STAT={}
def leaf(nm,L):
    for q,p in enumerate(L): STAT[(nm,q)]=p
    return AND(*[('leaf',(nm,q)) for q in range(len(L))])
def lemma2(mx,I,rho):
    C=[]
    for fr in (Fr(1),Fr(2,3)):       # C_rho >= 0 at rho and 2 rho/3 (copositivity)
        al=(e*2-rho*fr); nm='al%d%s'%(mx,fr); regR(nm,al); ia=R(ONE,{**{q:-w for q,w in al.e.items()},nm:-1})
        kk=[(v[a]-s[a]*ia)*ir[(a+1)%3]*ir[(a+2)%3] for a in range(3)]; ok=[one-kk[a] for a in range(3)]; st=kk[0]+kk[1]+kk[2]-one*2
        for i in I:
            j,k=(i+1)%3,(i+2)%3; su=(kk[j]+kk[k])*2-kk[i]; t='%d i%d %s'%(mx,i,fr); C.append(leaf('k in [0,1] '+t,[sgn(kk[i]),sgn(ok[i])]))
            op=[leaf('mix1 '+t,[sgn(su)]),leaf('mix2 '+t,[sgn(kk[j]*kk[k]*ok[i]*16-su*su)])]
            for c in (12,4):         # su >= -c k_p and 16 k_q (1-k_i) >= c^2 k_p give 16 k_p k_q (1-k_i) >= su^2 where su < 0
                for p,q in ((j,k),(k,j)): op.append(leaf('mix3 c%d p%d '%(c,p)+t,[sgn(su+kk[p]*c),sgn(kk[q]*ok[i]*16-kk[p]*(c*c))]))
            C.append(OR(*op))
        # third option: 4 Prod(1-k)-st^2-lam st >= 0 with lam = (1+eps S)/(2 r1 r2 r3) >= 0: where st > 0 this gives 4 Prod(1-k) >= st^2
        q=ok[0]*ok[1]*ok[2]*4-st*st; la=R(ONE*Fr(1,2),{'T':1,'U':-1})*ir[0]*ir[1]*ir[2]
        C.append(OR(leaf('same1 %d %s'%(mx,fr),[sgn(st*(-1))]),leaf('same2 %d %s'%(mx,fr),[sgn(q)]),leaf('same3 %d %s'%(mx,fr),[sgn(la),sgn(q-la*st)])))
    return C
def hform():
    """Sum c_i R_H,i >= 0 for c_1<0: row a of Hr gives T_a, order (a,l,m): T_aa=2e p_a, T_al=2e+w_a+w_l, T_ll=p_l(2e+w_a+w_l), T_lm=2e+w_1+w_2+w_3 ; leading minors."""
    p=[r[a]*ix[a] for a in range(3)]; E=e*2; o=[]; sw=ix[0]+ix[1]+ix[2]
    for a in range(3):
        l,m=(a+1)%3,(a+2)%3; al,am=E+ix[a]+ix[l],E+ix[a]+ix[m]; t11=E*p[a]; t22=p[l]*al; t33=p[m]*am; t23=(E+sw)*CT
        o.append(leaf('H row%d'%a,[sgn(t11),sgn(t11*t22-al*al),sgn(t11*t33-am*am),sgn(t11*(t22*t33-t23*t23)-al*(al*t33-t23*am)+am*(al*t23-t22*am))]))
    return o
class Region:
    def __init__(g,mx):
        g.I=[0] if REGION=='P' else [0,1,2]; g.mx=mx; rho=rho_of(mx); g.rho=rho; g.geo=Geo(x,r,ix,ir,s,v,e,rho,one,Inv(),g.I,'m%d'%mx); g.poly={}
        # rho in [0,e]
        fix=[leaf('rho %d'%mx,[sgn(rho),sgn(e-rho)])] if CONTROL!=2 else []
        fix+=lemma2(mx,g.I,rho); fix+=hform() if REGION[0]=='M' else []
        fix+=[leaf('positive %s'%k,[UNK[k]]) for k in list(UNK)]; UNK.clear(); g.fix=fix; g.lin={k:np.array([[FAC[k][0].c.get(tuple(int(i==m) for i in range(4)),0) for m in range(4)]],float) for k in FAC if all(sum(q)==1 for q in FAC[k][0].c)}
    def get(g,key,q):
        if key in STAT_KEYS: return STAT[(key,q)]
        if key not in g.poly: g.poly[key]=conds(g.geo,key); assert not UNK,'unexpected sign claim'
        return g.poly[key][q]
    def num(g,z):      # z: four positive Decimals
        f=lambda k:sum(int(c)*q for c,q in zip(g.lin[k][0],z)); U_=f('U'); xx=[sum(c*z[k.index(1)] for k,c in X[a].c.items())/U_ for a in range(3)]; rr=[f('r%d'%a)/U_ for a in range(3)]; ss=[f('s%d'%a)/U_ for a in range(3)]; vv=[f('v%d'%a)/U_ for a in range(3)]
        pw=[[Dc(1)] for _ in z]
        for q,t in zip(pw,z):
            for _ in range(80): q.append(q[-1]*t)
        evP=lambda p:sum(c*pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]*pw[3][k[3]] for k,c in p.c.items())/p.d
        ee=f('S')/f('T'); w=evP(g.rho.p)
        for k_,n_ in g.rho.e.items(): w*=evP(FAC[k_][0])**n_
        return Geo(xx,rr,[1/q for q in xx],[1/q for q in rr],ss,vv,ee,w,Dc(1),finv,g.I,'',dec)
def eig(Pm,Q):   # the two numbers t with det(Pm-t Q)=0, Q > 0, as floats
    D=Q[0]*Q[1]-Q[2]*Q[2]; t=(Pm[0]*Q[1]+Pm[1]*Q[0]-2*Pm[2]*Q[2])/D/2; d=(Pm[0]*Pm[1]-Pm[2]*Pm[2])/D; h=t*t-d; h=h.sqrt() if h>0 else Dc(0); return float(t-h),float(t+h)
FT=[(float(a),float(b)) for a,b in TABLE]; FL=[float(l) for l in LAM]; fCF=float(CF); fCL=dec(CL)
def data(g,z):
    """What a point needs: for each row i the smallest lambda_i, the smallest K0^2 for both forms of (kap), the largest N lambda_i (first node apart) and the values of (half)."""
    n=g.num(z); D={}
    for i in g.I:
        lam=max(eig(n.row[i][w],scal(n.A[w],n.e*fCL))[1] for w in n.row[i]); kp={w:eig(n.T[i][w],n.A[w])[1]/fCF for w in n.T[i]}
        Kn={nm:(float(c0)*eig(n.XX[i],n.F[i])[0]/float(n.e)+float(c1/n.e))/float(u) for nm,(c0,c1,u,_) in n.nd.items()}; h={}
        for c in (Fr(1,16),Fr(1,4)) if HALF else ():
            q={nm:max(eig(n.half(i,nm,w,dec(c)),n.A[w])[1] for w in n.H[i])/float(CH)*float(n.nd[nm][2]) for nm in n.nd}; h[c]=(q['a'],max(q['b'],q['c'],q['d']))
        D[i]=(lam,kp,Kn['a'],min(Kn['b'],Kn['c'],Kn['d']),h)
    return D,n.nd,{i:list(n.row[i]) for i in g.I}
lg=lambda a:math.log(max(a,1e-300))
def choose(g,zs):
    """Guess of (K0,N), lambda_i and theta_i with the largest smallest margin (logarithms) at all points of the list zs. Returns (margin, list of keys)."""
    L=[data(g,z) for z in zs]; nd,rows=L[0][1],L[0][2]; D={}
    for i in g.I:
        q=[a[0][i] for a in L]; kp={w:max(a[1][w] for a in q) for w in q[0][1]}; w0=min(kp,key=kp.get); D[i]=(max(a[0] for a in q),kp[w0],w0,min(a[2] for a in q),min(a[3] for a in q),{c:(max(a[4][c][0] for a in q),max(a[4][c][1] for a in q)) for c in q[0][4]})
    def search(tab,half):
        best=(-1e9,None)
        for (K2,N),(fK,fN) in tab:
            tot=9.; pick=[]
            for i in g.I:
                lam,kp,w0,ka,kN,h=D[i]; bl=(-1e9,None)
                for l,fl in zip(LAM,FL):
                    m=min(.3 if l==1 and lam<1.0000001 else lg(fl/lam) if lam>0 else 9.,lg(ka/fl),lg(kN/fN/fl))
                    if m>bl[0]: bl=(m,l)
                bp=(lg(fK/kp) if kp>0 else 9.,Fr(1))
                if half and bp[0]<.1:          # these conditions have a higher degree: only where theta=1 has no margin
                    for ph in PH[1:]:
                        c=((1-ph)/2)**2; m=min(lg(1/h[c][0]),lg(1/h[c][1]/fN),lg(fK/float(ph)**2/kp) if ph else 9.)
                        if m>bp[0]: bp=(m,ph)
                tot=min(tot,bl[0],bp[0]); pick.append((i,bl[1],bp[1],w0))
            if tot>best[0]: best=(tot,(K2,N,pick))
        return best
    tab=list(zip(TABLE,FT)); best=search(tab,False)
    if HALF and best[0]<.05: b2=search([tab[q] for q in HROWS],True); best=b2 if b2[0]>best[0] else best
    K2,N,pick=best[1]; keys=[]
    for i,l,ph,w0 in pick:
        keys+=[('K',i,nm,u*(N if sc else 1)*l) for nm,(_,_,u,sc) in nd.items()]+[('L2',i,w,l) for w in rows[i]]
        if ph>0: keys.append(('kap',i,w0,K2/ph**2))
        if ph<1: keys+=[('half',i,nm,w,((1-ph)/2)**2,u*(N if sc else 1)) for nm,(_,_,u,sc) in nd.items() for w in rows[i]]
    return best[0],keys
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
def fbar(): return all([fbar1(K2,NN) for K2,NN in TABLE])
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
    C=[ber(r_) for r_ in Q]; C=[list(r_) for r_ in zip(*[ber(list(col)) for col in zip(*C)])]; st=[(C,0)]; n2=0; low=1-Fr(49,9)/NN      # the largest value of b(7-3b) is 49/12
    while st and n2<20000:
        C,dep=st.pop(); n2+=1
        if min(min(r_) for r_ in C)>0: continue
        assert max(max(r_) for r_ in C)>0,'fails'
        if dep%2: hh=[dc(r_) for r_ in C]; st+=[([q[0] for q in hh],dep+1),([q[1] for q in hh],dep+1)]
        else: hh=[dc(list(col)) for col in zip(*C)]; st+=[([list(r_) for r_ in zip(*[q[0] for q in hh])],dep+1),([list(r_) for r_ in zip(*[q[1] for q in hh])],dep+1)]
    OK=ok0 and ok1 and not st and low>0; print('FBAR',REGION,'K0^2',K2,'N',NN,'t<=10/9',ok0,'[10/9,t1]',ok1,n1,'boxes; [t1,10/3]',not st,n2,'boxes; G>0',low>0)
    return OK

def nq(key): return 1 if key[0]=='K' and key[2]=='d' else 3
STAT_KEYS=set()
def orders():
    for o in itertools.permutations(range(4)):
        if REGION!='P' and o.index(2)>o.index(3): continue          # x2 <-> x3 (for N one of the six permutations)
        if REGION=='N' and not o.index(1)<o.index(2)<o.index(3): continue
        yield o
def starts():
    """[(ordering, [starting boxes])] of this part. A box is (lower corner, depth); depth d means cut d times, along the axes 0,1,2,0,..."""
    if ARG.near:
        z=[float(q) for q in ARG.near.split(',')]; o=tuple(sorted(range(4),key=lambda q:(-z[q],q))); assert min(z)>0 and o in set(orders()),'the point must lie in one of the orderings that are used'
        return [(o,[((0.,0.,0.),0)])],[z[o[1]]/z[o[0]],z[o[2]]/z[o[1]],z[o[3]]/z[o[2]]]
    B=[(0.,0.,0.)]
    for d in range(ARG.cut): B=[tuple(q+(b*2.0**-(d//3+1) if a==d%3 else 0.) for a,q in enumerate(lo)) for lo in B for b in (0,1)]
    al=[(o,lo) for o in orders() for lo in B][PA::PB]; return [(o,[(lo,ARG.cut) for p,lo in al if p==o]) for o in orders() if any(p==o for p,_ in al)],None
def main():
    t0=time.time(); tp=t0; TR={}; bx=op=0; todo_,NEAR=starts()
    for order,first in todo_:
        mx=next(q for q in order if q>0)-1 if REGION=='P' else 0
        if mx not in TR:
            TR[mx]=Region(mx); STAT_KEYS.update(k for k,_ in STAT); print('built',REGION,mx,len(TR[mx].fix),'fixed conditions, max degree',max(sum(next(iter(p.c))) for p in STAT.values() if p.c),'%.1fs'%(time.time()-t0),flush=True)
        g=TR[mx]
        if MODE=='info': continue
        if MODE=='sample':
            G=np.random.default_rng(7+sum(q*10**m for m,q in enumerate(order))); mn=(9.,None); neg=0; K=ARG.points
            for _ in range(K):
                rr=np.minimum(1,10**(-G.random(3)*G.choice([.3,1,3,6],size=3))); z=np.ones(4); z[order[1]]=rr[0]; z[order[2]]=rr[0]*rr[1]; z[order[3]]=rr[0]*rr[1]*rr[2]; m=choose(g,[[Dc(float(q)) for q in z]])[0]; neg+=m<0
                if m<mn[0]: mn=(m,z.round(6).tolist())
            def val(T):          # sign of the fixed conditions at random points, relative size
                if T[0]=='leaf': p=STAT[T[1]]; return min((sum(c*float(np.prod(Z**np.array(k,float))) for k,c in p.c.items())/sum(abs(c)*float(np.prod(Z**np.array(k,float))) for k,c in p.c.items())) for Z in [z]) if p.c else 0.
                q=[val(c) for c in T[1]]; return min(q) if T[0]=='and' else max(q)
            w=min(val(T) for T in g.fix); op+=neg; bx+=K; print('SAMPLE',REGION,order,'points',K,'points without a choice',neg,'smallest margin (log) %.4f'%mn[0],'at',mn[1],'; fixed conditions at one point %.1e'%w,flush=True); continue
        roots={}
        def restrict(idq,lo,dep):
            if idq not in roots: roots[idq]=tensor(g.get(*idq),order)
            q=roots[idq]
            for d in range(dep):
                if q is None: break
                ax=d%3; w=2.0**-(d//3+1); q=split(q,ax)[1 if (lo[ax]/w)%2>=1 else 0]
            return q
        st=[(lo,dep,list(range(len(g.fix))),{},frozenset()) for lo,dep in reversed(first)]; nb=no=0; dm=0
        while st:
            if time.time()-tp>60: tp=time.time(); print('  progress',REGION,order,'boxes',nb,'waiting',len(st),'open',no,'conditions built',len(g.poly),'%.0fs'%(tp-t0),flush=True)
            lo,dep,todo,have,true=st.pop(); nb+=1; dm=max(dm,dep); true=set(true); use=set()
            def status(idq):      # True, False (negative on the whole box) or None
                if idq in true: return True
                if idq not in have: have[idq]=restrict(idq,lo,dep)
                q=have[idq]
                if q is None or bool((q[0]>=q[1]).all()): true.add(idq); have.pop(idq); return True
                use.add(idq); return False if bool((q[0]<-q[1]).all()) else None
            def ev(T):
                if T[0]=='leaf': return status(T[1])
                un=False
                for c in T[1]:
                    q=ev(c)
                    if q is (T[0]=='or'): return q
                    un|=q is None
                return None if un else (T[0]=='and')
            left=[]; bad=False
            for t in todo:
                q=ev(g.fix[t])
                if q is not True: left.append(t); bad|=q is False
            wd=[2.0**-((dep+2-a)//3) for a in range(3)]; cen=[Dc(lo[a]+.5*wd[a]) for a in range(3)]; zero=[a for a in range(3) if lo[a]==0]
            def at(r):
                z=[Dc(1)]*4; z[order[1]]=r[0]; z[order[2]]=r[0]*r[1]; z[order[3]]=r[0]*r[1]*r[2]; return z
            def missing(keys):
                m=[]
                for k in keys:
                    if any([status((k,q)) is not True for q in range(nq(k))]): m.append(k)
                    if len(m)>3: break
                return m
            mg,keys=choose(g,[at(cen)]); miss=missing(keys)
            if miss and zero and dep>=6 and not bad:      # the box touches a face r_a = 0: constants that are good at the centre and very near to the faces, too
                pts=[at([cen[a]*Dc(2)**-30 if a in sub else cen[a] for a in range(3)]) for m in range(len(zero)+1) for sub in itertools.combinations(zero,m)]; mg,keys=choose(g,pts); miss=missing(keys)
            if not left and not miss: continue
            if bad or dep>=ARG.depth:
                no+=1
                if no<=8: print('FALSE' if bad else 'OPEN',REGION,order,lo,'depth',dep,'margin %.3f'%mg,[STAT_NAME(g.fix[t]) for t in left][:3],[str(k[:4]) for k in miss][:3],flush=True)
                if no>=ARG.stop: break
                continue
            ax=dep%3; ha={q:have[q] for q in use}; sp={q:split(t,ax) for q,t in ha.items()}; hi=list(lo); hi[ax]+=2.0**-(dep//3+1); tr=frozenset(true)
            new=[(tuple(hi),dep+1,left,{q:t[1] for q,t in sp.items()},tr),(lo,dep+1,left,{q:t[0] for q,t in sp.items()},tr)]
            st+=new if NEAR is None else [new[0 if NEAR[ax]>=hi[ax] else 1]]
        bx+=nb; op+=no; print('RESULT',REGION,'order',order,'boxes',nb,'open',no,'deepest',dm,'time %.1f'%(time.time()-t0),flush=True)
    return bx,op
def STAT_NAME(T): return T[1][0] if T[0]=='leaf' else STAT_NAME(T[1][0])
if __name__=='__main__':
    if MODE=='fbar': ok=fbar(); finish(ok,'scalar inequality for %d pairs: %s'%(len(TABLE),'PROVED' if ok else 'NOT PROVED'))
    class TimeUp(Exception): pass
    def stop(*a): raise TimeUp
    if TL<1e8: signal.signal(signal.SIGALRM,stop); signal.setitimer(signal.ITIMER_REAL,TL)
    try: bx,op=main()
    except TimeUp: print('LAST first',REGION,MODE,'part',ARG.part,'cut',ARG.cut,'time limit, no result: NOT PROVED ALL=False',flush=True); sys.exit(1)      # never counted as an expected failure
    if MODE=='prove': finish(op==0,'boxes %d open %d %s'%(bx,op,'NOT PROVED' if op else 'closed, only around one point' if ARG.near else 'PROVED'))
    finish(op==0,'%d points or boxes, %d without a choice; decides nothing'%(bx,op))
