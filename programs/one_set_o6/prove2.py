"""Second program for the theorem on one set of O6-planes. Its formulas and its arithmetic were written separately from prove1.py; the loop over the boxes and the command line follow the same plan. Needs python-flint, and numpy only as a container of Python integers.
 Same regions, same conditions, same formula for rho, for the numbers k_i of (C) and for the matrices T_a of (H). Different in the rest:
 the matrices of (L2), (K), (kap), (half) are built from b = N P, the products of two entries of b and the weights c_i, by inserting unit vectors into the trilinear form E1
 (prove1.py uses the letters nu, h of the paper); rational functions with gcd and factorisation; no floating point number enters a decision;
 EXACT Bernstein coefficients (Python integers, no error bound). The list of pairs (K0,N) is the same, the list of lambda_i is another one.
usage: python prove2.py REGION MODE [--part A/B] [--cut D] [--seconds S] [--control C] [--stop N] [--near z0,z1,z2,z3] [--expect-fail]     REGION: P M1 M2 N
 MODE       prove | fbar (the scalar inequality for all pairs of both programs, by interval bounds) | match (exact comparison of the matrices with the formulas of the paper at random points)
 --part, --cut, --near, --stop, --seconds, --expect-fail: as in prove1.py.
 --control  1: K0^2 times 0.7 ; 2: one sign in E1 changed (the product b_kk b_ii no longer cancels: must stop with NOT PROVED).
Exit code 0 if and only if PROVED (with --expect-fail: NOT PROVED). Last line: LAST ... ALL=True or ALL=False.
The matrices T_a are tested by their three leading minors >= 0. This is enough: the set where one of them vanishes contains no open set, so T_a > 0 on a dense set."""
import sys,time,itertools,math,argparse,signal,random
from fractions import Fraction as Fr
import numpy as np
ap=argparse.ArgumentParser(); ap.add_argument('region',choices=['P','M1','M2','N']); ap.add_argument('mode',choices=['prove','fbar','match']); ap.add_argument('--part',default='0/1'); ap.add_argument('--seconds',type=float,default=0)
ap.add_argument('--control',type=int,default=0); ap.add_argument('--stop',type=int,default=10**9); ap.add_argument('--expect-fail',action='store_true'); ap.add_argument('--depth',type=int,default=60)
ap.add_argument('--cut',type=int,default=0); ap.add_argument('--near',default=''); ARG=ap.parse_args(); REG=ARG.region; CONTROL=ARG.control
def finish(ok,text):
    g=(not ok) if ARG.expect_fail else ok; print('LAST second',REG,ARG.mode,'part',ARG.part,'cut',ARG.cut,'control',CONTROL,'near '+ARG.near if ARG.near else '',text,'(a failure is expected)' if ARG.expect_fail else '','ALL=%s'%g,flush=True); sys.exit(0 if g else 1)
# ---------- rational functions in z0..z3
from flint import fmpz_mpoly_ctx,Ordering
CTX=fmpz_mpoly_ctx.get(('z0','z1','z2','z3'),Ordering.lex); Z=CTX.gens(); P1=CTX.from_dict({(0,0,0,0):1}); P0=CTX.from_dict({})
class Q:
    __slots__='n','d'
    def __init__(s,n,d=None):
        if d is None: d=P1
        elif n==P0: d=P1
        else:
            g=n.gcd(d); n=n//g; d=d//g
        s.n=n; s.d=d
    @staticmethod
    def of(o):
        if isinstance(o,Q): return o
        o=Fr(o); return Q(P1*o.numerator,P1*o.denominator)
    def __add__(s,o): o=Q.of(o); return Q(s.n*o.d+o.n*s.d,s.d*o.d)
    __radd__=__add__
    def __neg__(s): return Q(-s.n,s.d)
    def __sub__(s,o): return s+(-Q.of(o))
    def __rsub__(s,o): return Q.of(o)-s
    def __mul__(s,o): o=Q.of(o); return Q(s.n*o.n,s.d*o.d)
    __rmul__=__mul__
    def __truediv__(s,o): o=Q.of(o); return Q(s.n*o.d,s.d*o.n)
    def __rtruediv__(s,o): return Q.of(o)/s
    def at(s,z): return Fr(int(s.n(*z)),int(s.d(*z)))
# ---------- letters; x_i = 1/w_i
EPS=-1 if REG=='N' else 1; z0,z1,z2,z3=Z
if REG=='P': U,X=z0,[z1,z2,z3]
if REG=='N': U,X=z0+z1+z2+z3,[z1,z2,z3]
if REG=='M1': U=2*z0+z1; X=[-(U+z2+z3+z0),z2,z3]
if REG=='M2': U=2*z1; X=[-(U+z2+z3+z0+z1),z2,z3]
def letters(z=None):     # rational functions, or exact numbers at an integer point
    if z is None: return [Q(a,U) for a in X]
    u=int(U(*z)); return [Fr(int(a(*z)),u) for a in X]
def rho_e(x,mx):
    S=x[0]+x[1]+x[2]; e=S/(1+EPS*S)
    if REG in ('N','M1'): return e*Fr(2,3),e
    if REG=='P': s=S-x[mx]; return e*(1-1/(3+s+11*s/(s+Fr(9,4)))),e
    s=x[1]+x[2]; w=-1-S; return e*(1-(w*w+w+4*s*w*w/(2*w+s))/((1+w)*((s+w)*(1+s)+2*w)+11*s*w*w/(s+Fr(9,4)))),e
MUA=Fr(58,10); T1=Fr(16547,10000)
NODE={'a':(lambda r,e:(Fr(1),r*Fr(4,3)),lambda N:1/MUA)}      # t < 10/9: form (B-2 eps F)+(4/3)rho F, factor n=1/5.8
for nm,t,f in (('b',Fr(10,9),Fr(45,100)),('c',T1,Fr(1)),('d',Fr(10,3),Fr(1))): NODE[nm]=((lambda r,e,t=t:(10-3*t,2*t*e+(10+t)*r)),(lambda N,f=f:N*f))
def inv2(M): d=M[0]*M[1]-M[2]*M[2]; return [M[1]/d,M[0]/d,-M[2]/d]
class System:
    """All matrices, from b = N P with P_ij = eps, P_ii = p_i = w_i+eps (the letters u_i are scaled away)."""
    def __init__(g,x,mx,rows):
        W=[1/a for a in x]; ep=EPS; p=[w+ep for w in W]; g.p=p; g.rho,g.e=rho_e(x,mx); g.A=[];g.Qi=[];g.F={};g.XB={};g.S={}
        for a in range(3):
            c,d=(a+1)%3,(a+2)%3; g.A.append([(W[a]+W[c])*p[c],(W[a]+W[d])*p[d],W[a]*ep]); g.Qi.append(inv2([p[c]-1/p[a],p[d]-1/p[a],ep-1/p[a]]))     # |b_a|^2 = b_aa^2/p_a + n (P2 - 1 1^T/p_a) n
        def row(a,var):    # row a of b for one unit variable: 0 = b_aa, 1 = n_(a,a+1), 2 = n_(a,a+2)
            c,d=(a+1)%3,(a+2)%3; n1,n2=int(var==1),int(var==2); l=(int(var==0)-ep*(n1+n2))/p[a]; b=[0,0,0]; b[a]=int(var==0); b[c]=ep*l+p[c]*n1+ep*n2; b[d]=ep*l+p[d]*n2+ep*n1; return b
        sg=-ep if CONTROL==2 else ep
        for r in rows:
            k,i=(r+1)%3,(r+2)%3; z1_,z2_=p[r]*p[i]-1,p[r]*p[k]-1; g.F[r]=[z1_,z2_,ep*W[r]]      # coordinates (Y_ri, Y_rk)
            if ep==1: g.XB[r]=[(W[r]+W[k])*p[r]*p[i]-W[k]+W[i]-2*z1_,(W[r]+W[i])*p[r]*p[k]-W[i]+W[k]-2*z2_,W[r]*p[r]-2*W[r]]
            else: g.XB[r]=[W[r]*W[r]*(W[i]-1)+(W[k]+1)*z1_,W[r]*W[r]*(W[k]-1)+(W[i]+1)*z2_,-(W[r]*W[r]+W[r])]
            T=[[[0]*3 for _ in range(3)] for _ in range(2)]; bk=[row(k,q) for q in range(3)]; bi=[row(i,q) for q in range(3)]
            for a in range(3):
                for b in range(3):
                    f,h=bk[a],bi[b]; T[0][a][b]=W[i]*f[i]*h[r]+sg*(f[i]*h[r]-f[r]*h[i]); T[1][a][b]=-(W[k]*h[k]*f[r]+sg*(f[r]*h[k]-f[k]*h[r]))
            g.S[r]=T
    def dec(g,r):    # no product b_kk b_ii
        return all((t.n==P0 if isinstance(t,Q) else t==0) for t in (g.S[r][0][0][0],g.S[r][1][0][0]))
    def vec(g,r,side,a,b): return [g.S[r][q][a][b] if side==0 else g.S[r][q][b][a] for q in (0,1)]      # side 0: free row k (variable a), form in n_i (b)
    def pair(g,M,u,v): return u[0]*M[0]*v[0]+u[1]*M[1]*v[1]+M[2]*(u[0]*v[1]+u[1]*v[0])
    def form(g,M,r,side,al,be): return [g.pair(M,g.vec(r,side,al,a),g.vec(r,side,be,b)) for a,b in ((1,1),(2,2),(1,2))]
    def tr(g,M,r,side,I):   # trace over the off-diagonal variables of the free row with inverse metric I
        f1,f2,f3,f4=g.form(M,r,side,1,1),g.form(M,r,side,2,2),g.form(M,r,side,1,2),g.form(M,r,side,2,1); return [I[0]*f1[q]+I[1]*f2[q]+I[2]*(f3[q]+f4[q]) for q in range(3)]
    def ends(g,r,side): k,i=(r+1)%3,(r+2)%3; return (k,i) if side==0 else (i,k)       # (free row, row of the bound)
    def mL2(g,r,side): f,b=g.ends(r,side); Fi=inv2(g.F[r]); return [t*g.p[f]/g.e for t in g.form(Fi,r,side,0,0)],g.A[b]          # <= lam
    def mkap(g,r,side): f,b=g.ends(r,side); return g.tr(inv2(g.F[r]),r,side,inv2(g.A[f])),g.A[b]                                 # <= K0^2
    def mK(g,r,nm): c0,c1=NODE[nm][0](g.rho,g.e); return [c0*a+c1*b for a,b in zip(g.XB[r],g.F[r])]                               # >= n lam e F
    def mhalf(g,r,side,nm,c):
        f,b=g.ends(r,side); Mi=inv2(g.mK(r,nm)); u=g.form(Mi,r,side,0,0); v=g.tr(Mi,r,side,g.Qi[f]); return [g.p[f]*a+c*d for a,d in zip(u,v)],g.A[b]         # <= 1/n
# ---------- constants
TABLE=[(Fr(k,1000)**2 if k else Fr(5,4),Fr(n,100)) for k,n in ((800,740),(1000,824),(0,890),(1135,899),(1150,910),(1170,923),(1190,937),(1210,951),(1240,974),(1270,998),(1300,1024),(1350,1075),(1420,1161),(1500,1278),(1600,1470))]
FTABLE=TABLE
if REG=='P': TABLE=TABLE[2:3]
LAM=[Fr(q,100) for q in (100,98,96,94,92,90,88,86,84,82,80,78,75,72,69,66,63,60,56,52,48,44,40,35,30,25,20,15,10)]; HALF=REG in ('M1','N'); HR=[2,8,11,14]; PH=(Fr(1,2),Fr(0)); CK=Fr(7,10) if CONTROL==1 else Fr(1)
def eigs(M,A):
    D=A[0]*A[1]-A[2]*A[2]; t=(M[0]*A[1]+M[1]*A[0]-2*M[2]*A[2])/D/2; d=(M[0]*M[1]-M[2]*M[2])/D; h=t*t-d; t=float(t); h=math.sqrt(h) if h>0 else 0.; return t-h,t+h
lg=lambda a:math.log(max(a,1e-300))
def needs(z,mx,rows):
    """What the integer point z needs, row by row: lambda, K0^2 (two forms), the values of (K) and of (half)."""
    g=System(letters(z),mx,rows); e=float(g.e); D={}
    for r in rows:
        D[r]=(max(eigs(*g.mL2(r,s))[1] for s in (0,1)),[eigs(*g.mkap(r,s))[1]/float(CK) for s in (0,1)],{nm:eigs(g.mK(r,nm),g.F[r])[0]/e for nm in NODE},{(nm,p):max(eigs(*g.mhalf(r,s,nm,((1-p)/2)**2))[1] for s in (0,1)) for nm in NODE for p in PH} if HALF else {})
    return D
def guess(zs,mx,rows):
    """Constants with the largest margin at all integer points of the list. A guess only."""
    L=[needs(z,mx,rows) for z in zs]; D={}
    for r in rows:
        q=[a[r] for a in L]; kp=[max(a[1][s] for a in q) for s in (0,1)]; s0=int(kp[1]<kp[0]); D[r]=(max(a[0] for a in q),kp[s0],s0,{nm:min(a[2][nm] for a in q) for nm in NODE},{k:max(a[3][k] for a in q) for k in q[0][3]})
    def look(tab,half):
        best=(-1e9,None)
        for K2,N in tab:
            tot=9.; pk=[]
            for r in rows:
                lam,kp,s0,kn,H=D[r]; bl=max((min(.3 if l==1 and lam<1.0000001 else lg(float(l)/lam) if lam>0 else 9.,min(lg(kn[nm]/float(NODE[nm][1](N)*l)) for nm in NODE)),l) for l in LAM); bp=(lg(float(K2)/kp) if kp>0 else 9.,Fr(1))
                if half and bp[0]<.1:
                    for p in PH:
                        m=min(-lg(H[nm,p]*float(NODE[nm][1](N))) for nm in NODE); m=min(m,lg(float(K2/p**2)/kp) if p and kp>0 else 9.)
                        if m>bp[0]: bp=(m,p)
                tot=min(tot,bl[0],bp[0]); pk.append((r,bl[1],bp[1],s0))
            if tot>best[0]: best=(tot,(K2,N,pk))
        return best
    b=look(TABLE,False)
    if HALF and b[0]<.05: b2=look([TABLE[q] for q in HR],True); b=b2 if b2[0]>b[0] else b
    K2,N,pk=b[1]; keys=[]
    for r,l,p,s0 in pk: keys+=[('K',r,nm,NODE[nm][1](N)*l) for nm in NODE]+[('L2',r,s,l) for s in (0,1)]+([('kap',r,s0,K2/p**2)] if p else [])+([('half',r,s,nm,NODE[nm][1](N),((1-p)/2)**2) for s in (0,1) for nm in NODE] if p<1 else [])
    return b[0],keys
# ---------- signs of rational functions: a list of polynomials that must be >= 0
FACT={}
KNOWN=list(Z)+[U]        # irreducible factors seen so far
def odd(p):     # (sign, product of the factors of odd multiplicity whose coefficients have both signs). Large polynomials: only factors that were seen before are split off.
    if len(p.to_dict())<=1500: c,L=p.factor(); s=1 if int(c)>0 else -1
    else:
        L=[]; s=1
        for f in KNOWN:
            m=0
            while f.total_degree()>0 and p.gcd(f).total_degree()==f.total_degree(): p=p//f; m+=1
            if m: L.append((f,m))
        L.append((p,1))
    q=P1
    for f,m in L:
        if f.total_degree()>0 and len(f.to_dict())<200 and f not in KNOWN: KNOWN.append(f)
        cf=[int(t) for t in f.to_dict().values()]
        if m%2==0 or min(cf)>=0: continue
        if max(cf)<=0: s=-s; continue
        q=q*f
    return s,q
REF=(3,5,7,4); POLY=[]; INDEX={}
def number(f):
    k=str(f)
    if k not in INDEX: INDEX[k]=len(POLY); POLY.append(f)
    return INDEX[k]
def nonneg(q):
    q=Q.of(q)
    if q.n==P0: return []
    s1,a=odd(q.n); s2,b=odd(q.d); t=1 if int(b(*REF))>0 else -1; out=[a*(s1*s2*t)]
    if b!=P1: out.append(b*t)
    return [number(f) for f in out if min(int(v) for v in f.to_dict().values())<0]     # the others are >= 0 on the whole orthant
def psd2(M): return nonneg(M[0])+nonneg(M[1])+nonneg(M[0]*M[1]-M[2]*M[2])
class Conditions:
    def __init__(g,mx,rows):
        g.sy=System(letters(),mx,rows); g.c={}; g.rows=rows; g.x=letters(); y=g.sy; e,rho=y.e,y.rho; x=g.x; g.fix=[]; ep=EPS; W=[1/a for a in x]
        assert all(y.dec(r) for r in rows),'the product b_kk b_ii does not cancel'
        base=[]
        for r in rows: base+=psd2(y.F[r])
        for a in range(3): base+=psd2(y.A[a])+nonneg(y.p[a])
        base+=nonneg(e)+nonneg(rho)+nonneg(e-rho); g.fix.append([base]); ru=[1+ep*a for a in x]
        for q in (Fr(1),Fr(2,3)):     # condition (C)
            al=2*e-q*rho; kk=[(1+ep*(x[(a+1)%3]+x[(a+2)%3])-(x[(a+1)%3]+x[(a+2)%3])/al)/(ru[(a+1)%3]*ru[(a+2)%3]) for a in range(3)]; g.fix.append([nonneg(al)])
            for a in rows:
                b,c=(a+1)%3,(a+2)%3; g.fix.append([nonneg(kk[a])+nonneg(1-kk[a])]); su=2*(kk[b]+kk[c])-kk[a]; op=[nonneg(su),nonneg(16*kk[b]*kk[c]*(1-kk[a])-su*su)]
                for C in (12,4):
                    for u,v in ((b,c),(c,b)): op.append(nonneg(su+C*kk[u])+nonneg(16*kk[v]*(1-kk[a])-C*C*kk[u]))
                g.fix.append(op)
            st=kk[0]+kk[1]+kk[2]-2; d=4*(1-kk[0])*(1-kk[1])*(1-kk[2])-st*st; la=(1+ep*(x[0]+x[1]+x[2]))/(2*ru[0]*ru[1]*ru[2]); g.fix.append([nonneg(-st),nonneg(d),nonneg(la)+nonneg(d-la*st)])
        if REG[0]=='M':     # condition (H); minors in the order (m,l,a), prove1.py uses (a,l,m)
            for a in range(3):
                l,m=(a+1)%3,(a+2)%3; E=2*e; T={(0,0):E*y.p[a],(1,1):y.p[l]*(E+W[a]+W[l]),(2,2):y.p[m]*(E+W[a]+W[m]),(0,1):E+W[a]+W[l],(0,2):E+W[a]+W[m],(1,2):E+W[0]+W[1]+W[2]}; t=lambda u,v:T[min(u,v),max(u,v)]
                m2=t(2,2)*t(1,1)-t(1,2)*t(1,2); m3=t(0,0)*m2-t(0,1)*(t(0,1)*t(2,2)-t(1,2)*t(0,2))+t(0,2)*(t(0,1)*t(1,2)-t(1,1)*t(0,2)); g.fix.append([nonneg(t(2,2))+nonneg(m2)+nonneg(m3)])
        g.fix=[c for c in g.fix if all(c)]      # a condition with an empty option is true everywhere
    def get(g,key):
        if key not in g.c:
            y=g.sy; t=key[0]; d=lambda M,A,f:psd2([f*b-a for a,b in zip(M,A)])
            if t=='L2': g.c[key]=d(*y.mL2(key[1],key[2]),key[3])
            if t=='kap': g.c[key]=d(*y.mkap(key[1],key[2]),key[3]*CK)
            if t=='half': g.c[key]=d(*y.mhalf(key[1],key[2],key[3],key[5]),1/key[4])
            if t=='K': M=y.mK(key[1],key[2]); g.c[key]=psd2([a-key[3]*y.e*b for a,b in zip(M,y.F[key[1]])])
        return g.c[key]
# ---------- exact Bernstein coefficients
def tensor(p,o):
    D={}
    for ex,c in p.to_dict().items(): a=[int(ex[q]) for q in o]; D[a[1]+a[2]+a[3],a[2]+a[3],a[3]]=int(c)
    lo=[min(q[m] for q in D) for m in range(3)]; dg=[max(q[m] for q in D)-lo[m] for m in range(3)]; C=np.zeros([d+1 for d in dg],dtype=object); C.fill(0)
    for q,c in D.items(): C[tuple(a-b for a,b in zip(q,lo))]=c
    for ax,d in enumerate(dg):
        f=math.factorial(d); C=np.moveaxis(C,ax,0); B=np.zeros_like(C); B.fill(0)
        for i in range(d+1):
            for k in range(i+1): B[i]=B[i]+C[k]*(math.comb(i,k)*(f//math.comb(d,k)))
        C=np.moveaxis(B,0,ax)
    g=math.gcd(*[int(v) for v in C.ravel()]); return C//g
def halves(C,ax):
    V=np.moveaxis(C,ax,0); d=V.shape[0]-1; L=[None]*(d+1); Rr=[None]*(d+1); L[0]=V[0]*2**d; Rr[d]=V[d]*2**d
    for q in range(1,d+1): V=V[:-1]+V[1:]; L[q]=V[0]*2**(d-q); Rr[d-q]=V[-1]*2**(d-q)
    return np.moveaxis(np.array(L,dtype=object),0,ax),np.moveaxis(np.array(Rr,dtype=object),0,ax)
ok_=lambda C:all(v>=0 for v in C.ravel())
def run():
    A,B=map(int,ARG.part.split('/')); t0=time.time(); tp=t0; OL=[o for o in itertools.permutations(range(4)) if REG=='P' or (o.index(2)<o.index(3) and (REG!='N' or o.index(1)<o.index(2)))]; CO={}; bx=op=0; rows=[0] if REG=='P' else [0,1,2]; NEAR=None; assert 0<=A<B
    BX=[(0,0,0)]      # starting boxes: lower corner in units of 2^-(number of cuts along the axis)
    for d in range(ARG.cut): BX=[tuple(2*q+b if a==d%3 else q for a,q in enumerate(lo)) for lo in BX for b in (0,1)]
    al=[(o,lo) for o in OL for lo in BX][A::B]; first={o:[(lo,ARG.cut) for p,lo in al if p==o] for o in OL}; OL=[o for o in OL if first[o]]
    if ARG.near:
        z=[Fr(q) for q in ARG.near.split(',')]; o=tuple(sorted(range(4),key=lambda q:(-z[q],q))); assert min(z)>0 and o in OL,'the point must lie in one of the orderings that are used'
        OL=[o]; first={o:[((0,0,0),0)]}; NEAR=[z[o[1]]/z[o[0]],z[o[2]]/z[o[1]],z[o[3]]/z[o[2]]]
    for o in OL:
        mx=next(q for q in o if q)-1 if REG=='P' else 0
        if mx not in CO: CO[mx]=Conditions(mx,rows); print('built second',REG,mx,len(CO[mx].fix),'fixed conditions left %.1fs'%(time.time()-t0),flush=True)
        g=CO[mx]; root={}
        def base(f):
            if f not in root: root[f]=tensor(POLY[f],o)
            return root[f]
        st=[(lo,dep,list(range(len(g.fix))),{},frozenset()) for lo,dep in reversed(first[o])]; nb=no=dm=0
        while st:
            if time.time()-tp>60: tp=time.time(); print('  progress',REG,o,'boxes',nb,'waiting',len(st),'open',no,'polynomials',len(POLY),'%.0fs'%(tp-t0),flush=True)
            lo,dep,todo,have,true=st.pop(); nb+=1; dm=max(dm,dep); true=set(true); use=set(); cnt=[(dep+2-a)//3 for a in range(3)]      # box: lo/2^cnt, integers
            def yes(f):
                if f in true: return True
                if f not in have:
                    C=base(f)
                    for d in range(dep): ax=d%3; C=halves(C,ax)[(lo[ax]>>(cnt[ax]-1-d//3))&1]
                    have[f]=C
                if ok_(have[f]): true.add(f); have.pop(f); return True
                use.add(f); return False
            left=[t for t in todo if not any(all([yes(f) for f in op_]) for op_ in g.fix[t])]
            r=[Fr(2*lo[a]+1,2**(cnt[a]+1)) for a in range(3)]; zero=[a for a in range(3) if lo[a]==0]
            def at(r):
                v=[Fr(1),r[0],r[0]*r[1],r[0]*r[1]*r[2]]; den=math.lcm(*[a.denominator for a in v]); z=[0]*4
                for q in range(4): z[o[q]]=int(v[q]*den)
                return z
            def missing(keys):
                m=[]
                for k in keys:
                    if not all([yes(f) for f in g.get(k)]): m.append(k)
                    if len(m)>3: break
                return m
            mg,keys=guess([at(r)],mx,rows); miss=missing(keys)
            if miss and zero and dep>=6:      # the box touches a face r_a = 0: also points very near to the faces
                mg,keys=guess([at([r[a]/2**30 if a in sub else r[a] for a in range(3)]) for m in range(len(zero)+1) for sub in itertools.combinations(zero,m)],mx,rows); miss=missing(keys)
            if not left and not miss: continue
            if dep>=ARG.depth:
                no+=1
                if no<=8: print('OPEN second',REG,o,[float(Fr(lo[a],2**cnt[a])) for a in range(3)],'margin %.3f'%mg,left[:4],[str(k) for k in miss[:3]],flush=True)
                if no>=ARG.stop: break
                continue
            ax=dep%3; sp={f:halves(have[f],ax) for f in use}
            side=(1,0) if NEAR is None else (int(NEAR[ax]*2**(cnt[ax]+1)>=2*lo[ax]+1),)
            for h in side: l2=list(lo); l2[ax]=2*lo[ax]+h; st.append((tuple(l2),dep+1,left,{f:t[h] for f,t in sp.items()},frozenset(true)))
        bx+=nb; op+=no; print('RESULT second',REG,'order',o,'boxes',nb,'open',no,'deepest',dm,'time %.1f'%(time.time()-t0),flush=True)
    return bx,op
def fbar():
    """(4/3) b mu+(2/sqrt3) K0 f < 1 by interval bounds with exact fractions (prove1.py uses Bernstein coefficients). t=1+b."""
    good=True
    for K2,N in FTABLE:
        K=Fr(math.isqrt(int(K2*10**12))+1,10**6); ok=Fr(4,3)*Fr(1,9)*MUA+Fr(2,3)*K*Fr(1,9)<1; st=[(Fr(10,9),T1)]; n1=0
        lin=lambda t:1/(N*Fr(45,100))+(1/N-1/(N*Fr(45,100)))*(t-Fr(10,9))/(T1-Fr(10,9))       # 1/(factor of N), linear in t
        while st and ok and n1<50000:      # f <= b/sqrt3
            a,b=st.pop(); n1+=1; m=min(max(Fr(13,6),a),b); up=Fr(4,3)*(m-1)*(10-3*m)*lin(a)+Fr(2,3)*K*(b-1)           # (t-1)(10-3t) is largest at t=13/6
            if up>=1: st+=[(a,(a+b)/2),((a+b)/2,b)]
        ok=ok and not st; st=[(T1-1,Fr(7,3),Fr(0),Fr(3,2))]; n2=0
        while st and ok and n2<200000:     # f^2 (1+k/5) <= k(7/5-3b/5)-9k^2/5+2k^3/5
            a,b,c,d=st.pop(); n2+=1; m=min(max(Fr(7,6),a),b); G=1-Fr(4,3)*m*(7-3*m)/N
            if G<=0: ok=False; break
            l=(7-3*a)/5; k=[c,d]; f=lambda q:q*l-Fr(9,5)*q*q+Fr(2,5)*q**3; sl=lambda q:l-Fr(18,5)*q+Fr(6,5)*q*q       # upper bound for the right side: concave for k<=3/2, so tangent at c and at d
            up=min(max(f(c),f(c)+sl(c)*(d-c)),max(f(d),f(d)-sl(d)*(d-c)))
            if not G*G*(1+c/5)>Fr(4,3)*K2*max(up,0):
                if (b-a)*Fr(1)>(d-c): st+=[(a,(a+b)/2,c,d),((a+b)/2,b,c,d)]
                else: st+=[(a,b,c,(c+d)/2),(a,b,(c+d)/2,d)]
        ok=ok and not st; good&=ok; print('FBAR second K0^2',K2,'N',N,ok,n1,n2,'boxes',flush=True)
    return good
def match():
    """Exact comparison with the letters of the paper and of prove1.py: y_ri = Y_ri/x_i, m_ki = n_ki/x_i, b_ki = nu_ki+h_k. E1 and the forms must agree for random integers."""
    R=random.Random(3); good=True
    for _ in range(12):
        z=[R.randint(1,40) for _ in range(4)]; x=letters(z); g=System(x,0,[0,1,2]); ep=EPS; ru=[1+ep*a for a in x]; m=[[Fr(R.randint(-9,9)) for _ in range(3)] for _ in range(3)]; y=[[Fr(R.randint(-9,9)) for _ in range(3)] for _ in range(3)]; h=[Fr(R.randint(-9,9)) for _ in range(3)]
        nu=lambda k,i:(lambda j:((1+ep*(x[i]+x[k]))*m[k][i]+ep*x[j]*m[k][j])/ru[k])(3-i-k); E=F4=A=B2=Fr(0); E2=F42=A2=B22=Fr(0)
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3; E+=ru[i]*(y[j][i]*(nu(k,i)*nu(i,j)+h[k]*nu(i,j)+h[i]*(m[k][i]-m[k][j]))-y[k][i]*(nu(j,i)*nu(i,k)+h[j]*nu(i,k)+h[i]*(m[j][i]-m[j][k])))
            sk=lambda u,v:x[i]*(1+ep*(x[i]+x[k]))*u*u+x[j]*(1+ep*(x[j]+x[k]))*v*v+2*ep*x[i]*x[j]*u*v; F4+=sk(y[k][i],y[k][j])/x[k]; B2+=ru[k]/x[k]*h[k]**2+sk(m[k][i],m[k][j])/ru[k]
            A+=((x[i]+x[k])*ru[i]*m[k][i]**2+(x[j]+x[k])*ru[j]*m[k][j]**2+2*ep*x[i]*x[j]*m[k][i]*m[k][j])/x[k]
        va=lambda a:[ep*g.p[a]*h[a],x[(a+1)%3]*m[a][(a+1)%3],x[(a+2)%3]*m[a][(a+2)%3]]      # b_aa, n_(a,a+1), n_(a,a+2)
        for r in range(3):
            k,i=(r+1)%3,(r+2)%3; Y=[x[i]*y[r][i],x[k]*y[r][k]]; E2+=sum(Y[q]*g.S[r][q][a][b]*va(k)[a]*va(i)[b] for q in (0,1) for a in range(3) for b in range(3)); Fq=g.F[r]; F42+=Fq[0]*Y[0]**2+Fq[1]*Y[1]**2+2*Fq[2]*Y[0]*Y[1]
            v=va(r); a=g.A[r]; A2+=a[0]*v[1]**2+a[1]*v[2]**2+2*a[2]*v[1]*v[2]; q=inv2(g.Qi[r]); B22+=v[0]**2/g.p[r]+q[0]*v[1]**2+q[1]*v[2]**2+2*q[2]*v[1]*v[2]
        for r in range(3):     # the form B-2 eps F in both letters
            k,i=(r+1)%3,(r+2)%3; u,w=y[r][k],y[r][i]; vv=lambda a:1+ep*(x[(a+1)%3]+x[(a+2)%3]); X_=g.XB[r]; Y=[x[i]*w,x[k]*u]; Fq=g.F[r]
            b1=ru[r]*ru[k]*x[k]/x[r]**2+x[k]+vv(i)*x[k]/x[i]/x[r]; b2=ru[r]*ru[i]*x[i]/x[r]**2+x[i]+vv(k)*x[i]/x[k]/x[r]; b3=ep*ru[r]*x[k]*x[i]/x[r]**2
            good&=b1*u*u+b2*w*w+2*b3*u*w-2*ep*(Fq[0]*Y[0]**2+Fq[1]*Y[1]**2+2*Fq[2]*Y[0]*Y[1])==X_[0]*Y[0]**2+X_[1]*Y[1]**2+2*X_[2]*Y[0]*Y[1]
        good&=(E==E2)and(F4==F42)and(A==A2)and(B2==B22)and all(g.dec(r) for r in range(3))
    return good
if __name__=='__main__':
    class TimeUp(Exception): pass
    def stop(*a): raise TimeUp
    if ARG.seconds: signal.signal(signal.SIGALRM,stop); signal.setitimer(signal.ITIMER_REAL,ARG.seconds)
    try:
        if ARG.mode=='fbar': ok=fbar(); finish(ok,'scalar inequality '+('PROVED' if ok else 'NOT PROVED'))
        if ARG.mode=='match': ok=match(); finish(ok,'exact comparison with the letters of the paper: '+str(ok))
        try: bx,op=run()
        except AssertionError as err: finish(False,'%s NOT PROVED'%err)
    except TimeUp: print('LAST second',REG,ARG.mode,'part',ARG.part,'cut',ARG.cut,'time limit, no result: NOT PROVED ALL=False',flush=True); sys.exit(1)      # never counted as an expected failure
    finish(op==0,'boxes %d open %d %s'%(bx,op,'NOT PROVED' if op else 'closed, only around one point' if ARG.near else 'PROVED'))
