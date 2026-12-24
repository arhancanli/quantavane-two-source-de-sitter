"""Second, separate checker of the stored certificates.  Imports the standard library and python-flint (ball arithmetic of Arb, exact rationals) only; no code and no table of the other programs is used.
Statement checked: at every X = 2x of the box (E: of the box cut with the chamber) there is no critical point with V > 0; S: any signature of Y, E: signatures (5,1) and (4,2).
Chamber: X1 >= X2 >= X3 >= |X4|, X1 >= X2+X3+X4.  Boxes are exact: key (k1,i1,...,k4,i4) = product of the intervals [i,i+1]/2^(k+1).
 V        typed from CLAIM_M.md, section 0, as a quadratic form in the 21 entries of Y whose coefficients are Laurent polynomials in u_r = e^{X_r}.
 S and G  the remainder is a quadratic form with such coefficients.  On a box it is a polynomial in t in [0,1]^4 (u_r = e^{lo}+(e^{hi}-e^{lo})t_r), and the form is > 0 if all matrices of its Bernstein coefficients are > 0
          (Sylvester / LDL^T in ball arithmetic); if not, the box is halved.
 E        the scalar conditions of CLAIM_COVER.md, section 4, written out again; each one is bounded below on small boxes by its value at the centre and its gradient on the box (forward derivatives in ball arithmetic).
 O, M, L, R   comparisons of exact rationals; Theorem L in ball arithmetic.
usage: check5.py certs DIR OUTFILE SECONDS   every S and E record of DIR/*.jsonl ; the keys of the valid ones are written to OUTFILE ; exit 0 only if all are valid
       check5.py cover XMAX RAY DIR VDIR     the records of DIR/**/closed_*.jsonl and the valid keys of VDIR/**/valid_*.jsonl : do the boxes fill the chamber part X1 <= XMAX (without the zone RAY) ? exit 0 only if yes
       check5.py test"""
import sys, json, glob, time, itertools, random
from math import comb
from flint import arb, arb_mat, fmpq, ctx
T0=time.time(); ctx.prec=128; IN=((1,2),(0,2),(0,1)); Q0=fmpq(0)
def rat(x): return fmpq(*float(x).as_integer_ratio())            # a stored decimal is an exact binary number
def box_of(key): return [fmpq(key[2*r+1],2**(key[2*r]+1)) for r in range(4)],[fmpq(key[2*r+1]+1,2**(key[2*r]+1)) for r in range(4)]
# ---------- coordinates of Y: axes 0,1,2 = planes 2,3,4 ; 3,4,5 = their partners.  y_s = p_s+m_s, y'_s = p_s-m_s, z_s ; a_u = al+be, b_u = al-be ; d_u = de+ep, e_u = de-ep
def ent(a,b):
    a,b=min(a,b),max(a,b)
    if b<3 or a>=3:
        g=1 if b<3 else -1; a%=3; b%=3; return [(a,1),(a+3,g)] if a==b else [(12-a-b,1),(15-a-b,g)]        # u = 3-a-b : al = 9+u, be = 12+u
    b-=3; return [(6+a,1)] if a==b else [(18-a-b,1),(21-a-b,1 if a<b else -1)]                              # de = 15+u, ep = 18+u
BLK=[(0,1,2),(3,4,5),(6,7,8)]+[(i,) for i in range(9,21)]
def pl(c): return (c%3,c%3) if c<9 else IN[c%3]                    # the two planes of a coordinate
def upoly(fac):
    """product of factors 'c0','s2',.. (cosh, sinh of X1.. as index 0..3) as {exponents of e^X: rational}"""
    P={(0,0,0,0):fmpq(1)}
    for f in fac:
        r=int(f[1]); g=1 if f[0]=='c' else -1; N={}
        for k,v in P.items():
            for d,h in ((1,1),(-1,g)): l=k[:r]+(k[r]+d,)+k[r+1:]; N[l]=N.get(l,Q0)+v*h/2
        P=N
    return P
def V_terms():
    """(coefficient, factors, entry of Y, entry of Y): V = c1(F(A)+F(A'))+s1 L+s1^2 R+W0"""
    T=[]; add=lambda k,f,x,y:T.append((k,f.split(),x,y))
    for s in range(3):
        add(1,'c0 c1 c2 c3',(s,s),(s,s)); add(1,'c0 c1 c2 c3',(s+3,s+3),(s+3,s+3)); add(-2,'s0 s1 s2 s3',(s,s),(s+3,s+3)); add(-2,'',(s,s),(s+3,s+3)); z=(s,s+3); add(4,'',z,z)
        for r in range(4): add(1,'s%d s%d'%(r,r),z,z)
    for u in range(3):
        i,j=IN[u]; U,I,J=u+1,i+1,j+1; a,b,d,e=(i,j),(i+3,j+3),(i,j+3),(j,i+3); zi,zj=(i,i+3),(j,j+3)
        for x,yi,yj in ((a,(i,i),(j,j)),(b,(i+3,i+3),(j+3,j+3))):
            add(4,'c0 c%d'%U,x,x); add(1,'c0 c%d s%d s%d'%(U,I,I),x,x); add(1,'c0 c%d s%d s%d'%(U,J,J),x,x); add(-2,'c0 c%d'%U,yi,yj)
        for K in (I,J): add(-2,'s0 s%d s%d s%d'%(U,K,K),a,b)
        add(-4,'s0 s%d'%U,zi,zj); add(4,'s0 s%d'%U,d,e); add(-4,'s%d s%d'%(I,J),zi,zj); add(4,'s%d s%d'%(I,J),a,b)
        for x in (d,e): add(4,'c%d c%d'%(I,J),x,x); add(1,'c%d c%d s%d s%d'%(I,J,U,U),x,x); add(1,'c%d c%d s0 s0'%(I,J),x,x)
        add(-2,'s%d s%d s0 s0'%(I,J),d,e); add(-2,'s%d s%d s%d s%d'%(I,J,U,U),d,e)
        add(-2,'c%d c%d'%(I,J),(i,i),(j+3,j+3)); add(-2,'c%d c%d'%(I,J),(j,j),(i+3,i+3))
    return T
def gram():
    G={}
    for k,f,x,y in V_terms():
        P=upoly(f)
        for a,g in ent(*x):
            for b,h in ent(*y):
                for key in ((a,b),(b,a)):
                    D=G.setdefault(key,{})
                    for n,v in P.items(): D[n]=D.get(n,Q0)+v*(k*g*h)/2
    G={k:{n:v for n,v in D.items() if v!=0} for k,D in G.items()}; ok={(a,b) for B in BLK for a in B for b in B}
    assert all(k in ok for k,D in G.items() if D); return G
GR=gram(); EN=[(a,b) for B in BLK for a in B for b in B if a<=b]; NE=len(EN); EI={}                       # 30 entries
for n,(a,b) in enumerate(EN): EI[a,b]=EI[b,a]=n
def kap(e,s): return sum(fmpq(1,4) for c in e for p in pl(c) if p==s)     # (omega_a+omega_b)/2 = sum_s kap(e,s) w_s , omega = mean of the two w
def pmul(P,fac):
    N={}
    for k,v in P.items():
        for l,w in fac.items(): n=tuple(x+y for x,y in zip(k,l)); N[n]=N.get(n,Q0)+v*w
    return N
def dif(P,r): return {k:v*k[r] for k,v in P.items()}
class Table:
    """rows of polynomials (one polynomial for each entry of EN), exponents shifted to 0..2K_r"""
    def __init__(S,rows,K):
        S.K=K; S.n=len(rows); S.d=[2*k+1 for k in K]; S.N=S.d[0]*S.d[1]*S.d[2]*S.d[3]; S.w=len(rows[0]); L=[Q0]*(S.n*S.N*S.w)
        for i,R in enumerate(rows):
            for j,P in enumerate(R):
                for k,v in P.items():
                    m=0
                    for r in range(4): assert abs(k[r])<=K[r]; m=m*S.d[r]+k[r]+K[r]
                    L[(i*S.N+m)*S.w+j]=v
        S.M=arb_mat(S.n,S.N*S.w,[arb(v) for v in L])
    def bern(S,F,lo,hi):
        """F: matrix rows x (N*w).  Bernstein coefficients on the box of the first row: list over the w entries of lists of N balls"""
        T=F.entries(); size=len(T)
        for r in range(4):
            d=S.d[r]; n=d-1; A,B=arb(lo[r]).exp(),arb(hi[r]).exp(); W=B-A; pA=[arb(1)]; pW=[arb(1)]
            for _ in range(n): pA.append(pA[-1]*A); pW.append(pW[-1]*W)
            M=arb_mat(d,d,[sum((pA[k-i]*pW[i]*fmpq(comb(j,i)*comb(k,i),comb(n,i)) for i in range(min(j,k)+1)),arb(0)) for j in range(d) for k in range(d)]); T=(M*arb_mat(d,size//d,T)).transpose().entries()
        return [T[e*S.N:(e+1)*S.N] for e in range(S.w)]
VE=[GR[k] for k in EN]; DV=[[dif(P,r) for P in VE] for r in range(4)]; WV=[[{k:v*kap(e,s) for k,v in P.items()} for e,P in zip(EN,VE)] for s in range(3)]
PLN=Table(DV+WV+[VE,[{(0,0,0,0):fmpq(1)}]*NE],(2,2,2,2))
def coth_table():
    f=lambda s:upoly(s.split()); ss=f('s0 s1'); R=[[pmul(P,f('c0 s1')) for P in DV[0]],[pmul(P,f('s0 c1')) for P in DV[1]]]+[[pmul(P,ss) for P in D] for D in DV]+[[pmul(P,ss) for P in D] for D in WV]; return Table(R,(3,3,2,2))
CTH=[None]
def posdef(M,n):
    """M[i][j], i <= j, of balls: True only if the matrix is certainly > 0 (pivots of LDL^T)"""
    if n==1: return bool(M[0][0]>0)
    M=[list(r) for r in M]
    for k in range(n):
        p=M[k][k]
        if not p>0: return False
        for i in range(k+1,n):
            f=M[k][i]/p
            for j in range(i,n): M[i][j]=M[i][j]-f*M[k][j]
    return True
def halves(lo,hi,r): m=(lo[r]+hi[r])/2; a,b=list(hi),list(lo); a[r]=b[r]=m; return [(lo,a),(b,hi)]
def widest(lo,hi): return max(range(4),key=lambda r:hi[r]-lo[r])
def pieces(lo,hi,test,cap):
    """halve until `test` holds on every piece; returns the number of pieces, 0 if there are more than cap"""
    st=[(lo,hi)]; n=0
    while st:
        b=st.pop(); n+=1
        if n>cap: return 0
        if not test(*b): st+=halves(*b,widest(*b))
    return n
def check_S(rec,lo,hi,cap=300):
    p=[rat(v) for v in rec['p']]; co=rec['mode']=='coth'; m=6 if co else 4
    if len(p)!=m+3 or not p[m]+p[m+1]+p[m+2]>0 or (co and not (lo[0]>0 and lo[1]>0)): return 0     # coth: the form is multiplied by sinh X1 sinh X2 > 0
    if co and CTH[0] is None: CTH[0]=coth_table()
    T=CTH[0] if co else PLN; F=arb_mat(1,T.n,[arb(v) for v in p[:m]]+[-arb(v) for v in p[m:]]+[arb(0)]*(T.n-m-3))*T.M
    def test(l,h):
        C=T.bern(F,l,h)
        for B in reversed(BLK):
            n=len(B); L=[[C[EI[B[i],B[j]]] if i<=j else None for j in range(n)] for i in range(n)]
            for t in range(T.N):
                if not posdef([[L[i][j][t] if i<=j else None for j in range(n)] for i in range(n)],n): return False
        return True
    return pieces(lo,hi,test,cap)
# ---------- G: Y = P-N, P,N >= 0, PN = 0, rank N = q.  sum m_r dV/dX_r(Y,Y) + Q(Y,xi Y+Y xi) - a Q(Y,P) + b Q(Y,N) = 4 lam (sum xi) - lam((6-q)a+q b) at a critical point (V = 6 lam); it must be >= W-terms >= 0
def names():
    """vectors behind the blocks of W0, W2 (Lambda^2), W1 (R6 x R6) and W3 (symmetric matrices; second item: common factor of the products)"""
    L={'U':[[((s,s+3),1)] for s in range(3)]}; T={}; A={'z':([[((s,s+3),1),((s+3,s),1)] for s in range(3)],fmpq(1))}
    for g,l in ((1,'+'),(-1,'-')):
        T['E'+l]=[[((s,s),1),((s+3,s+3),g)] for s in range(3)]; T['G'+l]=[[((s,s+3),1),((s+3,s),g)] for s in range(3)]; A['p'+l]=([[((s,s),1),((s+3,s+3),g)] for s in range(3)],fmpq(1,2))
        for u in range(3):
            i,j=IN[u]; k,m=i+3,j+3; n=l+str(u+1); L['w'+n]=[[((i,j),1),((k,m),g)]]; L['y'+n]=[[((i,m),1),((k,j),-g)]]; T['x'+n]=[[((i,j),1),((k,m),g)],[((j,i),1),((m,k),g)]]; T['q'+n]=[[((i,m),1),((k,j),-g)],[((m,i),1),((j,k),-g)]]
            sy=lambda x,y,c:[((x,y),c),((y,x),c)]; A['a'+n]=([sy(i,j,1)+sy(k,m,g)],fmpq(1,2)); A['d'+n]=([sy(i,m,1)+sy(j,k,g)],fmpq(1,2))
    return L,T,A
LN,TN,AN=names()
def addq(G,c,x,y,ox,oy):      # c * X_x * Y_y ; ox, oy = 0 for P, 21 for N ; symmetric
    for a,g in ent(*x):
        for b,h in ent(*y): k=(a+ox,b+oy); v=c*g*h/2; G[k]=G.get(k,0)+v; k=k[::-1]; G[k]=G.get(k,0)+v
def wterms():
    """for every number of W0..W3, th: the quadratic form in (P,N) which it multiplies"""
    R={}
    for w,o in ((0,0),(2,21)):
        for n,v in LN.items():
            for i in range(len(v)):
                for j in range(len(v)):
                    G=R.setdefault((w,n,i,j),{})
                    for (a,b),g in v[i]:
                        for (c,d),h in v[j]: addq(G,fmpq(g*h),(a,c),(b,d),o,o); addq(G,fmpq(-g*h),(a,d),(b,c),o,o)
    for n,v in TN.items():
        for i in range(len(v)):
            for j in range(len(v)):
                G=R.setdefault((1,n,i,j),{})
                for (a,b),g in v[i]:
                    for (c,d),h in v[j]: addq(G,fmpq(g*h),(a,c),(b,d),0,21)
    for n,(v,f) in AN.items():
        for i in range(len(v)):
            for j in range(len(v)):
                G=R.setdefault((3,n,i,j),{})
                for (a,b),g in v[i]:
                    for (c,d),h in v[j]: addq(G,f*(2*g*h),(b,c),(d,a),21,21); addq(G,f*(-g*h),(a,b),(c,d),21,21)     # 2 tr(aNa'N) - tr(aN)tr(a'N)
    for s in range(3):
        G=R.setdefault((4,'th',s,0),{})
        for a in (s,s+3):
            for b in range(6): addq(G,fmpq(1),(a,b),(b,a),0,21)
    return R
WT=[None]
def check_G(rec,q,lo,hi,cap=200):
    if WT[0] is None: WT[0]=wterms()
    m=[rat(v) for v in rec['m']]; a,b=rat(rec['a']),rat(rec['b']); xi=[rat(v) for v in rec['xi']]
    if not (6-q)*a+q*b-4*sum(xi,Q0)>0: return 0
    C={}
    for w,D in enumerate(rec['W']+[{'th':[[v] for v in rec['th']]}]):
        for n,M in D.items():
            M=[[rat(v) for v in r] for r in M]
            if w<4:
                if any(M[i][j]!=M[j][i] for i in range(len(M)) for j in range(len(M))) or len(M)!=len((LN,TN,LN,{k:v[0] for k,v in AN.items()})[w][n]): return 0
                if not (w==2 and q==1) and not posdef([[arb(v) for v in r] for r in M],len(M)): return 0                 # rank N = 1: all minors of N vanish, any sign
                if w==3 and q>2: return 0
            for i,r in enumerate(M):
                for j,v in enumerate(r):
                    for k,c in WT[0][w,n,i,j].items(): C[k]=C.get(k,Q0)+c*v
    bl=[tuple(B)+tuple(c+21 for c in B) for B in BLK]; ok={(x,y) for B in bl for x in B for y in B}
    if any(v!=0 and k not in ok for k,v in C.items()): return 0
    A=arb_mat(1,PLN.n,[arb(v) for v in m]+[arb(2*v) for v in xi]+[arb(0)]*2)*PLN.M; un=lambda i:arb_mat(1,PLN.n,[arb(int(k==i)) for k in range(PLN.n)])*PLN.M; V,E=un(7),un(8); aa,bb,ab=arb(a),arb(b),arb((a+b)/2); C={k:arb(v) for k,v in C.items()}; z=arb(0)
    def test(l,h):
        X,Y,O=PLN.bern(A,l,h),PLN.bern(V,l,h),PLN.bern(E,l,h)[0]
        for B in reversed(bl):
            n=len(B); f=n//2; tab=[]
            for i in range(n):
                for j in range(i,n): e=EI[B[i]%21,B[j]%21]; s,t=((1,-aa) if j<f else (1,-bb)) if (i<f)==(j<f) else (-1,ab); tab.append((i,j,X[e],Y[e],s,t,C.get((B[i],B[j]),z)))
            for t in range(PLN.N):
                M=[[None]*n for _ in range(n)]
                for i,j,x,y,s,g,c in tab: M[i][j]=(x[t] if s==1 else -x[t])+g*y[t]-c*O[t]
                if not posdef(M,n): return False
        return True
    return pieces(lo,hi,test,cap)
# ---------- E: value at the centre, range and gradient on the box
class J:
    __slots__=('m','r','g')
    def __init__(s,m,r,g): s.m=m; s.r=r; s.g=g
    def __add__(a,b):
        if isinstance(b,J): return J(a.m+b.m,a.r+b.r,[x+y for x,y in zip(a.g,b.g)])
        return J(a.m+b,a.r+b,a.g)
    __radd__=__add__
    def __neg__(a): return J(-a.m,-a.r,[-x for x in a.g])
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if isinstance(b,J): u,v=a.r,b.r; return J(a.m*b.m,u*v,[x*v+u*y for x,y in zip(a.g,b.g)])
        return J(a.m*b,a.r*b,[x*b for x in a.g])
    __rmul__=__mul__
    def sq(a): u=2*a.r; return J(a.m*a.m,a.r*a.r,[x*u for x in a.g])       # (no ** : arb**2 is nan on a ball that contains 0)
    def inv(a): u=1/a.r; v=-u*u; return J(1/a.m,u,[x*v for x in a.g])
class Bad(Exception): pass
def e_conditions(d,q,lo,hi,todo):
    """the conditions still in `todo` (None: all) on the box; returns {name: J that must be > 0 , or a pair of J of which one must be > 0}"""
    dw=[arb(0,arb((h-l)/2)) for l,h in zip(lo,hi)]; o=arb(0); one=arb(1); X=[]
    for r in range(4):
        x0=arb((lo[r]+hi[r])/2); x=x0+dw[r]; X.append((x0,x))
    def tight(a): v=a.m+a.g[0]*dw[0]+a.g[1]*dw[1]+a.g[2]*dw[2]+a.g[3]*dw[3]; return J(a.m,v.intersection(a.r) if v.overlaps(a.r) else a.r,a.g)
    ch,sh=[],[]
    for r,(x0,x) in enumerate(X):
        c,s=x.cosh(),x.sinh(); L,H=arb(lo[r]),arb(hi[r]); s=L.sinh().union(H.sinh()); c=(L.cosh().union(H.cosh())) if lo[r]>=0 or hi[r]<=0 else one.union(L.cosh()).union(H.cosh())
        ch.append(J(x0.cosh(),c,[s if i==r else o for i in range(4)])); sh.append(J(x0.sinh(),s,[c if i==r else o for i in range(4)]))
    c1,s1=ch[0],sh[0]; c,s=ch[1:],sh[1:]; ck,h0=arb(d['ck']),arb(d['h0']); bh=1+2*ck; kc=1+ck; ray=d['ray']; out={}
    want=lambda n:todo is None or n in todo
    def put(n,f):
        if want(n): out[n]=f()
    y=s1.sq(); i1=s1.inv(); j1=c1.inv(); s2=[v.sq() for v in s]; Sp=s2[0]+s2[1]+s2[2]; cc=[c[i]*c[j] for i,j in IN]; ss=[s[i]*s[j] for i,j in IN]; g=[s2[i]+s2[j] for i,j in IN]; P=cc[0]*c[0]; pi=ss[0]*s[0]
    k=ck*j1; eta=k*h0; chi=c1*i1+s1*k; dg=tight(tight(c1-P)+k*(1+(y+Sp)*arb(.5)-c1*P)+eta); rho=[tight(v*i1) for v in s]; f=[1+v*arb(.5) for v in g]; pis=pi*i1
    phi=tight(y-Sp-2*pis); c1s=c1.sq(); psi=(c1s+bh*y)*i1; tP=[arb(v) for v in d['tP']]; tN=[arb(v) for v in d['tN']]; om=[arb(v) for v in d['o']]; ze=[arb(v) for v in d['zeta']]; ga=[arb(v) for v in d['gam']]
    Z=tight(2*c1*(c1-P)+bh*(c1s+1+Sp-2*c1*P)-2*psi*pi) if q==2 and not ray else None
    put('dg',lambda:dg); put('g',lambda:eta+chi*pi); w2=None
    if ray:
        q34=cc[0]-1; dc=(c[1]-c[2]).sq()*arb(.5); w2=tight(-c1*q34+c[0]*dc*kc+k*((s2[1]+s2[2])*arb(.5)-(c1s+c[0].sq())*q34*arb(.5))+eta+(ga[0]-ze[0])/2); A,B=om[1],om[2]
        put('f-1',lambda:w2); put('f-2',lambda:2*dg-w2); put('f-3',lambda:dg.sq()*(1-A*A-B*B)-(dg-w2).sq()+dg*(dg-w2)*(2*A*B))
        T=tight((s[1]+s[2])*i1); h=1-rho[0]; b2=rho[0]*f[0]; b34=(rho[1]*f[1]).sq()+(rho[2]*f[2]).sq(); K2=(1+(s2[0]+ss[0])*arb(.5)).sq(); mm=s1*s[0]*arb(.5)
        def lem(n,D,gg):
            W=tight(D.sq()+D*b2-b34); put(n+'1',lambda:D); put(n+'2',lambda:W); put(n+'3',lambda:((gg-mm*T)*W-b2*K2*T,(h*gg-mm*T.sq())*W-b2*K2*T.sq()))
        lem('Pa',1-pis,one)
        if q==2: lem('Na',1-pis-h,(1+y*(1+bh)).inv())
    e=[]
    for u in range(3):
        i,j=IN[u]; n=str(u+2); yu=y-s2[u]; dc=(c[i]-c[j]).sq(); e.append(tight(c[u]*dc*kc+ga[u]-(w2 if ray and u==0 else dg*(1-om[u])))); ph=None if ray else phi*tP[u]
        if not ray: x=ss[u]-rho[u]-ph*arb(.5); put('Pb+'+n,lambda:cc[u]+x); put('Pb-'+n,lambda:cc[u]-x)
        mu=s[u]*g[u]*chi; put('l1'+n,lambda:ze[u]-mu); put('l2'+n,lambda:ze[u]+mu); put('l3'+n,lambda:4*k*(cc[u]-ss[u])-ze[u]+mu); put('l4'+n,lambda:4*k*(cc[u]+ss[u])-ze[u]-mu)
        q2=ss[u]*(2*c1+k*(y+s2[u])); r1=c1*s[u]*i1; r2=k*(s1*s[u]); r3=c[u]+k*(c1*c[u]); put('i1'+n,lambda:ga[u]+q2); put('i2'+n,lambda:ga[u]-q2); put('i3'+n,lambda:4*(r3+r1+r2)-ga[u]-q2); put('i4'+n,lambda:4*(r3-r1-r2)-ga[u]+q2)
        if ray and u==0: continue            # r_2 = 0 and (Pd), (Nd) by hand
        if not any(want(v+n) for v in ('a+','a-','b+','b-','r++','r+-','r-+','r--')): continue
        t=ss[u]*(yu+2)+rho[u]*g[u]; t=t if ray else t+ph; ap,am=tight(cc[u]*yu-t),tight(cc[u]*yu+t); tc=2*c1s+bh*(y+s2[u])
        if q==1: v=cc[u]*(tc+2*bh); w=ss[u]*tc
        else: x=tight(c1-c[u]); v=cc[u]*x*(2*c1+bh*x); w=ss[u]*tc+s[u]*psi*g[u]; w=w if ray else w+Z*tN[u]
        bp,bm=tight(v-w),tight(v+w); M1=cc[u]*(2*c1+k*(2+y+s2[u])); M2=c[u]*(2+g[u])*kc; R=tight(c1*(M1-M2-ga[u]+ze[u]-dg*(2*om[u]))).sq(); put('a+'+n,lambda:ap); put('a-'+n,lambda:am); put('b+'+n,lambda:bp); put('b-'+n,lambda:bm)
        for x,v in (('+',ap),('-',am)):
            for z,w in (('+',bp),('-',bm)): put('r'+x+z+n,lambda:v*w-R)
        if q==2 and not ray:
            h_=(1+bh)*c1*P-bh*cc[u]; x=-s[u]*psi-bh*ss[u]-Z*tN[u]*arb(.5); put('Nb+'+n,lambda:h_-x); put('Nb-'+n,lambda:h_+x)
    if q==2 and not ray and todo is not None:      # (Nb) must not be lost when a, b, r are done already
        for u in range(3):
            n=str(u+2)
            if want('Nb+'+n) or want('Nb-'+n): h_=(1+bh)*c1*P-bh*cc[u]; x=-s[u]*psi-bh*ss[u]-Z*tN[u]*arb(.5); put('Nb+'+n,lambda:h_-x); put('Nb-'+n,lambda:h_+x)
    put('f+1',lambda:e[1]); put('f+2',lambda:e[0]); put('f+3',lambda:2*(e[0]*e[1]+e[1]*e[2]+e[2]*e[0])-e[0].sq()-e[1].sq()-e[2].sq())      # sum w_u F_u^2 on sum F_u = 0, w_u = e_s+e_t-e_u
    if not ray:
        def mat(n,D,b): put(n+'1',lambda:D); put(n+'2',lambda:D.sq()-b[0].sq()); put(n+'3',lambda:D*(D.sq()-b[0].sq()-b[1].sq()-b[2].sq())-2*b[0]*b[1]*b[2])      # diagonal D, entries -b_u
        mat('Pa',1-pis,[rho[u]*f[u]+phi*(tP[u]/2) for u in range(3)])
        if q==2: mat('Na',(1+bh)*c1*P-bh-psi*pi,[s[u]*psi*f[u]+Z*(tN[u]/2) for u in range(3)])
    return out,dw
def low(a,dw): return bool(a.r>0) or bool(a.m+a.g[0]*dw[0]+a.g[1]*dw[1]+a.g[2]*dw[2]+a.g[3]*dw[3]>0)
def contract(lo,hi):
    """smallest box (up to three sweeps) that contains the part of the box in the chamber; None if that part is empty"""
    a,b=list(lo),list(hi)
    for _ in range(3):
        a[2]=max(a[2],a[3],-b[3],Q0); a[1]=max(a[1],a[2]); a[0]=max(a[0],a[1],a[1]+a[2]+a[3]); b[1]=min(b[1],b[0],b[0]-a[2]-a[3]); b[2]=min(b[2],b[1],b[0]-a[1]-a[3]); b[3]=min(b[3],b[2],b[0]-a[1]-a[2]); a[3]=max(a[3],-b[2])
        if any(x>y for x,y in zip(a,b)): return None
    return a,b
def small3(o):    # exact: matrix with diagonal 1 and entries o >= 0
    x,y,z=o; return max(abs(x),abs(y),abs(z))<=1 and 1+2*x*y*z-x*x-y*y-z*z>=0
def check_E(rec,q,lo,hi,cap=6000,info=None):
    d={k:([rat(x) for x in v] if isinstance(v,list) else rat(v)) for k,v in rec.items() if k in ('ck','h0','zeta','gam','tP','tN','o')}; d['ray']=bool(rec['ray']); ray=d['ray']
    if not (d['ck']>0 and 0<=d['h0']<=1 and 2*d['ck']*q<6-2*q and q in (1,2)): return 0                      # kap > 0, 0 <= eta <= kap, eps q < p-q
    if not ray and not (small3(d['o']) and small3(d['tP']) and (q==1 or small3(d['tN']))): return 0           # (f-), z-matrices of (P), (N): constant matrices times dg, phi/s1, Z >= 0 (hand: phi, Z >= 0 in the chamber)
    st=[(lo,hi,None)]; n=0; old=ctx.prec; ctx.prec=72
    try:
        while st:
            l,h,todo=st.pop(); b=contract(l,h)
            if b is None: continue
            l,h=b; n+=1
            if n>cap or not l[0]>0: return 0
            L,dw=e_conditions(d,q,l,h,todo); bad=[]; sc=[0.]*4
            for k,v in L.items():
                if isinstance(v,tuple):
                    if low(v[0],dw) or low(v[1],dw): continue
                    v=v[0]
                elif low(v,dw): continue
                bad.append(k); t=[float(abs(x).upper())*float(w.rad()) for x,w in zip(v.g,dw)]; z=sum(t) or 1.
                for r in range(4): sc[r]+=t[r]/z
            if bad:
                if info is not None: info.append((n,bad[:6],[float(x) for x in l],[float(x) for x in h]))
                r=max(range(4),key=lambda r:sc[r])
                if not h[r]>l[r]: r=widest(l,h)
                if not h[r]>l[r]: return 0
                st+=[(x,y,set(bad)) for x,y in halves(l,h,r)]
        return max(n,1)
    finally: ctx.prec=old
def check_record(rec,cap=None):
    """number of pieces (> 0: valid)"""
    lo,hi=box_of(rec['b'])
    if rec['t']=='S': return check_S(rec,lo,hi)
    n=0
    for q in (1,2):
        c=rec['q%d'%q]; k=check_E(c,q,lo,hi) if c['f']=='E' else check_G(c,q,lo,hi)
        if not k: return 0
        n+=k
    return n
# ---------- regions done by hand, and the covering
def outside(lo,hi):
    """no INNER point of the chamber.  Enough: the chamber part X1 <= XMAX is convex with inner points; the remaining boxes are finitely many closed sets which contain all its inner points, so also their closure"""
    return hi[0]<=lo[1] or hi[1]<=lo[2] or hi[2]<=max(lo[3],-hi[3],Q0) or hi[0]<=lo[1]+lo[2]+lo[3]
def in_M(lo,hi): return hi[0]<=(fmpq(3,4) if lo[3]>=0 else fmpq(1,2))
def in_ray(lo,hi,ray): return ray>0 and lo[0]>=2 and hi[0]-lo[1]<=ray and hi[2]<=ray
def in_L(lo,hi):
    """Theorem L on the part of the box in the chamber: phi > 0 (for X4 >= 0 and X2, X3 > 0 by hand), k < 1, sum 1/(1+(1-k)c_s^2) < 1, all at the worst corner"""
    b=contract(lo,hi)
    if b is None: return True
    lo,hi=b
    if not (lo[1]>0 and lo[2]>0): return False
    t=arb(hi[1]).tanh()*arb(hi[2]).tanh()*arb(max(abs(lo[3]),abs(hi[3]))).tanh()/arb(lo[0]).tanh(); a4=Q0 if lo[3]<=0<=hi[3] else min(abs(lo[3]),abs(hi[3]))
    if not t<1 or not sum((1/(1+(1-t)*arb(v).cosh()*arb(v).cosh()) for v in (lo[1],lo[2],a4)),arb(0))<1: return False
    q=lambda v:arb(v).sinh()*arb(v).sinh(); return lo[3]>=0 or bool(q(lo[0])>q(hi[1])+q(hi[2])+q(max(abs(lo[3]),abs(hi[3]))))
def cover(recs,valid,roots,ray):
    """recs: key -> set of (letter, axis); valid: set of keys.  Walk through the bisection tree from the roots; returns the list of boxes that are not covered and the counts"""
    bad=[]; cnt={}
    for root in roots:
        st=[root]
        while st:
            k=st.pop(); lo,hi=box_of(k); R=recs.get(k,())
            if outside(lo,hi): t='O'
            elif in_M(lo,hi): t='M'
            elif any(a in ('S','E') for a,_ in R) and k in valid: t='SE'
            elif any(a=='L' for a,_ in R) and in_L(lo,hi): t='L'
            elif any(a=='R' for a,_ in R) and in_ray(lo,hi,ray): t='ray'
            else:
                ax=[x for a,x in R if a=='X']
                if ax and all(k[2*r]<60 for r in range(4)):
                    r=ax[0]
                    for i in (0,1): c=list(k); c[2*r]+=1; c[2*r+1]=2*c[2*r+1]+i; st.append(tuple(c))
                    t='split'
                else: t='MISSING'; bad.append(k)
            cnt[t]=cnt.get(t,0)+1
    return bad,cnt
def all_roots(xmax):
    n=int(2*xmax); assert n==2*xmax; return [(0,a,0,b,0,c,0,d) for a in range(n) for b in range(n) for c in range(n) for d in range(-n,n)]
def read(files):
    for f in files:
        for line in open(f):
            if line.endswith('\n'): yield json.loads(line)           # a line cut off by the time limit is dropped: its box then counts as missing
def main(a):
    T0=time.time()
    if a[1]=='certs':
        lim=float(a[4]); n=good=left=0; pc=0; cnt={}; out=open(a[3],'w'); files=sorted(glob.glob(a[2]+'/**/closed_*.jsonl',recursive=True)); last=T0
        for rec in read(files):
            if rec['t'] not in ('S','E'): continue
            n+=1
            if time.time()-T0>lim: left+=1; continue
            t=rec['t'] if rec['t']=='S' else rec['q1']['f']+rec['q2']['f']; k=check_record(rec); cnt[t]=cnt.get(t,0)+1
            if k: good+=1; pc+=k; out.write(json.dumps(dict(b=rec['b'],t=rec['t']))+'\n')
            else: print('NOT VALID',t,rec['b'],flush=True)
            if time.time()-last>120: last=time.time(); out.flush(); print('%.0f s'%(last-T0),n,'read',good,'valid',flush=True)
        out.close(); ok=n>0 and good==n; print('RESULT check5 certs: files %d, certificates %d'%(len(files),n),cnt,'valid %d, pieces %d,'%(good,pc),'ALL VALID' if ok else 'NOT ALL VALID (not reached for lack of time: %d)'%left,'%.0f s'%(time.time()-T0)); return 0 if ok else 1
    if a[1]=='cover':
        recs={}; valid=set()
        for rec in read(sorted(glob.glob(a[4]+'/**/closed_*.jsonl',recursive=True))): recs.setdefault(tuple(rec['b']),set()).add((rec['t'],rec.get('a')))
        for rec in read(sorted(glob.glob(a[5]+'/**/valid_*.jsonl',recursive=True))): valid.add(tuple(rec['b']))
        bad,cnt=cover(recs,valid,all_roots(fmpq(*map(int,a[2].split('/'))) if '/' in a[2] else int(a[2])),fmpq(int(round(float(a[3])*10000)),10000)); ok=not bad and bool(recs)
        for k in bad[:10]: print('NOT COVERED',k,[(float(x),float(y)) for x,y in zip(*box_of(k))])
        print('RESULT check5 cover: X1 <= %s, ray zone %s, records %d, valid certificates %d,'%(a[2],a[3],len(recs),len(valid)),cnt,'COMPLETE' if ok else 'NOT COMPLETE: %d boxes missing'%len(bad),'%.0f s'%(time.time()-T0)); return 0 if ok else 1
    return test()
def value(Y,X):
    """V(Y,Y) at X from the table (balls)"""
    t=arb(0); co=[None]*21; Y=[[arb(v) for v in r] for r in Y]
    for s in range(3): co[s]=(Y[s][s]+Y[s+3][s+3])/2; co[s+3]=(Y[s][s]-Y[s+3][s+3])/2; co[s+6]=Y[s][s+3]
    for u,(i,j) in enumerate(IN): co[9+u]=(Y[i][j]+Y[i+3][j+3])/2; co[12+u]=(Y[i][j]-Y[i+3][j+3])/2; co[15+u]=(Y[i][j+3]+Y[j][i+3])/2; co[18+u]=(Y[i][j+3]-Y[j][i+3])/2
    for (a,b),P in GR.items(): t+=co[a]*co[b]*sum((arb(v)*sum((arb(k[r])*X[r] for r in range(4)),arb(0)).exp() for k,v in P.items()),arb(0))
    return t
def test():
    ok=True
    def say(n,g): nonlocal ok; ok&=bool(g); print(('ok     ' if g else 'FAILED ')+n,flush=True)
    D=lambda v:[[v[i] if i==j else 0 for j in range(6)] for i in range(6)]; z=[arb(0)]*4
    say('V = 12 at x = 0 for signature (3,3) (de Sitter point)',abs(value(D([1,1,1,-1,-1,-1]),z)-12)<1e-20); say('V = -24 at x = 0 for Y = 1',abs(value(D([1]*6),z)+24)<1e-20)
    t=(arb(1)/2).sqrt().asinh(); say('V = -27 for Y = 1 on the line (1,1,1,-1), sinh^2 = 1/2 (SU(3) point)',abs(value(D([1]*6),[t,t,t,-t])+27)<1e-20)
    lo,hi=box_of((3,0,3,0,3,0,3,0)); say('S certificate refused at x = 0 (m = 0, w = 1/3)',not check_S(dict(mode='plain',p=[0,0,0,0,.25,.25,.5]),lo,hi,cap=4))
    say('Theorem L boxes: yes at (3,1.5,1.25,0), no on the face',in_L(*box_of((2,24,2,12,2,10,2,0))) and not in_L(*box_of((2,24,2,12,2,0,2,0))))
    r=(0,1,0,0,0,0,0,0); c=lambda k,ax,i:tuple(v+1 if j==2*ax else 2*v+i if j==2*ax+1 else v for j,v in enumerate(k)); R={r:{('X',0)},c(r,0,0):{('S',None)},c(r,0,1):{('E',None)}}; both={c(r,0,0),c(r,0,1)}
    say('covering: complete tree accepted',not cover(R,both,[r],0)[0]); say('covering: certificate that is not valid, or a missing box, is found',len(cover(R,both-{c(r,0,1)},[r],0)[0])==1 and len(cover({k:v for k,v in R.items() if k!=r},both,[r],0)[0])==1)
    print('RESULT check5 test','PASSED' if ok else 'FAILED','%.1f s'%(time.time()-T0)); return 0 if ok else 1
if __name__=='__main__': sys.exit(main(sys.argv))
