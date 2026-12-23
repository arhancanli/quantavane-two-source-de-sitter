# endpoint_second.py : second program for the end point at lambda=1 (Theorem 1) and the exact part of Theorem 2. Standard library only, exact rational
# numbers and intervals with rational end points. Written separately from cert_q.py and limit2.py; it shares only betas.txt with them.
from fractions import Fraction as F
from math import comb
P={}
for l in open('betas.txt'):
    if l[0]!='#':
        n,*r=l.split(); P.setdefault(n,[]).append(tuple(map(int,r)))
assert sum(map(len,P.values()))==3143
# ---- 1. expansion at lambda=1+s, v1=X s^(-5/2), v2=Y s^(-3/2), v3=z/s : lowest power of s and its coefficient (a polynomial in u,X,Y,z)
LOW={}
for n in P:
    acc={}
    for k,a,e1,e2,e3,c in P[n]:
        for j in range(a+1):
            q=(F(j)-F(5,2)*e1-F(3,2)*e2-e3,(k,e1,e2,e3)); acc[q]=acc.get(q,0)+c*comb(a,j)
    acc={q:c for q,c in acc.items() if c}; o=min(q[0] for q in acc); LOW[n]=(o,{q[1]:c for q,c in acc.items() if q[0]==o})
want={'us':F(0),'G':F(0),'v1':F(-3,2),'v2':F(-1,2),'v3':F(0)}
assert {n:LOW[n][0] for n in LOW}==want; print('lowest powers of s in the five sums:',{n:str(o) for n,(o,_) in LOW.items()},'as needed for a regular field')
# ---- 2. the limiting field printed in the paper, as polynomials: field = lin*x + factor*S/((1+u)^2 u^m)
def pm(a,b):
    r={}
    for x,c in a.items():
        for y,d in b.items(): q=tuple(i+j for i,j in zip(x,y)); r[q]=r.get(q,0)+c*d
    return {q:c for q,c in r.items() if c}
def pa(*L):
    r={}
    for a in L:
        for q,c in a.items(): r[q]=r.get(q,0)+c
    return {q:c for q,c in r.items() if c}
def poly(cs,X=0,Y=0,z=0,shift=0): return {(i+shift,X,Y,z):F(c) for i,c in enumerate(cs) if c}
o=[1,1]; w3=[1,3,3,1]; w1=lambda c,f:[F(c)*x for x in f]
def times(cs,f): return pm(cs,poly(f))
W2=[1,2,1]
printed={ # (1+u)^2 u^m * (right-hand side of the paper without the linear term), m=5,6,6,6 ; for G m=4 is u^4
 'us':pa(times(poly([0,F(241,448),F(17,448)],shift=5),W2),times(poly([F(-243,896)],z=2,shift=5),w3),times(poly([F(-225,2)],X=2),w3),poly([F(-455,112),F(-1445,112),F(-229,112),F(-823,112)],Y=2,shift=3)),
 'v1':pa(times(poly([F(17,224)],X=1,shift=6),w3),times(poly([F(-15,16)],Y=3,shift=5),w3),times(poly([F(-243,448)],X=1,z=2,shift=5),w3),times(poly([-810],X=3),w3),poly([F(-10,7),F(142,7),F(-46,7)],X=1,Y=2,shift=4)),
 'v2':pa(times(poly([F(17,224)],Y=1,shift=6),w3),times(poly([F(-621,448)],Y=1,z=2,shift=5),w3),times(poly([F(3,4)],X=1,shift=4),w3),poly([F(-52,7),F(79,7),F(-67,7)],Y=3,shift=4),poly([-36,-108,-72],X=1,Y=2,shift=2)),
 'v3':pa(times(poly([F(-1,28)],shift=6),w3),times(poly([F(17,224)],z=1,shift=6),w3),times(poly([F(-135,448)],z=3,shift=5),w3),poly([F(-12,7),F(-12,7)],Y=2,shift=4),poly([F(-46,7),F(88,7),F(-64,7)],Y=2,z=1,shift=4)),
 'G':pa(times(poly([F(17,448)],shift=4),w3),times(poly([F(-243,896)],z=2,shift=3),w3),poly([F(-5,7),F(71,7),F(-23,7)],Y=2,shift=2))}
FAC={'us':F(-1,14336),'v1':F(1,14336),'v2':F(2,14336),'v3':F(2,14336),'G':F(1,7168)}
def same(n,S): return printed[n]=={q:c*FAC[n] for q,c in S.items()}
for n in printed: assert same(n,LOW[n][1]),n
bad=dict(LOW['us'][1]); k0=next(iter(bad)); bad[k0]+=1; assert not same('us',bad)
print('the limiting field of the paper equals the lowest coefficients exactly; control: one coefficient changed by 1 is noticed')
# ---- 3. zero, by Krawczyk's test for the four polynomials (1+u)^2 u^m * field, in units (1e-3,1e-12,1e-5,1e-2)
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=F(a); s.b=F(a if b is None else b)
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return I(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(p),max(p))
    __rmul__=__mul__
    def inv(s): assert s.a>0 or s.b<0; return I(1/s.b,1/s.a)
    def mag(s): return max(abs(s.a),abs(s.b))
def rnd(x,b=160):                       # outward rounding of an interval to about b bits relative to its size (keeps the fractions short)
    m=x.mag()
    if m==0: return x
    e=2**b; k=0
    q=F(m).numerator.bit_length()-F(m).denominator.bit_length(); s=F(2)**(b-q); return I(F((x.a*s).__floor__())/s,F((x.b*s).__ceil__())/s)
UNIT=[F(1,10**3),F(1,10**12),F(1,10**5),F(1,10**2)]; NAME=['us','v1','v2','v3']; LIN=[F(0),F(5,2),F(3,2),F(1)]; POW=[5,6,6,6]
G=[]
for i,n in enumerate(NAME):
    g=dict(printed[n]); x=[0]*4; x[i]=1
    if LIN[i]: g=pa(g,pm(poly([LIN[i]*c for c in W2],shift=POW[i]),{tuple(x):F(1)}))
    G.append(g)
def ev(p,x):
    r=I(0)
    for e,c in p.items():
        t=I(c)
        for y,k in zip(x,e):
            for _ in range(k): t=rnd(t*y)
        r=r+t
    return rnd(r)
def dif(p,i): return {tuple(k-(j==i) for j,k in enumerate(e)):c*e[i] for e,c in p.items() if e[i]}
DG=[[dif(g,j) for j in range(4)] for g in G]
def solve(A,B):                          # exact Gauss elimination, columns of B
    n=len(A); M=[[F(x) for x in A[i]]+[F(x) for x in B[i]] for i in range(n)]
    for i in range(n):
        p=max(range(i,n),key=lambda k:abs(M[k][i])); M[i],M[p]=M[p],M[i]; d=M[i][i]; M[i]=[x/d for x in M[i]]
        for k in range(n):
            if k!=i and M[k][i]!=0: f=M[k][i]; M[k]=[x-f*y for x,y in zip(M[k],M[i])]
    return [r[n:] for r in M]
def short(x,d=45): s=10**d; return F(round(x*s),s)
def krawczyk(c,rad):                    # c: centre in units; returns (True, centre) if the box c+-rad has exactly one zero
    X=[I(c[i]*UNIT[i]) for i in range(4)]; J=[[ev(DG[i][j],X)*UNIT[j] for j in range(4)] for i in range(4)]
    A=[[(y.a+y.b)/2 for y in r] for r in J]; sc=[max(map(abs,r)) for r in A]
    C=solve([[y/s for y in r] for r,s in zip(A,sc)],[[F(int(i==j)) for j in range(4)] for i in range(4)]); C=[[short(y,30) for y in r] for r in C]
    B=[I((c[i]-rad)*UNIT[i],(c[i]+rad)*UNIT[i]) for i in range(4)]; g=[ev(G[i],X)*(1/sc[i]) for i in range(4)]
    JB=[[ev(DG[i][j],B)*(UNIT[j]/sc[i]) for j in range(4)] for i in range(4)]; ok=True; new=[]
    for i in range(4):
        s=-sum((C[i][k]*g[k] for k in range(4)),I(0)); new.append(c[i]+(s.a+s.b)/2); r=F(0)
        for j in range(4): r+=(I(int(i==j))-sum((C[i][k]*JB[k][j] for k in range(4)),I(0))).mag()*rad
        ok=ok and (s+I(-r,r)).mag()<rad
    return ok,[short(y) for y in new]
c=[F('2.1255344553'),F('2.7846474106'),F('2.3080648798'),F('4.9404432853')]
ok,c1=krawczyk(c,F(1,10**5)); assert ok
for _ in range(3): _,c1=krawczyk(c1,F(1,10**12))
ok,_=krawczyk(c1,F(1,10**30)); assert ok and all(abs(a-b)<F(1,10**5) for a,b in zip(c,c1))
no,_=krawczyk([x*F(101,100) for x in c],F(1,10**5)); assert not no
print('exactly one zero in the box of radius 1e-5 (units 1e-3,1e-12,1e-5,1e-2); u,X,Y,z =',[('%.18e'%float(a*b)) for a,b in zip(c1,UNIT)],'; control: the test fails for a centre 1 per cent away')
# ---- 4. eigenvalues (Hurwitz test) and the exponent of G, on the box of radius 1e-30
r=F(1,10**30); B=[I((c1[i]-r)*UNIT[i],(c1[i]+r)*UNIT[i]) for i in range(4)]; u=B[0]
def ipow(x,k):
    t=I(1)
    for _ in range(k): t=rnd(t*x)
    return t
M=[]
for i in range(4):                       # at a zero of the field: d(field)/dx = d(polynomial)/dx / ((1+u)^2 u^m)
    d=(ipow(1+u,2)*ipow(u,POW[i])).inv(); M.append([rnd(ev(DG[i][j],B)*d*(UNIT[j]/UNIT[i])) for j in range(4)])
def mm(A,B): return [[rnd(sum((A[i][k]*B[k][j] for k in range(4)),I(0))) for j in range(4)] for i in range(4)]
A=[[I(int(i==j)) for j in range(4)] for i in range(4)]; cf=[]
for k in range(1,5):
    Bm=mm(M,A); t=sum((Bm[i][i] for i in range(4)),I(0)); ck=(-t)*F(1,k); cf.append(ck); A=[[Bm[i][j]+(ck if i==j else 0) for j in range(4)] for i in range(4)]
a3,a2,a1,a0=-cf[0],cf[1],-cf[2],cf[3]; h=[a3,a3*a2-a1,(a3*a2-a1)*a1-a3*a3*a0,a0]; assert all(x.a>0 for x in h)
print('Hurwitz test: all four eigenvalues have positive real part; characteristic polynomial x^4 + (%.12f) x^3 + (%.12f) x^2 + (%.12f) x + (%.12f)'%tuple(float((x.a+x.b)/2) for x in cf))
kap=rnd(ev(printed['G'],B)*(ipow(1+u,2)*ipow(u,4)).inv()); assert kap.b<0 and kap.b-kap.a<F(1,10**20)
print('kappa = d ln G/d ln(lambda-1) at the end point: %.18f'%float(kap.a)); assert abs(kap.a+F('0.274147288445602778'))<F(1,10**17)
# ---- 5. Theorem 2: u = C s^(241/448)(1+o(1)), v_a = c_a/s (1+o(1)); exact exponents of s in the sum for beta_us divided by u^6
a=F(241,448); T={}
for k,l,e1,e2,e3,co in P['us']:
    for j in range(l+1): q=(j-e1-e2-e3+a*(k-6),(k,e1,e2,e3)); T[q]=T.get(q,0)+co*comb(l,j)
T={q:x for q,x in T.items() if x}; o=min(q[0] for q in T); lead={q[1]:x for q,x in T.items() if q[0]==o}; nxt=min(q[0] for q in T if q[0]!=o)
print('lowest power s^(%s), next s^(%s); its coefficient:'%(o,nxt),lead); assert o==F(-275,448) and lead=={(3,0,0,2):58104,(3,0,1,1):115584,(3,0,2,0):58240}
D=115584**2-4*58104*58240; assert D<0; print('discriminant',D,'< 0: positive for all (c2,c3) other than (0,0)')
# ---- 6. where the printed exponents come from: the parts without v_a, at s=0
v0={n:{} for n in P}
for n in P:
    for k,l,e1,e2,e3,co in P[n]:
        if e1==e2==e3==0: v0[n][k]=v0[n].get(k,0)+co
v0={n:{k:x for k,x in d.items() if x} for n,d in v0.items()}
assert F(-v0['us'][6],14336)==a and F(v0['G'][4],7168)==F(17,448)
al=[F(-FAC[n]*v0[n][6]) for n in ('v1','v2','v3')]; assert al==[F(1,224),F(3,112),F(1,28)] or print(al)
print('leading terms without v_a: 241/448, 17/448 and (1/224, 3/112, 1/28), as printed in arXiv:2411.13574')
print('RESULT ALL CHECKS PASSED')
