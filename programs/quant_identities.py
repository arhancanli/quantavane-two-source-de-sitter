"""Flux quantisation: exact identities at random rational points (Fractions), invariant cohomology by exact rank, and interval numbers for O6/O6 at v=1.029."""
import sys; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from itertools import combinations,permutations
import random,math
from mpmath import iv,mp
from points import S66
ok=[]; T=lambda n,c:(ok.append(bool(c)),print('%-92s %s'%(n,bool(c))))
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def W(A,B):
    R={}
    for k,x in A.items():
        for l,y in B.items():
            if not set(k)&set(l): m=k+l; t=tuple(sorted(m)); R[t]=R.get(t,0)+sgn(m)*x*y
    return R
def D(de,A):
    R={}
    for k,x in A.items():
        for i,a in enumerate(k):
            for t,y in W({k[:i]:Fr(1)},W(de[a],{k[i+1:]:Fr(1)})).items(): R[t]=R.get(t,0)+(-1)**i*x*y
    return {k:v for k,v in R.items() if v!=0}
lin=lambda *ts:{k:v for k,v in {k:sum(c*A.get(k,0) for c,A in ts) for k in {k for c,A in ts for k in A}}.items() if v!=0}
rnd=lambda: Fr(random.choice([-1,1])*random.randint(1,99),random.randint(1,50)); random.seed(5); g=[1]*6
for _ in range(3):
    al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f,dl=[rnd() for _ in range(15)]
    de={1:{(2,3):-al,(4,5):-be},2:{(1,3):p2*k2,(4,6):-be*k2},3:{(1,2):-p1*k1,(5,6):-be*k1},4:{(1,5):p2*k1,(2,6):al*k1},5:{(1,4):-p1*k2,(3,6):al*k2},6:{(2,4):-p1,(3,5):-p2}}
    g[0]&=all(D(de,de[i])=={} for i in de)
    b={(2,5):u,(3,4):v,(1,6):w}; s1=2*be*dl; s2=-2*al*dl; H=lin((1,D(de,b)),(-1,{(4,5,6):s1,(2,3,6):s2}))
    bt={(2,5):dl/k2,(3,4):-dl/k1}; B=lin((1,b),(-1,bt)); g[1]&=D(de,B)==H
    F2={k:F0*x for k,x in b.items()}; F4=lin((F0/2,W(b,b)),(1,{(2,3,4,5):Y,(1,2,5,6):W1,(1,3,4,6):W2})); F6={(1,2,3,4,5,6):f}
    Ft2=lin((1,F2),(-F0,B)); BB=W(B,B); Ft4=lin((1,F4),(-1,W(B,F2)),(F0/2,BB)); Ft6=lin((1,F6),(-1,W(B,F4)),(Fr(1,2),W(BB,F2)),(-F0/6,W(BB,B)))
    g[2]&=Ft2=={k:F0*x for k,x in bt.items()} and D(de,Ft2)=={(4,5,6):F0*s1,(2,3,6):F0*s2} and D(de,Ft4)=={}
    g[3]&=Ft6[(1,2,3,4,5,6)]==f-F0*u*v*w-w*Y-(v+dl/k1)*W1-(u-dl/k2)*W2
    # B -> B + c d e^6 (the only closed odd invariant 2-form): same Page number
    c=rnd(); B2=lin((1,B),(c,de[6])); BB2=W(B2,B2); g[4]&=lin((1,F6),(-1,W(B2,F4)),(Fr(1,2),W(BB2,F2)),(-F0/6,W(BB2,B2)))==Ft6
    # Killing form from the d's: K_ab = f^c_ad f^d_bc
    F={}
    for a in de:
        for (i,j),x in de[a].items(): F[a,i,j]=-x; F[a,j,i]=x
    K=[sum(F.get((c,a,d),0)*F.get((d,a,c),0) for c in de for d in de) for a in de]
    g[5]&=K==[-4*p1*p2*k1*k2,-4*al*p1*k1,-4*al*p2*k2,-4*be*p1*k2,-4*be*p2*k1,-4*al*be*k1*k2]
for n,x in zip(['Jacobi identity','dB=H with B=b-delta(e25/k2-e34/k1), s1=2 be delta, s2=-2 al delta','Page forms: dF2~=t1 e456+t2 e236, dF4~=0','F6~ = f-F0 uvw-wY-(v+delta/k1)W1-(u-delta/k2)W2','F6~ unchanged under B -> B+c de6','Killing form closed form'],g): T(n+' (exact, random rationals)',x)
# exactness of closed invariant forms: dims of H^k of the algebra, exact rank mod a prime
def coh(de,p=1000003):
    m=lambda x: x.numerator*pow(x.denominator,-1,p)%p; rk=[0]
    for q in range(1,6):
        cols=list(combinations(range(1,7),q+1)); rows=[]
        for k in combinations(range(1,7),q): d=D(de,{k:Fr(1)}); rows.append([m(Fr(d.get(c,0))) for c in cols])
        r=0
        for c in range(len(cols)):
            pv=next((i for i in range(r,len(rows)) if rows[i][c]),None)
            if pv is None: continue
            rows[r],rows[pv]=rows[pv],rows[r]; iv_=pow(rows[r][c],-1,p); rows[r]=[z*iv_%p for z in rows[r]]
            for i in range(len(rows)):
                if i!=r and rows[i][c]: h=rows[i][c]; rows[i]=[(z-h*y)%p for z,y in zip(rows[i],rows[r])]
            r+=1
        rk.append(r)
    rk.append(0); return [math.comb(6,q)-(rk[q] if q<6 else 0)-(rk[q-1] if q else 0) for q in range(7)]
P,Q,R,b_,k_=[Fr(random.randint(1,40),random.randint(1,20))*s for s in(-1,1,-1,-1,1)]
d57={1:{(3,4):R},2:{(5,6):-b_},3:{(1,4):-P},4:{(1,3):Q},5:{(2,6):k_},6:{(2,5):-k_}}
h66,h57=coh(de),coh(d57); print('invariant cohomology dims, degree 0..6: O6/O6',h66,' O5/O7',h57); T('closed invariant 1-,2-,4-,5-forms are all exact',all(h[i]==0 for h in(h66,h57) for i in(1,2,4,5)) and h66[3]==h57[3]==2)
s,ph,a,c=[rnd() for _ in range(4)]; Bx={(2,3):-s}; Hx=D(d57,Bx); T('O5/O7: H=-s d e23 = s(P e124+b e356)',Hx=={(1,2,4):s*P,(3,5,6):s*b_})
Fp=lin((1,{(1,5,6):a,(2,3,4):c}),(-1,W(Bx,{(4,):ph}))); T('O5/O7: Page F3 = a e156+(c+s phi)e234, d = (aR-b(c+s phi)) e3456',Fp=={(1,5,6):a,(2,3,4):c+s*ph} and D(d57,Fp)=={(3,4,5,6):a*R-b_*(c+s*ph)}); T('e13 and e3456 exact: d e4=Q e13; d(R e156)=R^2 e3456',D(d57,{(4,):Fr(1)})=={(1,3):Q} and D(d57,{(1,5,6):R})=={(3,4,5,6):R*R})
# interval numbers at the certified point v=1.029
iv.dps=25; X=[iv.mpf(z)+iv.mpf([-1,1])*iv.mpf('1e-12') for z in S66]; X[8]=iv.mpf(1029)/1000; al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f,s1,s2=X; dl=s1/(2*be); f4=4*iv.pi**2; kk=abs(k1*k2)
T('al s1+be s2=0 (H exact) within intervals',0 in al*s1+be*s2); rs=4*kk*iv.sqrt(abs(al*be*p1*p2))/dl; ft=f-F0*u*v*w-w*Y-(v+dl/k1)*W1-(u-dl/k2)*W2; n6=8*kk*ft/(dl**3*F0)
m=lambda x:mp.nstr(mp.mpf(x.mid),10); print('v=1.029: rs=r1/s1',m(rs),' rt=r1/t1',m(rs/F0),' Page',m(ft),' n6',m(n6),' delta',m(iv.mpf(rs.b)-iv.mpf(rs.a)))
print('  1/sqrt(Lam) = q*%s g_s l_s/|chi|;  q=4,|chi|=2: %s;  |chi|=1/42: %s'%tuple(map(m,(2*iv.pi*rs/F0/f4,8*iv.pi*rs/F0/f4/2,8*iv.pi*rs/F0/f4*42))),' |N6| n0^2 |chi| at q=4:',m(-64*n6/f4))
print('RESULT all true:',all(ok),len(ok))
