"""The O6/D6 solution, second program (standard library only, exact fractions; no code shared with cert6.py): (1) all equations of Section 2 of the paper, coded from the text, against the nine equations at random rational points, with a control;
(2) interval Newton (Krawczyk) test at r=-1/2 with rational interval arithmetic on the nine equations typed here; (3) the frame in sl(2,R)+sl(2,R) gives the brackets."""
import random, json
from fractions import Fraction as Q
from itertools import combinations
def nine(v):
    r,s,A,C,F,p,P,h,k,m=v; t=2*A*p+C*P-F*h; T=2*r*A*p-r*C*P-F*k
    return [C*C*(1+r*r)-2-2*m*m-P*P, A*A*(1+r)*(1+r)-s*s*C*C-4-m*m-p*p, s*s*C*C+2*s*A*C*(1-r)+m*m-2, h*h+k*k+2*m*m-F*F+6, t-T-4-F*F-2*p*p-P*P,
        4*s*A*C*(1+r)+(2*A*A+C*C)*(1-r*r)-k*k+h*h-t-T, A*(h+r*k)+F*p, C*(h-r*k)+2*s*C*m+F*P, m*F-s*C*P],t,T
def sgn(p): return -1 if sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2 else 1
def bracket(v):
    r,s,A,C=v[:4]; B={}
    for (i,j,k_),x in {(5,6,1):A,(6,4,2):A,(4,5,3):C,(1,5,6):-s*C,(1,6,5):r*A,(2,4,6):s*C,(2,6,4):-r*A,(3,4,5):-s*A,(3,5,4):s*A,(1,2,3):-r*C,(2,3,1):-s*A,(3,1,2):-s*A}.items(): B[i,j,k_]=x; B[j,i,k_]=-x
    return B
def direct(v,Ts=1):
    """all equations (tr),(Ein),(BI),(flux) of the paper, written from the text; returns the list of residuals"""
    r,s,A,C,F,p,P,h,k,m=v; B=bracket(v); b=lambda i,j,l:B.get((i,j,l),Q(0)); I=range(1,7); t=2*A*p+C*P-F*h; T=2*r*A*p-r*C*P-F*k; out=[]
    def form(d_): return lambda *ix:(0 if len(set(ix))<len(ix) else sgn(ix)*d_.get(tuple(sorted(ix)),0))
    f2=form({(1,4):-p,(2,5):-p,(3,6):-P}); hh=form({(4,5,6):h,(1,2,6):k,(2,3,4):m,(1,3,5):-m})
    def d(w,q):   # (dw)(e_i0..e_iq)=sum_{a<b}(-1)^{a+b} w([e_a,e_b],...)
        o={}
        for ix in combinations(I,q+1):
            S=Q(0)
            for a in range(q+1):
                for c in range(a+1,q+1):
                    rest=[ix[z] for z in range(q+1) if z not in (a,c)]
                    for l in I:
                        x=b(ix[a],ix[c],l)
                        if x: S+=(-1)**(a+c)*x*w(l,*rest)
            o[ix]=S
        return o
    for i,j,l in combinations(I,3):
        for z in I: out.append(sum(b(i,j,x)*b(x,l,z)+b(j,l,x)*b(x,i,z)+b(l,i,x)*b(x,j,z) for x in I))
    dF=d(f2,2); src={(4,5,6):t,(1,2,6):T}
    out+=[dF[ix]-F*hh(*ix)-src.get(ix,0) for ix in dF]; out+=list(d(hh,3).values())
    for ix in combinations(I,5): out.append(sum(sgn(tuple(ix.index(y) for y in pr+tuple(z for z in ix if z not in pr)))*f2(*pr)*hh(*[z for z in ix if z not in pr]) for pr in combinations(ix,2)))
    for pr in combinations(I,2):
        e=form({pr:Q(1)}); de=d(e,2); out.append(sum(de[ix]*hh(*ix) for ix in de)+F*f2(*pr))
    for i in I: e=form({(i,):Q(1)}); de=d(e,1); out.append(sum(de[ix]*f2(*ix) for ix in de))
    F22=sum(f2(*x)**2 for x in combinations(I,2)); H2=sum(hh(*x)**2 for x in combinations(I,3)); st=t-Ts*T
    out+=[4-(st-F*F-F22), 3*st+2*H2-5*F*F-3*F22]
    for x in I:
        for y in range(x,7):
            Ric=-Q(1,2)*sum(b(x,i,j)*b(y,j,i) for i in I for j in I)-Q(1,2)*sum(b(x,i,j)*b(y,i,j) for i in I for j in I)+Q(1,4)*sum(b(i,j,x)*b(i,j,y) for i in I for j in I)
            R=Q(1,2)*sum(hh(x,i,j)*hh(y,i,j) for i,j in combinations(I,2))+Q(1,2)*sum(f2(x,i)*f2(y,i) for i in I)
            if x==y: R+=Q(1,2)*(t*(x<=3)-Ts*T*(3<=x<=5))-Q(1,4)*(st+F*F+F22)
            out.append(Ric-R)
    return out
class Iv:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=Q(a); s.b=Q(a if b is None else b)
    def __add__(s,o):
        if isinstance(o,Du): return NotImplemented
        o=o if isinstance(o,Iv) else Iv(o); return Iv(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return Iv(-s.b,-s.a)
    def __sub__(s,o): return NotImplemented if isinstance(o,Du) else s+(-(o if isinstance(o,Iv) else Iv(o)))
    def __rsub__(s,o): return Iv(o)-s
    def __mul__(s,o):
        if isinstance(o,Du): return NotImplemented
        o=o if isinstance(o,Iv) else Iv(o); z=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return Iv(min(z),max(z))
    __rmul__=__mul__
class Du:      # forward derivatives over intervals or fractions
    def __init__(s,v,g): s.v=v; s.g=g
    def __add__(s,o): return Du(s.v+o.v,[x+y for x,y in zip(s.g,o.g)]) if isinstance(o,Du) else Du(s.v+o,s.g)
    __radd__=__add__
    def __neg__(s): return Du(-s.v,[-x for x in s.g])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return -s+o
    def __mul__(s,o): return Du(s.v*o.v,[s.v*y+o.v*x for x,y in zip(s.g,o.g)]) if isinstance(o,Du) else Du(s.v*o,[x*o for x in s.g])
    __rmul__=__mul__
def inv(M):
    n=len(M); W=[list(r)+[Q(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=max(range(c,n),key=lambda i:abs(W[i][c])); W[c],W[p]=W[p],W[c]; x=W[c][c]; W[c]=[y/x for y in W[c]]
        for i in range(n):
            if i!=c and W[i][c]: q=W[i][c]; W[i]=[y-q*z for y,z in zip(W[i],W[c])]
    return [r[n:] for r in W]
rd=lambda x,b_=160:Q(round(x*2**b_),2**b_)
if __name__=='__main__':
    random.seed(1); ok=True; bad=0
    def rk(rows):
        rows=[list(r) for r in rows]; k_=0
        for c in range(len(rows[0])):
            p=next((i for i in range(k_,len(rows)) if rows[i][c]),None)
            if p is None: continue
            rows[k_],rows[p]=rows[p],rows[k_]
            for i in range(k_+1,len(rows)):
                if rows[i][c]: q=rows[i][c]/rows[k_][c]; rows[i]=[y-q*z for y,z in zip(rows[i],rows[k_])]
            k_+=1
        return k_
    rks=[]
    for Ts in (1,-1):     # the columns are functions sampled at 14 points: equal span <=> equal rank of the joined table
        pts=[[Q(random.randint(-9,9) or 5,random.randint(1,5)) for _ in range(10)] for _ in range(14)]; D=list(zip(*[direct(v,Ts) for v in pts])); N=list(zip(*[nine(v)[0] for v in pts])); D=[x for x in D if any(x)]
        rks.append((rk(D),rk(N),rk(list(D)+list(N)))); print('sign of the D6 charge',Ts,': nonzero residuals',len(D),'| rank direct, nine, joined',rks[-1])
    X=[Q(z) for z in json.load(open('point6.json'))]; X[0]=Q(-1,2); X=[X[0]]+[rd(x) for x in X[1:]]
    jac=lambda Y:[e.g for e in nine([Y[0]]+[Du(Y[i],[type(Y[i])(int(i==j)) for j in range(1,10)]) for i in range(1,10)])[0]]
    Yi=[[rd(x,80) for x in r] for r in inv(jac(X))]; rad=Q(1,2**100); f0=nine(X)[0]; Bx=[X[0]]+[Iv(x-rad,x+rad) for x in X[1:]]; J=jac(Bx); good=True
    for i in range(9):
        c=-sum(Yi[i][a]*f0[a] for a in range(9)); K=Iv(c)
        for j in range(9):
            e=Iv(int(i==j))
            for a in range(9): e=e-Yi[i][a]*J[a][j]
            K=K+e*Iv(-rad,rad)
        good&=(-rad<K.a and K.b<rad)
    _,t,T=nine(Bx); zero=good and t.a>0 and T.a>0; print('Krawczyk test (fractions) at r=-1/2, radius 2^-100:',good,'| t in',float(t.a),float(t.b),'T in',float(T.a),float(T.b))
    # sl2+sl2: exact with squares: pick x1,z1.. rational so that the roots are rational
    M=lambda a,b,c,d_:((Q(a),Q(b)),(Q(c),Q(d_))); X1=M(Q(1,2),0,0,Q(-1,2)); X2=M(0,Q(1,2),Q(1,2),0); X0=M(0,Q(-1,2),Q(1,2),0)
    mul=lambda A,B:tuple(tuple(sum(A[i][l]*B[l][j] for l in (0,1)) for j in (0,1)) for i in (0,1)); com=lambda A,B:tuple(tuple(x-y for x,y in zip(p,q)) for p,q in zip(mul(A,B),mul(B,A))); sc=lambda c,A:tuple(tuple(c*x for x in p) for p in A)
    good=True
    for u,w,A in ((2,3,5),(Q(1,3),7,2),(5,Q(2,7),Q(3,2))):      # -r=w^2, s*C*A=u^2
        r=-Q(w)**2; C=Q(3); A=Q(A); s=Q(u)**2/(A*C); a=Q(u)*Q(w); c=Q(u); d_=A*Q(w); z=s*A
        E={1:(sc(a,X1),sc(a,X1)),2:(sc(a,X2),sc(a,X2)),3:(sc(-z,X0),sc(-z,X0)),4:(sc(c,X1),sc(-c,X1)),5:(sc(c,X2),sc(-c,X2)),6:(sc(d_,X0),sc(-d_,X0))}; B=bracket([r,s,A,C])
        for i,j in combinations(range(1,7),2):
            for fac in (0,1):
                L=com(E[i][fac],E[j][fac]); R=tuple(tuple(sum(B.get((i,j,l),Q(0))*E[l][fac][p][q] for l in range(1,7)) for q in (0,1)) for p in (0,1)); good&=(L==R)
    print('RESULT same span: %s | control differs: %s | certified zero with t>0 and T>0: %s | frame in sl(2,R)+sl(2,R) gives all brackets: %s'%(rks[0]==(9,9,9),rks[1][2]==10,zero,good))
