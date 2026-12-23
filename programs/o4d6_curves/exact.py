"""The 21 equations of the normal form (Section 18) for every a at once: the equations as printed, the same equations in charge components (charts.py, used by first.py), and all residuals of program A (equations_a.py)
span the same space of polynomials over Q.  Variables: a, 1/a, tau and the other 22 numbers, with c2 and u3 free; the only relation used is a*(1/a)=1.  Controls: with the other sign of t4, and with the other sign of T in the
Einstein equations, the ten-dimensional equations span another space."""
import sys,os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.dirname(HERE)]
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
from equations_a import residuals
import o4d6_lib as L, charts as ch
L.HALF=fmpq(1,2); NM=['a','ri']+[k for k in L.FIELDS if k not in ('a','al')]; R=fmpq_mpoly_ctx.get(tuple(NM),Ordering.degrevlex); X=dict(zip(NM,R.gens())); one=X['g']*0+1; O=X['g']*0
def red(p):                                # a*(1/a)=1
    o={}
    for e,c in (p+O).terms(): e=tuple(map(int,e)); k=min(e[:2]); e=(e[0]-k,e[1]-k)+e[2:]; o[e]=o.get(e,0)+c
    return {e:c for e,c in o.items() if c!=0}
def rank(pp):
    ms={}; rows=[[(ms.setdefault(m,len(ms)),c) for m,c in q.items()] for q in pp]; M=fmpq_mat(len(pp),len(ms))
    for i,r in enumerate(rows):
        for k,c in r: M[i,k]=c
    return M.rank()
class Z:                                   # complex numbers over the ring
    def __init__(s,a,b=0): s.a,s.b=a,b
    def __add__(s,o): return Z(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Z(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Z(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    def c(s): return Z(s.a,-s.b)
re=lambda q: Z(q+O,O); I=Z(O,one); D=lambda s,t:s[0]*t[0]+s[1]*t[1]+s[2]*t[2]; Cr=lambda s,t:(s[1]*t[2]-s[2]*t[1],s[2]*t[0]-s[0]*t[2],s[0]*t[1]-s[1]*t[0])
g=X.get; a,ri,tau,w,gg,h=(g(k) for k in ('a','ri','tau','w','g','h')); al=6*ri-a-tau; T=a*tau
# --- as printed
be=[Z(g('b'+i),g('z'+i)) for i in '123']; pi=[Z(g('p'+i),-g('u'+i)) for i in '123']; ka=[Z(g('q1'),g('l1')),Z(g('q2'),g('l2')),Z(O,O)]; c=[g('c'+i) for i in '123']; n=[re(O),re(O),re(one)]; bar=lambda v:[q.c() for q in v]
A,B,PK=Cr([re(q) for q in c],be),Cr(n,pi),Cr(pi,bar(ka)); r=[]
for i in range(3): e=re(al)*be[i]+I*A[i]-(re(gg)*pi[i]-I*re(tau)*B[i]+I*re(w)*ka[i]); r+=[e.a,e.b,h*c[i]+(w*tau if i==2 else O)-PK[i].a]
r.append(D(be,bar(ka)).b-(al*w-h*gg)); e=D(be,be)-D(pi,pi)-D(ka,ka); r+=[e.a,e.b]; k2,p2,c2=D(ka,bar(ka)).a,D(pi,bar(pi)).a,sum(x*x for x in c); r.append(h*h-10-w*w-k2)
for i in range(3):
    for j in range(i,3): r.append((be[i]*be[j].c()+ka[i]*ka[j].c()-pi[i]*pi[j].c()).a-c[i]*c[j]+((8+c2-(T+tau*tau if i<2 else 0)) if i==j else 0))
t4=4+T+p2+k2+tau*tau+gg*gg+w*w; r.append(2*T+2*tau*tau-26-gg*gg-k2-c2-12*tau*ri+36*ri*ri); r.append(al*gg+D(be,bar(pi)).a+h*w-c[2]*tau+t4); printed=[red(p) for p in r]
# --- the equations of charts.py; beta_+ = A, conj(beta_-) = B and so on
v={k:ch.V(k) for k in NM}; C=ch.Cx; f=dict(tau=v['tau'],cn=v['c3'],g=v['g'],w=v['w'],h=v['h'],aa=v['a'],ri=v['ri'],C=C(v['c1'],v['c2']),bn=C(v['b3'],v['z3']),P=C(v['p3'],-v['u3']),A=C(v['b1']-v['z2'],v['b2']+v['z1']),B=C(v['b1']+v['z2'],v['b2']-v['z1']),
    p=C(v['p1']+v['u2'],v['p2']-v['u1']),q=C(v['p1']-v['u2'],v['p2']+v['u1']),k=C(-v['l1']-v['q2'],v['q1']-v['l2']),m=C(-v['l1']+v['q2'],-v['q1']-v['l2'])); charge=[]
for e in ch.eqs(f):
    p=O
    for (_,vs),x in e.items():
        y=one*fmpq(x.numerator,x.denominator)
        for k in vs: y=y*X[k]
        p=p+y
    charge.append(red(p))
# --- all ten-dimensional equations
def tendim(s4,sT):
    z=dict(X); z['al']=al; F,H,F2,F4,j=L.normal_form(z); q=residuals(6,4,{k:y*one for k,y in F.items() if k[1]<k[2]},one,H,{0:{},2:F2,4:F4},[(4,{(4,4):1},'O4',t4),(6,{(1,1):1,(2,2):1,(3,3):1},'D6',-sT*T)],fmpq(1,2))
    q[('BI',4,5,6)]=q.get(('BI',4,5,6),0)+T; k=('BI',1,2,3,5,6); q[k]=q.get(k,0)-s4*t4; return [y for y in (red(y) for y in q.values()) if y]
s1=(rank(printed),rank(charge),rank(printed+charge)); print('ranks: printed, charge components, together',s1); S=[]
for s4,sT,t in ((1,1,''),(-1,1,'control: sign of t4 in the Bianchi identity'),(1,-1,'control: sign of T in the Einstein equations')): td=tendim(s4,sT); S.append((rank(td),rank(printed+td))); print('ranks: ten-dimensional (%d residuals), together with the printed ones'%len(td),S[-1],t)
print('RESULT for every a: printed equations and charts: same span over Q: %s | printed equations and all ten-dimensional equations: same span over Q: %s | controls differ: %s'%(s1==(21,21,21),S[0]==(21,21),S[1][1]>21 and S[2][1]>21))
