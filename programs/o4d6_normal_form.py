"""Section 18: the 21 printed equations of the normal form, with c2 and u3 free, written with complex vectors as in the paper, against all residuals of program A (equations_a.py).
At four rational values of a both span the same space of polynomials, exact over Q.  Control: with the other sign of the t4 term they do not."""
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
from equations_a import residuals
import o4d6_lib as L
from o4d6_lib import *
L.HALF=fmpq(1,2); NM=[k for k in FIELDS if k not in ('a','al')]; R=fmpq_mpoly_ctx.get(tuple(NM),Ordering.degrevlex); X=dict(zip(NM,R.gens())); one=X['g']*0+1; O=X['g']*0
def rank(pp):
    ms={}; rows=[[(ms.setdefault(m,len(ms)),c) for m,c in q.terms()] for q in pp]; M=fmpq_mat(len(pp),len(ms))
    for i,r in enumerate(rows):
        for k,c in r: M[i,k]=c
    return M.rank()
class Z:
    def __init__(s,a,b): s.a,s.b=a,b
    def __add__(s,o): return Z(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Z(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Z(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    def c(s): return Z(s.a,-s.b)
re=lambda q: Z(q+O,O); I=Z(O,one); D=lambda s,t:s[0]*t[0]+s[1]*t[1]+s[2]*t[2]; Cr=lambda s,t:(s[1]*t[2]-s[2]*t[1],s[2]*t[0]-s[0]*t[2],s[0]*t[1]-s[1]*t[0])
ok=[]; ctl=[]
for a in (fmpq(253,50),fmpq(7,2),fmpq(-31,9),fmpq(22,3)):
    g=X.get; tau,w,gg,h=g('tau'),g('w'),g('g'),g('h'); al=6/a-a-tau; T=a*tau; be=[Z(g('b'+i),g('z'+i)) for i in '123']; pi=[Z(g('p'+i),-g('u'+i)) for i in '123']; ka=[Z(g('q1'),g('l1')),Z(g('q2'),g('l2')),Z(O,O)]; c=[g('c'+i) for i in '123']; n=[re(O),re(O),re(one)]; cc=[re(q) for q in c]; bar=lambda v:[q.c() for q in v]
    A,B,PK=Cr(cc,be),Cr(n,pi),Cr(pi,bar(ka)); r=[]
    for i in range(3): e=re(al)*be[i]+I*A[i]-(re(gg)*pi[i]-I*re(tau)*B[i]+I*re(w)*ka[i]); r+=[e.a,e.b,h*c[i]+(w*tau if i==2 else O)-PK[i].a]
    r.append(D(be,bar(ka)).b-(al*w-h*gg)); e=D(be,be)-D(pi,pi)-D(ka,ka); r+=[e.a,e.b]; k2,p2,c2=D(ka,bar(ka)).a,D(pi,bar(pi)).a,c[0]*c[0]+c[1]*c[1]+c[2]*c[2]; r.append(h*h-10-w*w-k2)
    for i in range(3):
        for j in range(i,3): r.append((be[i]*be[j].c()+ka[i]*ka[j].c()-pi[i]*pi[j].c()).a-c[i]*c[j]+((8+c2-(T+tau*tau if i<2 else 0)) if i==j else 0))
    r.append(2*T+2*tau*tau-26-gg*gg-k2-c2-12*tau/a+36/a/a); t4=4+T+p2+k2+tau*tau+gg*gg+w*w; r.append(al*gg+D(be,bar(pi)).a+h*w-c[2]*tau+t4)
    v=dict(X); v.update(a=O+a,al=al); f,H,F2,F4,j=normal_form(v)
    q=residuals(6,4,{k:z*one for k,z in f.items() if k[1]<k[2]},one,H,{0:{},2:F2,4:F4},[(4,{(4,4):1},'O4',t4),(6,{(1,1):1,(2,2):1,(3,3):1},'D6',-T)],fmpq(1,2)); q[('BI',4,5,6)]=q.get(('BI',4,5,6),0)+T; k=('BI',1,2,3,5,6); td0=dict(q)
    for sg in (-1,1):
        z=dict(td0); z[k]=z.get(k,0)+sg*t4; td=[y for y in z.values() if y!=0]; s=(rank(r),rank(td),rank(r+td)); (ok if sg<0 else ctl).append(s==(21,21,21)); print('a =',a,'| ranks: printed, ten-dimensional, together',s,'' if sg<0 else '(control)')
print('RESULT the 21 equations are equivalent to all equations at four values of a: %s | control fails: %s'%(all(ok),not any(ctl)))
