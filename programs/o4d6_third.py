"""Theorem 34: the third solution with O4-planes and D6-branes, a = 253/50.
1. The 21 reduced equations and all residuals of program A (equations_a.py) span the same space of polynomials, exact over Q.   2. Krawczyk test in ball arithmetic.
3. Invariants of the solution and a negative second derivative of the potential, in balls.   4. The criterion of Theorem 33 fails at this point for every tilt."""
import os
from fractions import Fraction as Fr
from flint import fmpq,fmpq_mat,arb,arb_mat,ctx,fmpq_mpoly_ctx,Ordering
from equations_a import residuals
import o4d6_lib as L
from o4d6_lib import *
A=Fr(253,50); NAMES=['tau','c1','c3','b1','b2','b3','z1','z2','z3','p1','p2','p3','u1','u2','q1','q2','l1','l2','w','g','h']
# the direction of the instability, rounded: dilaton, metric, B = e^4 ^ (...), RR axions
DIR=dict(d='1',h={'11':'-0.0645','22':'-0.2792','33':'-0.1922','44':'0.0746','55':'-0.5271','66':'-0.4215','12':'-0.0469','13':'-0.0126','15':'0.0062','16':'-0.0013','23':'-0.0171','25':'0.0172','26':'0.0470','35':'-0.0030','36':'0.0246','56':'0.0442'},
 B={'41':'-0.0043','42':'0.0290','43':'-0.0391','45':'-0.0371','46':'-0.0038'},C={'4':'0.0147','123':'-0.1327','126':'0.0293','136':'0.0812'})
def reduced(x,a,ia,change=0):
    """the 21 equations of Section 18, La=1, gauge c2=u3=0"""
    v=dict(zip(NAMES,x)); g_=v.get; O=0*x[0]; tau,w,g,h=(g_(k) for k in ('tau','w','g','h')); al=6*ia-a-tau; T=a*tau
    b,z,p=([g_(k+i) for i in '123'] for k in 'bzp'); y=[-g_('u1'),-g_('u2'),O]; q=[g_('q1'),g_('q2'),O]; l=[g_('l1'),g_('l2'),O]; c=[g_('c1'),O,g_('c3')]       # beta=b+iz, pi=p+iy, kappa=q+il
    X=lambda s,t:(s[1]*t[2]-s[2]*t[1],s[2]*t[0]-s[0]*t[2],s[0]*t[1]-s[1]*t[0]); D=lambda s,t:s[0]*t[0]+s[1]*t[1]+s[2]*t[2]; cb,cz,pq,yl=X(c,b),X(c,z),X(p,q),X(y,l); n=[O,O,O+1]; np_,ny=X(n,p),X(n,y); r=[]
    for i in range(3): r+=[al*b[i]-cz[i]-g*p[i]-tau*ny[i]+w*l[i],al*z[i]+cb[i]-g*y[i]+tau*np_[i]-w*q[i]]
    for i in range(3): r.append(h*c[i]+w*tau*n[i]-pq[i]-yl[i])
    r+=[D(z,q)-D(b,l)-al*w+h*g,D(b,b)-D(z,z)-D(p,p)+D(y,y)-D(q,q)+D(l,l),D(b,z)-D(p,y)-D(q,l)]; c2,s=D(c,c),T+tau*tau; k2=D(q,q)+D(l,l)
    for i in range(3):
        for k in range(i,3): r.append(b[i]*b[k]+z[i]*z[k]+q[i]*q[k]+l[i]*l[k]-p[i]*p[k]-y[i]*y[k]-c[i]*c[k]+((8+c2-s) if i==k else 0)+(s if i==k==2 else 0))
    t4=4+T+D(p,p)+D(y,y)+k2+tau*tau+g*g+w*w; r+=[h*h-10-w*w-k2-change,2*T+2*tau*tau-26-g*g-k2-c2-12*tau*ia+36*ia*ia,al*g+D(b,p)+D(z,y)+h*w-c[2]*tau+t4]
    return r
def full(x,a,ia,conv): v=dict(zip(NAMES,x)); O=0*x[0]; v.update(a=O+conv(a),al=6*ia-a-v['tau'],c2=O,u3=O); return v
# 1. span, exact
R=fmpq_mpoly_ctx.get(tuple(NAMES),Ordering.degrevlex); x=R.gens(); a,ia=fmpq(253,50),fmpq(50,253); one=x[0]*0+1; v=full(x,a,ia,lambda q:q); L.HALF=fmpq(1,2); f,H,F2,F4,j=normal_form(v); T=a*x[0]; t4=4+T+dot(F2,F2)+dot(F4,F4)
def tenD(sg):
    r=residuals(6,4,{k:q*one for k,q in f.items() if k[1]<k[2]},one,H,{0:{},2:F2,4:F4},[(4,{(4,4):1},'O4',t4),(6,{(1,1):1,(2,2):1,(3,3):1},'D6',-T)],fmpq(1,2))
    r[('BI',4,5,6)]=r.get(('BI',4,5,6),0)+T; k=('BI',1,2,3,5,6); r[k]=r.get(k,0)+sg*t4; return [q for q in r.values() if q!=0]
def rank(pp):
    ms={}; rows=[[(ms.setdefault(m,len(ms)),c) for m,c in q.terms()] for q in pp]; M=fmpq_mat(len(pp),len(ms))
    for i,r in enumerate(rows):
        for k,c in r: M[i,k]=c
    return M.rank()
red=reduced(x,a,ia); sg=1 if rank(red+tenD(1))==21 else -1; td=tenD(sg); ranks=(rank(red),rank(td),rank(red+td)); wrong=rank(reduced(x,a,ia,1)+td); same=ranks==(21,21,21)
print('residuals of program A',len(td),'| ranks: reduced, ten-dimensional, together',ranks,'| control, one constant changed: together',wrong)
# 2. Krawczyk
ctx.prec=300; B=lambda q: arb(q.numerator)/q.denominator; ab,iab=B(A),B(1/A); c={l.split('=')[0]:Fr(l.split('=')[1]) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'o4d6_third_point.txt')) if '=' in l and l[0]!='#'}
def jac(x):
    M=[[None]*21 for _ in range(21)]
    for k in range(21):                                                  # all equations are quadratic: this difference is the exact derivative
        u,w=list(x),list(x); u[k]=u[k]+1; w[k]=w[k]-1; fu,fw=reduced(u,ab,iab),reduced(w,ab,iab)
        for i in range(21): M[i][k]=(fu[i]-fw[i])/2
    return M
mid=lambda M: arb_mat([[e.mid() for e in r] for r in M]); x0=[B(c[k]) for k in NAMES]
for _ in range(7): dx=mid(jac(x0)).solve(arb_mat([[e] for e in reduced(x0,ab,iab)])); x0=[(x0[i]-dx[i,0]).mid() for i in range(21)]
Y=mid(jac(x0)).inv(); Y=arb_mat([[Y[i,k].mid() for k in range(21)] for i in range(21)]); rad=arb(2)**-100
def krawczyk(x0,change=0):
    X=[e+arb(0,rad) for e in x0]; YF=Y*arb_mat([[e] for e in reduced(x0,ab,iab,change)]); J=Y*arb_mat(jac(X)); ok=True
    for i in range(21): k=-YF[i,0]+sum((((1 if i==m else 0)-J[i,m])*arb(0,rad) for m in range(21)),arb(0)); ok&=bool(k.abs_upper()<rad)
    return ok,X
cert,X=krawczyk(x0); bad,_=krawczyk(x0,arb(10)**-20)
# 3. invariants, instability
L.HALF=arb(1)/2; v=full(X,ab,iab,lambda q:q); f,H,F2,F4,j=normal_form(v); T=ab*v['tau']; t4=4+T+dot(F2,F2)+dot(F4,F4); om2=-ab*v['al']; ratio=v['h']**2/t4; s2=ab*ab/2; sgn=bool(t4>0) and bool(T>0) and bool(om2>0)
q=lambda s: B(Fr(s)); h=sym({k:q(s) for k,s in DIR['h'].items()}); Bf,Cf=form({k:q(s) for k,s in DIR['B'].items()}),form({k:q(s) for k,s in DIR['C'].items()}); V0,V1,V2=potential((f,H,F2,F4,t4,[(T,j)]),(q('1'),h,Bf,Cf))
kin=2+sum((e*e for e in h.values()),arb(0))+(dot(Bf,Bf)+dot(Cf,Cf))/2; mass=V2/kin; unstable=bool(mass<-4.0886) and bool(V0.contains(1)) and bool(V1.contains(0))
print('certified zero',cert,'| control, a shifted equation:',bad,'| V',V0.str(8),"V'",V1.str(3),'| V\'\'/kinetic',mass.str(12))
print('t4',t4.str(14),' t6',(-T).str(14),' alpha',v['al'].str(14),' omega^2',om2.str(12),' |S|^2',s2.str(8),' |C|^2/t4',ratio.str(12),' t4/(omega |C|)',(t4/(om2.sqrt()*v['h'])).str(8))
# 4. the criterion of Theorem 33: smallest C(M,N), a quadratic function that is a sum of squares
E8=[[arb(int(i==k)) for i in range(8)] for k in range(8)]; F=lambda y: tilt_form(v,list(y[:4]),list(y[4:]))[0]; pl=lambda p,q:[r+s for r,s in zip(p,q)]; mi=lambda y:[-r for r in y]; c0=F([arb(0)]*8); fp=[F(e) for e in E8]; fm=[F(mi(e)) for e in E8]
b=arb_mat([[(p-m)/4] for p,m in zip(fp,fm)]); Am=arb_mat([[(fp[i]+fm[i])/2-c0 if i==k else (F(pl(E8[i],E8[k]))-fp[i]-fp[k]+c0)/2 for k in range(8)] for i in range(8)]); y=Am.solve(-b); Cm=c0+sum((b[i,0]*y[i,0] for i in range(8)),arb(0)); J=12/(8+Cm)+12/(ab*ab)
print('smallest C(M,N)',Cm.str(10),' 12 (1/G + 1/a^2) =',J.str(10))
print('RESULT same span over Q: %s | control differs: %s | certified zero of the 21 equations, radius 2^-100: %s | control has none: %s | t4>0>t6 and e(2)+R^3: %s | |C|^2/t4 in (0.3055,0.3056): %s | mass^2 below -4.0886 V: %s | Theorem 33 does not apply: %s'%(same,wrong>21,cert,not bad,sgn,bool(ratio>0.3055) and bool(ratio<0.3056),unstable,bool(J<1)))
