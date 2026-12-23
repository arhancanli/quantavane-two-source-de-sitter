"""Theorem 24.  Part 1, exact fractions at random points off the solution set: the nine equations of the symmetric sector are all equations of program A there; the two-form that commutes with the rotations is the general one
(argument in the paper); the vector a in F4 for det Q not 0.  Part 2, exact identities of rational functions: the short equations and the identities used in the proof, with multipliers.
Part 3, floating point with 60 digits: a solution with T > 0 and Lambda = -1 in the same sector, in programs A and B (control: the reduction keeps true solutions; the theorem needs Lambda >= 0)."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from matrix_form import *; import equations_b as EB, flint
random.seed(24); h2=Fr(1,2); z=Fr(0); cnt=bad=0
def nine(q1,q,p1,p,F,be,u,v,T,t,L):
    rho=u*u/(F*p1); y=be*be/p; al=q*q/p; B=q1*q1/p; K1=q1*q1*p1/p**2; m=q1**2*(2*v-u)**2/(F*p*p); ht=u+2*v-t
    return dict(BI=2*q*be/p*(1+rho), e1=F-6*L-T-ht**2/F-m-2*rho*al-2*y, e2=t-4*L-T-F-F*rho-2*v*v/p-2*rho*y-2*y, I1=p1+K1-(2*L+T+rho*(F+2*al)+2*y), II=p-B-al-K1+4*q1*q/p-(2*L+T+v*v/p+rho*y+m+rho*al+y),
      III=p+2*q1+B-al-(4*L+T+rho*al+y*(1+rho)+v*v/p), IV=p1+p+4*q-B+al-(8*L+T+m+rho*al+3*y+v*v/p+rho*y+F*rho), H11=ht-B*(2*v-u)/p+(u/p1)*(2*al+F-2*y), H22=ht+B*(2*v-u)/p+F*v/p)
def point(q1,q,B1,B2,F0,be,u,v,t):
    w=u*be/(F0*B1); D=B1*B2*B2; c=be*D/B2**2; o=0*q; f=fields([[B1,o,o],[o,B2,o],[o,o,B2]],[[q1,o,o],[o,q,o],[o,o,q]],[[u,o,o],[o,v,-w],[o,w,v]],[[o,o,o],[o,o,-c],[o,c,o]],o,F0,t); return f[:3]
for _ in range(12):
    q1,q,F0,be,u,v,T,t,L=[rnd() for _ in range(9)]; B1,B2=abs(rnd()),abs(rnd()); f,H,Fs=point(q1,q,B1,B2,F0,be,u,v,t); src=sources(t,T,[Fr(1),z,z]); X=nine(q1,q,B1**2,B2**2,F0**2,be,u,v,T,t,L); E,_r=einstein(f,H,Fs,src,h2); o=EA.residuals(6,4,f,L,H,Fs,src,h2)
    n=sum(EA.ip(EA.form(F),EA.form(F)) for F in Fs.values()); zs=[t-T-4*L-n-X['e2'],2*E[1,1]-X['I1']+X['e2']/2,2*E[2,2]-X['II']+X['e2']/2,2*E[3,3]-X['II']+X['e2']/2,-E[4,4]-X['III']+X['e1']/2+X['e2']/4,-2*E[5,5]-X['IV']+X['e1']+X['e2']/2,-2*E[6,6]-X['IV']+X['e1']+X['e2']/2]
    zs+=[E[i,j] for i in range(1,7) for j in range(i+1,7)]+[3*t-T+2*EA.ip(EA.form(H),EA.form(H))-sum((5-i)*EA.ip(EA.form(F),EA.form(F)) for i,F in Fs.items())+2*X['e1']-3*X['e2']]
    P=[B1,B2,B2]; zs+=[-o[('eH',a+1,i+4)]/P[a]-(0 if a!=i else (X['H11'] if a==0 else X['H22'])/F0) for a in r3 for i in r3]+[v_ for K,v_ in o.items() if K[0]=='eH' and not(K[1]<4<=K[2])]
    zs+=[v_ for K,v_ in o.items() if K[0] in ('J','tr','dH','eC')]+[v_-(t if K==('BI',4,5,6) else -X['BI'] if K==('BI',1,2,3,5,6) else 0) for K,v_ in o.items() if K[0]=='BI']; bad+=sum(x!=0 for x in zs); cnt+=len(zs)
print('part 1: nine equations against program A and the Einstein equation of the paper:',cnt,'numbers at 12 points, not zero:',bad); a_ok=True
for _ in range(20):          # G = [a] Q^-1, a = sig cof(Q)d/det(P)^(1/2) + lam d, eps(Q chi0) = -sig T det(P)^(1/2) d  =>  <G, chi0 M - M chi0> = T d.Md for M = Q^-1 S, S antisymmetric
    B=mat(); Q=lc((1,B),(1,tp(B))); s_=mat(); D,T,lam=rnd(),rnd(),rnd(); sig=random.choice((-1,1)); a,b=rnd(),rnd(); n=1+a*a+b*b; d=[2*a/n,2*b/n,(a*a+b*b-1)/n]
    if det3(Q)==0: continue
    Qi=inv3(Q); cd=vec(cof(Q),d); av=[sig*x/D+lam*y for x,y in zip(cd,d)]; G=mm([[sum(eps(i,j,k)*av[k] for k in r3) for j in r3] for i in r3],Qi); Yv=[-sig*T*D*x for x in d]; Y=[[s_[i][j]+s_[j][i]+h2*sum(eps(i,j,k)*Yv[k] for k in r3) for j in r3] for i in r3]; c0=mm(Qi,Y)
    S=mat(); M=mm(Qi,lc((1,S),(-1,tp(S)))); C=lc((1,mm(c0,M)),(-1,mm(M,c0))); a_ok&=sum(G[i][j]*C[i][j] for i in r3 for j in r3)==T*dot(d,vec(M,d))
print('        vector a of F4 for det Q not 0, 20 random matrices:',a_ok)
# ---------- part 2
class Rat:
    ctx=None
    def __init__(s,n,d=None): s.n=n; s.d=d if d is not None else Rat.ctx.constant(1)
    @staticmethod
    def c(x): return x if isinstance(x,Rat) else Rat(Rat.ctx.constant(x)) if isinstance(x,(flint.fmpq,int)) else Rat(x)
    def red(s): g=s.n.gcd(s.d); return Rat(s.n//g,s.d//g) if not g.is_one() else s
    def __add__(s,o): o=Rat.c(o); return Rat(s.n*o.d+o.n*s.d,s.d*o.d).red()
    __radd__=__add__
    def __neg__(s): return Rat(-s.n,s.d)
    def __sub__(s,o): return s+(-Rat.c(o))
    def __rsub__(s,o): return Rat.c(o)-s
    def __mul__(s,o): o=Rat.c(o); return Rat(s.n*o.n,s.d*o.d).red()
    __rmul__=__mul__
    def __truediv__(s,o): o=Rat.c(o); return Rat(s.n*o.d,s.d*o.n).red()
    def __rtruediv__(s,o): return Rat.c(o)/s
    def __pow__(s,e): return Rat(s.n**e,s.d**e)
nm='k n q p p1 F U V L r g a b P s w'.split(); Rat.ctx=flint.fmpq_mpoly_ctx.get(nm,flint.Ordering.lex); k,n,q,p,p1,F,U,V,L,r_,g_,a_,b_,P_,s_,wm=[Rat(x) for x in Rat.ctx.gens()]; fail=0; nid=0
def zero(name,x):
    global fail,nid
    ok_=x.n.is_zero(); nid+=1; fail+=not ok_; ok_ or print('FAILED',name)
q1=-k*p; be=n*q; u=U*p1; v=V*p; rho=u**2/(F*p1); al=q*q/p; T=2*q*be/p*(1+rho); t=u+2*v+F*(V+k*(k*(2*p*V-p1*U)/F))      # n = beta/q; t from H22 = 0, that is H = V+kr
X=nine(q1,q,p1,p,F,be,u,v,T,t,L); Hh=-(u+2*v-t)/F; g=L/F; P=p/F; s=p1/F; a=(L-q*(1+k))/F; b=n*a; qh=q/F; r=k*(2*p*V-p1*U)/F; C=4*(b+rho*a)/(1+rho); Re=(1+rho)*(1+n)*al-2*a*F; w=2*(n+rho)/(1+rho)*Re
zero('H22',X['H22']); zero('(e1)',X['IV']-X['I1']-X['II']-2*Re); zero('(e2)',4*a*F-T-2*(1+rho)*al+2*Re); zero('(e)',(1+rho)*(a+b)*qh**2-2*P*a**2-Re*a*P/F); zero('(a)',(V-U+2*k*r-4*U*(a-b)/(1+rho))-(-X['H11']/F+2*U*(1-n)/(1+rho)*Re/F))
EV=1-Hh**2-r**2-6*g-C; EI=s*(1+k*k-U*U)-2*g-C; EE=s*U*(1-U)+2*P*V*(1-V)-(1-Hh)-4*g-4*b; ED=P*((1-k)**2-V*V)-4*g-2*a-2*b; EA_=k*k*s+r*r+4*k*qh-2*g-2*k*(1-k)*P
zero('(V)',F*EV-(X['e1']+w)); zero('(I)',F*EI-(X['I1']+w)); zero('(D)',F*ED-(X['III']+(1+n)*Re)); zero('(A)',F*EA_+X['II']-X['III']); zero('(E)',F*EE-(X['e2']+2*n*Re))
rh=s_*U*U; Hh=V+k*r_; C_=4*(b_+rh*a_)/(1+rh); x_=(g_-a_)/(1+k); ea=V-U+2*k*r_-4*U*(a_-b_)/(1+rh); eI=s_*(1+k*k-U*U)-2*g_-C_; eE=s_*U*(1-U)+2*P_*V*(1-V)-(1-Hh)-4*g_-4*b_; eD=P_*((1-k)**2-V*V)-4*g_-2*a_-2*b_
eA=k*k*s_+r_**2+4*k*x_-2*g_-2*k*(1-k)*P_; er=r_-k*(2*P_*V-s_*U); eV=1-Hh**2-r_**2-6*g_-C_; G=(2*g_*(1-k)+4*k*a_)/(1+k); K=k*s_; Wf=lambda U,V,r:1-k+2*k*k+U*(1-k)-k*V-2*k*U*r; W=Wf(U,V,r_)
zero('(S)',(K*((1-U)**2+k*k-2*k*U*r_)-((1-V)*(r_-k)+k*k*r_-2*g_*k))-(-k*(eE-(eI-s_*U*ea))-(1-V)*er)); zero('(R)',(2*k*P_*(1-k-V)-(K*(k-U)-r_*(1-r_)-G))-(-eA+er))
zero('(J)',(K*W+(1-k+V)*(r_*(1-r_)+G)+6*g_*k+4*a_*k)-(k*(eI-s_*U*ea)-2*k*eD+(1-k+V)*(-eA+er))); zero('(C)',(2*k*P_-4*x_-2*g_-4*b_-s_*(1-U)**2-2*P_*(1-V)**2-(1-Hh)**2)-(2*eE-2*eD-eI+eV+eA))
zero('W at V=1-k, r=1',Wf(U,1-k,1)-(1-2*k+3*k*k+U*(1-3*k))); zero('W at V=1-k, r=1/2, U=-w',Wf(-wm,1-k,flint.fmpq(1,2))-((1-2*k)*(1-wm)+3*k*k)); print('part 2: identities of rational functions',nid,', failures',fail)
# ---------- part 3
from mpmath import mp,mpf,matrix,lu_solve,sqrt; mp.dps=60
def eqs(x):
    k,U,V,r,g,a,b,P,s=x; Hh=V+k*r; rho=s*U*U; C=4*(b+rho*a)/(1+rho); q=(g-a)/(1+k)
    return [1-Hh*Hh-r*r-6*g-C, s*(1+k*k-U*U)-2*g-C, V-U+2*k*r-4*U*(a-b)/(1+rho), s*U*(1-U)+2*P*V*(1-V)-(1-Hh)-4*g-4*b, P*((1-k)**2-V*V)-4*g-2*a-2*b, k*k*s+r*r+4*k*q-2*g-2*k*(1-k)*P, r-k*(2*P*V-s*U),(1+rho)*(a+b)*q*q-2*P*a*a]
x=[mpf(repr(i)) for i in (.07427,.6392,.5658,.05165,-.2455,.5108,.5656,2.181,2.772)]
for _ in range(12):
    f=eqs(x); J=matrix(8,8); e=mpf(10)**-30
    for j in range(8): y=list(x); y[j+1]+=e; fy=eqs(y); [J.__setitem__((i,j),(fy[i]-f[i])/e) for i in range(8)]
    dx=lu_solve(J,-matrix(f)); x=[x[0]]+[x[j+1]+dx[j] for j in range(8)]
k,U,V,r,g,a,b,P,s=x; L=mpf(-1); F=L/g; p=P*F; p1=s*F; q=(g-a)/(1+k)*F; q1=-k*p; be=b/a*q; T=4*a*b/(a+b)*F; u=U*p1; v=V*p; t=u+2*v+F*(V+k*r); f,H,Fs=point(q1,q,sqrt(p1),sqrt(p),sqrt(F),be,u,v,t); big=[]
for M_ in (EA,EB):
    o=M_.residuals(6,4,f,L,H,Fs,sources(t,T,[mpf(1),mpf(0),mpf(0)]),mpf(1)/2); o={K:abs(v_) for K,v_ in o.items()}; ks=[K for K in o if K[0]=='BI' and abs(o[K]-(t if len(K)==4 else T))<mpf(10)**-40]; big.append(max(v_ for K,v_ in o.items() if K not in ks)); print('part 3: Lambda = -1, T = %s, t = %s, equations %d, source components %s, largest residual of the others %s'%(mp.nstr(T,8),mp.nstr(t,8),len(o),ks,mp.nstr(big[-1],2)))
print('RESULT nine equations exact:',bad==0 and a_ok,'| identities exact:',fail==0,'| control with Lambda < 0 and T > 0 is a solution:',max(big)<mpf(10)**-50 and T>0)
