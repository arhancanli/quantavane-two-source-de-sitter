"""Section 14: the constants at the point of Section 4, in ball arithmetic, and the exponents of the rescaling.  Lam=1, units 2 pi l_s=1.
c(theta): g_s >= c n_1 l (Proposition 14); 1/c: Proposition 17; X(theta): l V_K <= X/m_2 (Proposition 18); (theta/4 om)^2 t4: Theorem 16; t4 L5^2.
Range of g'' n_1 without D4-branes: (r(S)+ (F/om)^2 S^2/r(S))/c with r=sqrt(1+(om^2/|a|^2-1)S^2), S=sin; increasing in S, so the ends are S=0 and S=1."""
from flint import arb,ctx
from fractions import Fraction as Fr
ctx.prec=200; P={}
for l in open('torus_point60.txt'): a,b=l.split('='); P[a.strip()]=arb(b.strip())+arb(0,1)*arb(10)**-20
al,nu,c,k,q,t4,T=(P[a] for a in ('al','nu','c','k','q','t4','T')); pi=arb.pi(); om=(-al*nu).sqrt(); va=(nu*nu+c*c).sqrt(); ka=t4/(om*abs(k)*va); r=om/va; ok=[]
def show(n,v,lo,hi): good=bool(v>arb(lo)) and bool(v<arb(hi)); ok.append(good); print('%-58s %s   between %s and %s: %s'%(n,v.str(10),lo,hi,good))
s3=arb(3).sqrt(); s2=arb(2).sqrt(); Y=T*abs(q)/(om*k*k*abs(nu)); C={}
for nm,th,s,ar in (('pi/3',pi/3,1+1/s3,s3/2),('pi/2',pi/2,1+1/s2,arb(1)),('2pi/3',2*pi/3,arb(2),s3/2),('2pi',2*pi,arb(2),None)):
    C[nm]=ka*th/16/s; lo,hi={'pi/3':('0.5556','0.5557'),'pi/2':('0.7700','0.7701'),'2pi/3':('0.8763','0.8765'),'2pi':('2.6292','2.6293')}[nm]; show('theta='+nm+': c',C[nm],lo,hi)
    if ar is not None: show('   constant in l V_K <= X/m_2',Y*th*ar*r/C[nm]**2,*{'pi/3':('6.21','6.23'),'pi/2':('5.60','5.61'),'2pi/3':('4.99','5.01')}[nm])
    show('   (theta/4 omega)^2 t4',(th/(4*om))**2*t4,*{'pi/3':('0.717','0.718'),'pi/2':('1.61','1.62'),'2pi/3':('2.86','2.88'),'2pi':('25.83','25.84')}[nm])
show('theta=pi: (theta/4 omega)^2 t4',(pi/(4*om))**2*t4,'6.45','6.46'); show('1/c, theta=pi/3',1/C['pi/3'],'1.79','1.80'); show('1/c, theta=2pi',1/C['2pi'],'0.380','0.381')
Fa=(nu*P['F15']+c*P['F25'])/va; show('om/|a|',r,'1.314','1.3141'); show("g'/n_1 on the torus, smallest",C['2pi']/r,'2.00','2.01'); show("g''n_1 on the torus, smallest",1/C['2pi'],'0.380','0.381'); show("g''n_1 on the torus, largest",(r+(Fa/om)**2/r)/C['2pi'],'0.595','0.596'); show("largest g'|C0'|",abs(Fa)/om/r,'0.437','0.438')
show('smeared |F4|^2/t4',(t4-T-4-sum(P['F'+a]**2 for a in ('15','25','35','16','26','36'))-q*q*(c*c+nu*nu))/t4,'0.465','0.467'); show('t4 L5^2, theta=2pi',t4*(2*pi/om)**2,'413.3','413.4'); show('L5 Lam^(1/2), theta=2pi',2*pi/om,'0.919','0.920'); show('t4 L5^2/32',t4*(2*pi/om)**2/32,'12.91','12.92')
F5=[P['F36'],-P['F26'],nu*q]; f5=[P['F25'],P['F35']]; show('F2(e5,.) on the kernel of F2 on K, modulus',abs(F5[0]*f5[0]+F5[1]*f5[1]),'4.38','4.39')
e=dict(l=-1,l4=1,k=1,shift=1,lam=-1,g=1,L5=1); X=lambda **p: Fr(sum(e[a]*v for a,v in p.items()),2)      # exponents of j
lst=dict(n1=X(lam=1,k=3),h=X(lam=1,L5=1,k=2),h_shift=X(lam=1,shift=1,k=2),m=X(lam=1,k=2,g=-1),phi=X(lam=1,L5=1,k=1,g=-1),phi_shift=X(lam=1,shift=1,k=1,g=-1),s=X(lam=1,l=1,l4=1,k=2,g=-1),psi=X(lam=1,l=1,l4=1,L5=1,k=1,g=-1),N=X(lam=2,L5=1,l4=1,k=1,g=-1),Q=X(lam=2,L5=1,l=1,k=3,g=-1))
gp=X(g=1,l=-1); dual=dict(dual_circle=-X(l=1)-gp/2,l4=X(l4=1)-gp/2,k=X(k=1)-gp/2,L5=X(L5=1)-gp/2); print('exponents of j:',{a:str(v) for a,v in lst.items()},"g'",gp,'lengths in the S-dual frame',{a:str(v) for a,v in dual.items()})
ok.append(all(lst[a]==(1 if a in ('n1','h','h_shift') else 0) for a in lst) and gp==1 and not any(dual.values())); print('RESULT constants as printed: %s | rescaling: %s'%(all(ok[:-1]),ok[-1]))
