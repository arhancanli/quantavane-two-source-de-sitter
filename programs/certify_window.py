# Certified sign of a positive average of Lorentzian 10j symbols over labels that ALL satisfy the five strict tetrahedron inequalities.
# T(p) = (2pi^2)^-4 int over x_2..x_5 in hyperbolic 3-space of prod K_{p_ij}(x_i,x_j), K_p = sin(p r)/(p sinh r).
# Labels: p13=p14=p15=a=b+delta, p23=p24=p25=b, p34=p35=p45=c, p12=p in (0,3b).  Strict iff delta<2c (all other inequalities are automatic).
# Average: E(p) = exp(-(p-p0)^2/2s^2) - exp(-(p+p0)^2/2s^2) > 0,  int_0^inf E(p) p (2pi^2)^4 T(p) dp = 4 pi sqrt(2 pi) s * S,
#          S = int_0^inf sinh r exp(-s^2 r^2/2) sin(p0 r) G(r) dr,  G(r) = trace of M(r)^3, M(r) = operator on the sphere with matrix
#          4 pi int W_r f_l f_l' Y_lm Y_l'm dx, W_r(x) = K_a(x_1,x) K_b(x_2,x), r = dist(x_1,x_2), f_l = f_l^c radial functions around x_1.
# If T>=0 on (0,3b) then S >= -J1*Q(n), n=(3b-p0)/s, Q = Gaussian tail, J1 >= int sinh r |G| dr. Certified: S + J1*Q(n) < 0.
# Addition theorem K_b(x_2,x) = sum (2q+1) f_q^b(r) f_q^b(d) P_q(cos): radial integrals J[q,l,l'] times angular integrals of P_q Y Y.
# All numbers are balls (python-flint arb). Bounds used, I_l = int f_l^2 dd = S_l/(2l+1), S_l = sum_{k>l} 1/(k^2+c^2):
#  |G| <= (4pi)^3 sum (2l+1) I_l^3/(ab)^3 (Hoelder for trace norms) and |G| <= (pi^3/(2c^2) Q(r))^(3/2)/(ab)^3, Q(r) = int dx/(sinh^2 d sinh^2 d');
#  cut q<=Lambda: ||M-M_Lambda||_2^2 <= pi^3/(2c^2) * 4pi/a^2 * sum_{q>Lambda} S_q^b f_q^b(r)^2;
#  cut l<=L=Lprime+Lambda: 2 ||P M_Lambda P||_3^3, P = projection on l>Lprime; region d<d0 by the trace norm, d>=d0 by |W| <= kappa/(ab sinh^2 d);
#  trapezoid rules: analytic in a strip, |f_l^p(x+iy)| <= e^{p|y|}/cos y * x/sinh x.
# usage: certify_window.py b delta c p0 s Lambda Lprime [budget] [expect=NEGATIVE | expect=NOT-NEGATIVE]
import sys,time
from fractions import Fraction as Fr
from flint import arb, arb_mat, ctx
t0=time.time()
def B(x): x=Fr(x); return arb(x.numerator)/arb(x.denominator)
def up(x): return arb(x.upper())
b_,de_,c_,p0_,s_=[Fr(x) for x in sys.argv[1:6]]; Lam=int(sys.argv[6]); Lp=int(sys.argv[7]); L=Lp+Lam; only='budget' in sys.argv; want=[x[7:] for x in sys.argv if x.startswith('expect=')]; CUT=Fr(33,5)
assert 0<=de_<2*c_ and 0<p0_<3*b_ and b_>0
HI=1200; LO=160; ctx.prec=LO
def phi(p,l1,x):                       # f_0..f_l1 of label p at x>0 (Fraction): upward recurrence in high precision
    ctx.prec=HI; p2=B(p*p); P=B(p); d=B(x); sh=d.sinh(); co=d.cosh()/sh; r=[(p2+k*k).sqrt() for k in range(l1+2)]
    f=[(P*d).sin()/(P*sh)]; f.append((co*f[0]-(P*d).cos()/sh)/r[1])
    for l in range(1,l1): f.append(((2*l+1)*co*f[l]-r[l]*f[l-1])/r[l+1])
    ctx.prec=LO; return [+v for v in f[:l1+1]]
def rho(p,l1,x):                       # sum_{l>l1} (2l+1) f_l(x)^2 = 1 - sum_{l<=l1}
    f=phi(p,l1,x); return up(abs(1-sum(((2*l+1)*v*v for l,v in enumerate(f)),arb(0))))
pi=arb.pi(); a_=b_+de_; a,b,c,p0,s=map(B,(a_,b_,c_,p0_,s_)); P=3*b
Stab=[pi/(2*c)/(pi*c).tanh()-1/(2*c*c)]                   # S_l^c = sum_{k>l} 1/(k^2+c^2), exact
for l in range(1,200): Stab.append(Stab[-1]-1/(l*l+c*c))
def finish(v):
    print('RESULT a=%s b=%s c=%s delta=%s, p12 in (0,%s): %s%s (%.0f s)'%(a_,b_,c_,de_,3*b_,v,', the 10j symbol is negative for some p12 in this interval; all five tetrahedron inequalities strict' if v=='NEGATIVE' else ', no negative value certified',time.time()-t0))
    sys.exit(1 if want and (v=='NEGATIVE')!=(want[0]=='NEGATIVE') else 0)
def Q3(n): return (n/arb(2).sqrt()).erfc()/2
Nc=sum((Stab[l]**3/(2*l+1)**2 for l in range(200)),arb(0))+arb(1)/(16*arb(199)**4)
Gmax=(4*pi)**3*Nc/(a*b)**3; HSc=(pi**3/(2*c*c)).sqrt()
def Qb(r): return 8*pi/r.sinh()*(-r).exp()*(r+1)/(r/2).tanh()   # int dx /(sinh^2 d sinh^2 d') <= this
# J1: cells, sinh increasing, bound of |G| decreasing; beyond r=12 the bound times sinh r is < its value at 12 times exp(-(r-12))
J1=arb(0); N=600
for i in range(N):
    r0=arb(12*i)/N; r1=arb(12*(i+1))/N; g=Gmax
    if i>=N//24: g2=(HSc**2*Qb(r0)).sqrt()**3/(a*b)**3; g=g2 if g2<Gmax else Gmax
    J1+=arb(12)/N*r1.sinh()*g
J1+=arb(12).sinh()*(HSc**2*Qb(arb(12))).sqrt()**3/(a*b)**3
n=(P-p0)/s; Etail=J1*Q3(n)
# r cut-off R (rational), trapezoid step k, strip y=1
R_=Fr(int(100*float(CUT)/float(s_)),100); k_=Fr(1,int((3*float(b_)+float(p0_)+float(s_)**2/2+45)/6.2)+1); K=int(R_/k_)+1; R_=K*k_; R=B(R_); k=B(k_)
def Wtail(r): return (1/(2*s*s)).exp()/2*(pi/2).sqrt()/s*((r-1/(s*s))*s/arb(2).sqrt()).erfc()   # >= int_r^inf sinh x exp(-s^2x^2/2) dx
E1=Gmax*Wtail(R)                                                         # |r|>R
Sb=(b/(Lam+1)).atan()/b; w3=Gmax**(arb(1)/3)
def etaf(x):                               # bound of ||M(r)-M_Lam(r)||_3 for r<=x (monotone while sinh^2 x (1+b^2)<(Lam+1)(Lam+2), else rho<=1)
    q=rho(b_,Lam,x) if B(x).sinh()**2*(1+b*b)<(Lam+1)*(Lam+2) else arb(1)
    return HSc/a*(4*pi*Sb/(2*Lam+3)*q).sqrt()
eta1=HSc/a*(4*pi*Sb/(2*Lam+3)).sqrt(); GamR=(w3+eta1)**3                  # |G_trunc(x)| <= GamR for real x
Gam=((pi**3/(2*c*c))*(4*pi/(a*a))*(pi/(2*b))*(Lam+1)).sqrt()**3           # |G_trunc(x+iy)| <= Gam e^{3by}/cos(y)^3
E2=2*GamR*Wtail(R)
E3=Gam*(3*b+p0+s*s/2).exp()/arb(1).cos()**3*(2*pi).sqrt()/s*(1/(2*s*s)).exp()/((2*pi/k).exp()-1)
# d0: f_l^c increasing on (0,d0) for l>Lp ; the best of several d0 is taken (each gives a valid bound)
far0=4*pi/(a*b)*(arb(1)/(16*arb(Lp)**4))**(arb(1)/3); cells=150; cl=[]; E4=arb(0)
for i in range(cells):
    x0=R_*i/cells; x1=R_*(i+1)/cells; r0=B(x0); r1=B(x1); si=p0*r1; w=(r1-r0)*r1.sinh()*(-(s*r0)**2/2).exp()*(si if si<1 else 1)
    eta=etaf(x1); m=w3+eta; E4+=w*3*m*m*eta; cl.append((w,r1,eta))
best=None
for t10 in range(20,81,5):
    dd=Fr(int(100*float(((arb((Lp+1)*(Lp+2))/(1+c*c)).sqrt()*10/t10).asinh())),100); d0=B(dd)
    if dd<=R_+Fr(1,20): continue
    assert d0.sinh()**2*(1+c*c)<(Lp+1)*(Lp+2)
    near=rho(c_,Lp,dd)*4*pi*(d0.cosh()-1)/a; e=sum((w*2*(near+far0*d0.sinh()/(d0-r1).sinh()+eta)**3 for w,r1,eta in cl),arb(0))
    if best is None or e<best[0]: best=(e,dd,near)
if best is None: print('no admissible d0 for these cut-offs'); finish('UNDECIDED')
E5,d0_,near=best
sc=(a*b)**3/(4*pi)**3*b*b                                                # printed in units (4 pi)^3/(ab)^3/b^2
f=lambda x:'%.2e'%float((x*sc).upper())
print('labels a=%s b=%s c=%s, window p12: centre %s width %s, strict for p12<%s ; L=%d Lambda=%d K=%d k=%s d0=%s'%(a_,b_,c_,p0_,s_,3*b_,L,Lam,K,k_,d0_))
print('budget: p-tail %s r-tail %s %s r-step %s lambda-cut %s l-cut %s  (%.1f s)'%(f(Etail),f(E1),f(E2),f(E3),f(E4),f(E5),time.time()-t0),flush=True)
if only: sys.exit()
# radial integrals J[lam,(l,l')] = int_0^inf sinh d sin(ad)/a f_lam^b f_l^c f_l'^c dd by the trapezoid rule, step h, cut D
aa=float(a_+b_+2*c_); h_=Fr(1,int((aa*1.2+60)/7.5)+1); D_=26; Nd=int(D_/h_); h=B(h_); y=arb(12)/10
err=arb(5)*((a+b+2*c)*y).exp()/(a*y.cos()**3)/((2*pi*y/h).exp()-1)       # E6: strip |Im d|<1.2, int cosh x (x/sinh x)^3 dx = pi^2/2 < 5
D=h*Nd; err+=8*D**3*(-2*D).exp()/a                                       # E7: nodes beyond D, |f| <= x/sinh x
rad=arb(0,up(err)) 
Fc=[];Fb=[]
for i in range(1,Nd+1):
    x=h_*i; d=B(x); w=h*d.sinh()*(a*d).sin()/a; Fc.append(phi(c_,L,x)); Fb.append([w*v for v in phi(b_,Lam,x)])
pairs=[(l,q) for l in range(L+1) for q in range(l,min(L,l+Lam)+1)]; ix={p:i for i,p in enumerate(pairs)}
J=arb_mat([list(r) for r in zip(*Fb)])*arb_mat([[v[l]*v[q] for l,q in pairs] for v in Fc]); J=[[J[i,j]+rad for j in range(len(pairs))] for i in range(Lam+1)]
print('radial integrals done, h=%s Nd=%d radius %.1e (%.1f s)'%(h_,Nd,float(up(err)),time.time()-t0),flush=True)
fr=[phi(b_,Lam,k_*i) for i in range(1,K+1)]; co=arb_mat([[4*pi*(2*q+1)*v[q] for q in range(Lam+1)] for v in fr])
# angular integrals: Gauss-Legendre with ng nodes is exact for degree 2L+Lambda; only positive nodes (the total parity is even)
ng=2*((2*L+Lam)//4+1); xs=[arb.legendre_p_root(ng,i,weight=True) for i in range(ng//2)]
Leg=[]
for x,w in xs:
    v=[arb(1),x]
    for l in range(1,Lam): v.append(((2*l+1)*x*v[l]-l*v[l-1])/(l+1))
    Leg.append([4*pi*w*u for u in v[:Lam+1]])
LegT=arb_mat([list(r) for r in zip(*Leg)]); G=[arb(0)]*K; pmm=[(1/(4*pi)).sqrt() for _ in xs]
for m in range(L+1):
    if m: q=(arb(2*m+1)/(2*m)).sqrt(); pmm=[v*q*(1-x*x).sqrt() for v,(x,w) in zip(pmm,xs)]
    Y=[]
    al=[None]*(L+2); be=[None]*(L+2)
    for l in range(m+2,L+1): al[l]=(arb(4*l*l-1)/(l*l-m*m)).sqrt(); be[l]=(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt()
    q3=arb(2*m+3).sqrt()
    for v,(x,w) in zip(pmm,xs):
        y_=[v,q3*x*v]
        for l in range(m+2,L+1): y_.append(al[l]*(x*y_[-1]-be[l]*y_[-2]))
        Y.append(y_)
    pr=[(l,q) for l in range(m,L+1) for q in range(l,min(L,l+Lam)+1)]
    A=LegT*arb_mat([[v[l-m]*v[q-m] for l,q in pr] for v in Y])
    X=arb_mat([[A[i,j]*J[i][ix[pq]] if (i+pq[0]+pq[1])%2==0 and i>=pq[1]-pq[0] else 0 for j,pq in enumerate(pr)] for i in range(Lam+1)])
    M=co*X; nn=L+1-m
    for i in range(K):
        T=[[0]*nn for _ in range(nn)]
        for j,(l,q) in enumerate(pr): T[l-m][q-m]=T[q-m][l-m]=M[i,j]
        T=arb_mat(T); G[i]+=(T*T*T).trace()*(2 if m else 1)
    if m%10==0: print('m=%d G(first nodes) %s (%.1f s)'%(m,' '.join('%.3e'%(float(g)*float((a*b)**3/(4*pi)**3)) for g in G[:4]),time.time()-t0),flush=True)
S=arb(0)
for i in range(1,K+1): r=k*i; S+=k*r.sinh()*(-(s*r)**2/2).exp()*(p0*r).sin()*G[i-1]
E=E1+E2+E3+E4+E5; tot=S+arb(0,up(E)); print('b^2 S = %s , with truncation errors %s , p-tail %s'%((S*sc).str(8),(tot*sc).str(5),f(Etail)))
av=4*pi*tot/((2*pi*pi)**4*p0); print('weighted mean of the 10j symbol over p12>0 (weight p*E(p)):',av.str(5))
finish('NEGATIVE' if tot+Etail<0 else ('UNDECIDED (average over all p12>0 certified positive)' if tot>0 else 'UNDECIDED'))
