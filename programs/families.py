"""Program 3 of 4. The bounds of the paper on the known family of black holes with mass, rotation, charge and Lambda, 6000 random
parameters, and the stability operator on Kerr-de Sitter horizons in closed form (a second route to the numbers of program 2).
Floating point. Needs numpy."""
import sys
import numpy as np
from numpy.polynomial import Polynomial as P, legendre as Lg
failures=0; L=3.; pi=np.pi
def report(ok,text):
    global failures
    failures+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
poly=lambda a,M,Q2:np.array([-L/3,0,1-L*a*a/3,-2*M,a*a+Q2])
def horizons(a,M,Q2):
    """(r_b, r_c), or None if there is no black hole"""
    z=np.roots(poly(a,M,Q2)); z=np.sort(z[abs(z.imag)<1e-9].real); z=z[z>1e-9]; need=3 if (a or Q2) else 2
    return (z[-2],z[-1]) if len(z)>=need else None
kappa=lambda r,a,M,Q2:abs(np.polyval(np.polyder(poly(a,M,Q2)),r))/2/(r*r+a*a)
def scan(N=6000):
    rg=np.random.default_rng(3); n=rot=0; mb=mc=total=0.; charge=temp=wrong=two=both=0
    for _ in range(N):
        a=rg.uniform(0,.35)*rg.integers(0,2); M=rg.uniform(0,.25); Q2=rg.uniform(0,.1)*rg.integers(0,2); z=horizons(a,M,Q2)
        if a==0:                                        # Reissner-Nordstrom-de Sitter: index >= 2 if 3 M r_c < 2 Q^2 (Pinheiro)
            y=np.roots(poly(a,M,Q2)); hit=3*M*max(y[abs(y.imag)<1e-9].real)<2*Q2; two+=hit; both+=hit and z is not None
        if z is None: continue
        n+=1; rot+=a>0; Ab,Ac=[4*pi*(r*r+a*a)/(1+L*a*a/3) for r in z]; mb=max(mb,L*Ab/(4*pi)); mc=max(mc,L*Ac/(12*pi)); total=max(total,L*(Ab+Ac+np.sqrt(Ab*Ac))/(12*pi)); wrong+=L*(Ac+3*Ab)>12*pi
        if a==0: charge+=(L*Ab+16*pi**2*Q2/Ab>4*pi*(1+1e-9))+(L*Ac+16*pi**2*Q2/Ac>12*pi*(1+1e-9))
        if L*Ac>4*pi*1.0001: temp+=kappa(z[0],a,M,Q2)/kappa(z[1],a,M,Q2)>(Ac/Ab)**2*(4*pi-L*Ab)/(L*Ac-4*pi)*(1+1e-9)
    report(n>1500 and rot>300 and mb<=1 and mc<=1,'%d black holes, %d of them rotating: largest Lambda A_b/4pi %.4f, largest Lambda A_c/12pi %.4f'%(n,rot,mb,mc))
    report(charge==0,'bound with charge, static cases: %d exceptions'%charge)
    report(temp==0,'bound (7) for the quotient of the temperatures: %d exceptions'%temp)
    report(total<=1+1e-9,'open question of Section 5: largest Lambda (A_b + A_c + sqrt(A_b A_c))/12pi = %.4f'%total)
    report(two>0 and both==0,'compactness: %d static cases have a cosmological horizon of index >= 2; %d of them have a black hole horizon'%(two,both))
    report(wrong>0,'control: the wrong bound A_c + 3 A_b <= 12 pi/Lambda has %d exceptions'%wrong)
def operator(a,M,r):
    """index of -Lap - Ric(nu,nu), its lowest eigenvalues with angular number, Gauss-Bonnet, Lambda A/4pi"""
    x,w=Lg.leggauss(40); X=1+L*a*a/3; D=r*r+a*a; sg=D/X; N=P([1,0,-1])*P([1,0,L*a*a/3])*(D*D/X**2); R=P([r*r,0,a*a]); B=N(x)/R(x)
    B2=(N.deriv(2)*R*R-2*N.deriv()*R.deriv()*R-N*R.deriv(2)*R+2*N*R.deriv()**2)(x)/R(x)**3; K=-B2/(2*sg*sg)
    T=1+L*a*a*x*x/3; dp=np.polyval(np.polyder(poly(a,M,0)),r); m0=T*D*D; wr=a*X*((T*2*r-dp)*m0-T*D*(4*r*D*T-dp*a*a*(1-x*x)))/m0**2
    Ric=L+B*wr**2*D*D/(4*R(x)**2)-K; ev=[]
    for m in range(3):
        F=[];Fx=[]
        for l in range(12):
            q=Lg.Legendre.basis(l); e=(1-x*x)**(m/2); F.append(e*q(x)); Fx.append(e*q.deriv()(x)-m*x/(1-x*x)*e*q(x))
        F,Fx=np.array(F),np.array(Fx); A=(Fx*w*B/sg)@Fx.T+(F*w*sg*(m*m/B-Ric))@F.T; C=np.linalg.inv(np.linalg.cholesky((F*w*sg)@F.T)); ev+=[(float(t),m) for t in np.linalg.eigvalsh(C@A@C.T)[:2]]
    return sum(1 if m==0 else 2 for t,m in ev if t<-1e-9),sorted(ev)[:2],np.sum(w*sg*K)/2,L*D/X
scan()
for a,M in ((0.,.19),(.05,.12),(.2,.2005),(.2,.2012)):
    z=horizons(a,M,0.)
    if z is None: report(False,'a=%.2f M=%.4f is not a black hole'%(a,M)); continue
    for nm,r,want in (('black hole  ',z[0],0),('cosmological',z[1],1)):
        i,ev,gb,A=operator(a,M,r); report(i==want and abs(gb-1)<1e-9,'a=%.2f M=%.4f %s horizon: index %d, lowest eigenvalues %.4f %.4f, Lambda A/4pi %.4f'%(a,M,nm,i,ev[0][0],ev[1][0],A))
report(horizons(.2,.19,0.) is None,'control: a=0.20 M=0.1900 is not a black hole and is rejected')
print('RESULT ALL CHECKS PASSED' if not failures else 'RESULT %d checks FAILED'%failures); sys.exit(failures>0)
