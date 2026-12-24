# check_formula.py : does charged_gb6 test the inequality of Theorem 11 (R1>0, R R1 - (m tau xi/H^2)(2 gamma/n - f theta - f phi)^2 >= 0)?
# Second way of computing: everything from the metric function itself, all derivatives by differences in 90 digits, no formula of charged_gb6.cpp is used
# except the definition of its five variables and of the two deformations. The value must lie in the interval printed by the program.
import random, subprocess, sys
from decimal import Decimal as D, getcontext
getcontext().prec=90; n=4; h1=D(10)**-20; h2=D(10)**-14
SH={'a1_near1':(0,1,0,'0','2'),'a1_near2':(0,2,0,'0','2'),'a1_mid':(0,3,0,'0','2'),'a1_near2_neutral':(0,2,0,'.5','1.5'),'a1_mid_neutral':(0,3,0,'.5','1.5'),
 'a3_near1':(2,1,0,'0','2'),'a3_near2':(2,2,0,'0','2'),'a3_mid':(2,3,0,'0','2'),'a3_near2_neutral':(2,2,0,'.5','1.5'),'a3_mid_neutral':(2,3,0,'.5','1.5'),
 'a2_near1':(1,1,0,'0','2'),'a2_near2':(1,2,0,'0','2'),'a2_mid':(1,3,0,'0','2'),'c1_near1':(1,1,1,'0','2'),'c1_near2':(1,2,1,'0','2'),'c1_mid':(1,3,1,'0','2')}
def value(name,z,K6=None):
    par,reg,corn,S0,S1=SH[name]; z=[D(q) for q in z]; S0,S1=D(S0),D(S1)
    if par==0: K,a=D(1),z[1]; L=(1-z[0])/(4*a)
    elif par==1: K,a,L=D(1),z[1],z[0]
    else: K,a,L=z[0],z[1],D(1)
    if reg==1: om,h,s=z[2]*z[3],z[3],z[3]
    elif reg==2: om,h,s=z[2],z[2]*z[3],z[2]
    else: om,h,s=z[2],1-z[3],D(1)
    Q2=(1-om)*(K+(a*K*K+5*L)/3); mu=K+a*K*K+L+Q2; x0=1-h
    def base(u):                                   # u = log r - log r0, r = r0 e^u; e^u by its series
        E=1+u+u*u/2+u**3/6+u**4/24+u**5/120+u**6/720; r=E/x0; src=mu/r**5-Q2/r**8-L
        q=(1+4*a*src).sqrt(); psi=2*src/(1+q); return r,K-r*r*psi,r**3*q      # a psi^2+psi=src
    d=lambda g,u,e: (g(u+e)-g(u-e))/(2*e)
    f=lambda u: base(u)[1]
    T=lambda u: base(u)[2]
    F=lambda u: d(f,u,h1)
    tau=lambda u: d(T,u,h1)/T(u)
    X=lambda u: D(n)/2*((n+1)*mu-2*n*Q2/base(u)[0]**(n-1))/T(u)
    xi=lambda u: n*n*(n-1)*Q2/base(u)[0]**(n-1)/T(u)
    p=z[4]*X(D(0))/(X(D(0))+6*K); m=X(D(0))/p-X(D(0)); g=m+n*K
    H=lambda u: m+X(u)
    def sF(u):                                     # s, the deformation
        if not corn: return -(S0+S1*(1-1/base(u)[0]))/20*F(u)
        e=xi(u)/X(u); return -(1-1/(D('1.100000000000000088817841970012523233890533447265625')+e*e/(32*e+60)))*F(u)
    Z=lambda u: F(u)+sF(u)
    th=lambda u: 1/(D(n)/g*(f(u)+H(u)*Z(u)/(2*tau(u)*X(u))))
    def fph(u):                                    # f phi
        if not corn: return D(0)
        Xi=(xi(u)/g)/(1+xi(u)/g); return g*D(2)/4*Xi*f(u)/F(u)
    o=D(0); t0=tau(o); rho=t0+1-d(tau,o,h2)/t0     # rho=r(2T'^2-T T'')/(T T')
    f0,F0,X0,x_,H0,th0,ph0=f(o),F(o),X(o),xi(o),H(o),th(o),fph(o)
    R=(g/n-f0*th0)*(rho-2*t0*X0/H0)+d(lambda u:f(u)*th(u),o,h2)+f0*th0-f0*th0**2
    R1=g*(1+2*x_/(n*H0))+(d(fph,o,h2) if corn else 0)-(n-1)*ph0-2*x_/H0*ph0-(ph0**2/f0)
    val=(R*R1-m*t0*x_/H0**2*(2*g/n-f0*th0-ph0)**2)*2*t0*X0/(n*th0**2*H0)
    if not corn: val/=1+2*x_/(n*H0)                # charged_gb6 tests (C) itself in this case
    return val/s**2,R1/g
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); bad=0; tot=0; M=int(sys.argv[2]) if len(sys.argv)>2 else 40; worst=0; ctl=0
for name in SH:
    lines=subprocess.run(['./charged_gb6','parts',name],capture_output=True,text=True).stdout; N=int(lines); Z=[]
    for i in range(M):
        t=subprocess.run(['./charged_gb6','box',name,str(random.randrange(N))],capture_output=True,text=True).stdout.replace('=',' ').replace('[',' ').replace(']',' ').replace(',',' ').split()
        b=[(float(t[t.index(w)+1]),float(t[t.index(w)+2])) for w in ('par','a','z2','z3','ph')]; Z.append([l+(u-l)*random.uniform(.02,.98) for l,u in b])
    out=subprocess.run(['./charged_gb6','points',name],input='\n'.join(' '.join(repr(q) for q in z) for z in Z),capture_output=True,text=True).stdout.split('\n')
    for z,l in zip(Z,out):
        a,b,ex,bd=l.split(); v,r1=value(name,z); tol=D('1e-18')*(1+abs(v)); tot+=1; ok=D(a)-tol<=v<=D(b)+tol and int(bd)==0; bad+=not ok
        w=(float(b)-float(a))/(abs(float(v))+1e-300); worst=max(worst,w)
        if not ok and bad<5: print('disagreement',name,z,a,b,float(v))
        z2=list(z); z2[3]*=1.001; v2,_=value(name,z2); ctl+=not(D(a)-tol<=v2<=D(b)+tol)   # control: another point must not fit
print('formula: %d points, %d disagreements, largest relative width of the intervals %.2g; control, shifted points rejected: %d'%(tot,bad,worst,ctl)); sys.exit(bad>0 or ctl<tot*0.95)
