"""Program 4. Growth rates sigma r_h of the scalar-type mode l = 2 (floating point, standard library only; numerical, not a proof).
The potential V_S- is the printed one, hep-th/0308128 (5.61)-(5.63b). r_h = 1, r = 1+p, f r^(2N) = p^a (pc-p) G(p) with exact coefficients (a = 2
extremal, a = 1 not), variable X = ln(p/(pc-p)); the angle of the decaying solution at the event horizon is compared with that at r_c.
usage: python3 check_growth.py [rates|threshold]"""
import math,sys
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec=70
dec=lambda a:D(a.numerator)/D(a.denominator)
class Hole:
    def __init__(s,n,q,c1=F(0),l=2):      # c1 = f'(1)
        N=n-1; s.n=n; q=F(q); c1=F(c1); x=(2+2*n*q+c1)/(n+1); lam=1+q-x; assert lam>0
        P=[F(0)]*(2*N+3)                   # r^(2N) f in powers of p
        for e,c in ((2*N,F(1)),(2*N+2,-lam),(N,-x),(0,q)):
            for i in range(e+1): P[i]+=c*math.comb(e,i)
        assert P[0]==0 and P[1]==c1; s.a=a=2 if c1==0 else 1; P=[dec(z) for z in P[a:]]
        val=lambda p:sum(c*p**i for i,c in enumerate(P)); lo=D(10)**-30; hi=lo          # smallest positive root
        while val(hi)>0: lo=hi; hi=hi*D('1.05') if hi>D('1e-6') else hi*2
        for _ in range(220):
            m_=(lo+hi)/2
            if val(m_)>0: lo=m_
            else: hi=m_
        pc=lo; # P = (pc-p) G  -> G_i from the top
        G=[D(0)]*(len(P)-1); G[-1]=-P[-1]
        for i in range(len(P)-2,0,-1): G[i-1]=pc*G[i]-P[i]
        s.G=[float(g) for g in G]; s.pc=float(pc); s.ratio=float(1/(1+pc)); s.q=float(q)
        k2=l*(l+N); m=k2-n; M=float(x)/2; mu=math.sqrt(M*M+4*m*float(q)/(n+1)**2); d=(mu/M-1)/(2*m); s.par=(n,N,m,M,d,float(lam))
        kc=float(N*(n*q-1)); A=(n+1)*(M+mu); s.U1=k2*(2*m-(n-2)*A)/(2*m+n*A); s.nu2=0.25+s.U1/kc if a==2 else None; s.kc=kc
    def coef(s,X,sg2):
        n,N,m,M,d,lam=s.par; e=math.exp(-abs(X))
        if X>0: pr=1/(1+e); co=e/(1+e)          # p/pc, 1-p/pc
        else: pr=e/(1+e); co=1/(1+e)
        p=s.pc*pr; r=1+p; g=0.; dg=0.
        for c in reversed(s.G): dg=dg*p+g; g=g*p+c
        rn=r**N; T=rn*rn*(p if s.a==1 else 1.)**0/(s.pc*g)*(1. if s.a==1 else 1/p); f=p*co/T       # T = dr*/dX = p(pc-p)/(pc f)
        x=2*M/rn; y=lam*r*r; b=1+m*d; H=m+n*(n+1)/2*b*x
        U=((-4*n**3*(n+2)*(n+1)**2*b*b*x*x+48*n*n*(n+1)*(n-2)*m*b*x-16*(n-2)*(n-4)*m*m)*y-n**3*(3*n-2)*(n+1)**4*d*b**3*x**4
           -4*n*n*(n+1)**2*b*b*((n+1)*(3*n-2)*m*d-n*n)*x**3+4*(n+1)*b*(m*(n-2)*(n-4)*(n+1)*(m+n*n)*d+4*n*(2*n*n-3*n+4)*m+n*n*(n-2)*(n-4)*(n+1))*x*x
           -16*m*((n+1)*m*(-4*m+3*n*n*(n-2))*d+3*n*(n-4)*m+3*n*n*(n+1)*(n-2))*x+64*m**3+16*n*(n+2)*m*m)
        Lt=co*(2*N*p/r+(1-s.a)-p*dg/g)           # d ln T/dX
        TV=T*p*co*U/(64*r*r*H*H)                 # T^2 V
        return T,TV,Lt
    def F(s,sg,h=0.04):                         # > 0 : there is a growing mode with rate > sg ; 1+floor(F/pi) of them
        if s.a==2: X0=math.log(sg/(12*s.kc*s.pc))
        else: X0=math.log(1e-7*min(1.,abs(s.G[0]*s.pc/ (s.kc if s.kc>0 else 1.)))/s.pc) 
        if s.a==1: X0=min(X0,-12.)
        T,TV,Lt=s.coef(X0,0)
        w=(-.5+math.sqrt(.25+max(TV,-.2)+(sg*T)**2)) if s.a==2 else sg*T+TV/(1+2*sg*T)
        th=math.atan2(1.,w); X1=16.; k=int((X1-X0)/h)+1; h=(X1-X0)/k; X=X0
        def rhs(c,t): T,TV,Lt=c; C=math.cos(t); S=math.sin(t); return C*C-S*S*(TV+(sg*T)**2)-Lt*S*C
        c0=s.coef(X,0)
        for i in range(k):
            cm=s.coef(X+h/2,0); c1=s.coef(X+h,0)
            k1=rhs(c0,th); k2=rhs(cm,th+h/2*k1); k3=rhs(cm,th+h/2*k2); k4=rhs(c1,th+h*k3); th+=h*(k1+2*k2+2*k3+k4)/6; X+=h; c0=c1
        T,TV,_=c0; return th-math.atan2(1.,-sg*T-TV/(1+2*sg*T))
PI=math.pi; tests=[]
def ok(name,c): tests.append(bool(c)); print('   ','yes' if c else 'NO, FAILED',' ',name)
def rate(D,q,lo,hi,h,k=0):                              # the (k+1)-th rate lies between lo and hi: the angle F - k pi changes sign there
    H=Hole(D-2,q); good=H.F(lo,h)-k*PI>0>H.F(hi,h)-k*PI
    ok('D = %d extremal, q = %.3f, r_h/r_c = %.4f, nu^2 = %+.5f: rate %d between %.4g and %.4g'%(D,H.q,H.ratio,H.nu2,k+1,lo,hi),good); return H
def threshold(n,q,lo,hi,it):                            # largest f'(r_h) r_h with a growing mode, in the family with fixed Q^2/r_h^(2N)
    a,b=math.log10(lo),math.log10(hi)
    for _ in range(it):
        c=(a+b)/2; c1=F(int(10**(c+60)),10**60)
        if Hole(n,q,c1).F(1e-4*float(c1),.05)>0: a=c
        else: b=c
    return 10**a,10**b
if (sys.argv[1] if len(sys.argv)>1 else 'rates')=='rates':
    rate(7,F(1,2),8.504e-3,8.509e-3,.04); H=rate(7,F(1,2),8.504e-3,8.509e-3,.02)
    rate(7,F(1,2),3.88e-6,3.95e-6,.04,1); e=math.exp(-PI/math.sqrt(-H.nu2))
    ok('D = 7: ratio of the first two rates within 5 percent of exp(-pi/|nu|) = %.3e'%e,abs(3.915e-6/8.506e-3/e-1)<.05)
    H=rate(10,F(19,20),2.50e-3,2.54e-3,.04); ok('D = 10, q = 0.95: a growing mode although the near-horizon bound holds',H.nu2>0)
    H=rate(6,F(60,100),1.405e-14,1.410e-14,.04); print('         sigma r_c about %.2e'%(1.407e-14/H.ratio))
    rate(6,F(62,100),8.21e-15,8.24e-15,.04); rate(6,F(62,100),8.21e-15,8.24e-15,.028)
    for q in (F(50,100),F(74,100)):                     # controls: no mode outside the interval
        H=Hole(4,q); ok('control: D = 6, q = %.2f (outside, r_h/r_c = %.4f, nu^2 = %+.5f): no rate above 1e-30'%(q,H.ratio,H.nu2),H.F(1e-30)<0 and H.F(1e-12)<0)
    H=Hole(3,F(1,2)); ok('control: D = 5, q = 1/2: no rate above 1e-30',H.F(1e-30)<0)
else:
    r=threshold(4,F(62,100),1e-14,1e-12,9); print("D=6 q=0.62: growing modes end between r_h f'(r_h) = %.2e and %.2e"%r); ok('about 1.15e-13',r[0]<1.16e-13 and r[1]>1.14e-13)
    r=threshold(5,F(1,2),1e-3,1.,8); print("D=7 q=0.50: growing modes end between r_h f'(r_h) = %.3e and %.3e"%r); ok('about 0.08',r[0]<.082 and r[1]>.078)
    c1=F(1,1000)                                        # near the Nariai limit, D = 7: threshold q = 1/6
    for q in (F(16,100),F(175,1000),F(19,100)):
        H=Hole(5,q,c1); g=H.F(1e-9,.05)>0; print("D=7 r_h f'(r_h) = 0.001 q=%.3f r_h/r_c=%.5f growing mode:"%(q,H.ratio),g); ok('as the known threshold 1/6 says',g==(q>F(1,6)))
print('RESULT','ALL CHECKS PASSED' if all(tests) else 'FAILED')
