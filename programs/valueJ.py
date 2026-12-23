# The constant J in floating point, by the finite parts of two different sections of the scaling (Lemma 8 of the paper).
#   section A: the larger positive interval of the quartic has half width 1 (the formula for J in Section 5 of the paper)
#   section B: the lowest minimum is at a fixed place; J = 4 fp int_0^inf dk (k+4) fp int_0^inf dw g(w,k)^(-9/7),
#              g(w,k) = int (w - t^2((t+2)^2+k))_+^(3/2) dt
# The two values must agree for the exponent 9/7 and only for it.
# usage: valueJ.py          exponent 9/7
#        valueJ.py 1.2      control: another exponent, the two sections must disagree
import numpy as np, sys
from math import pi, lgamma, exp
Z=float(sys.argv[1]) if len(sys.argv)>1 else 9/7
CONTROL=len(sys.argv)>1
def sectionA(n):
    gl=np.polynomial.legendre.leggauss
    xq,wq=gl(40); X=np.sin(pi/2*xq); CX=np.cos(pi/2*xq)**4*wq*pi/2     # int (1-x^2)^{3/2} f dx
    x,w=gl(n); y01=(x+1)/2; w01=w/2
    # Ji, D>1: D=1/y^2, p=c/y ; integrand 2 y^{-29/7} R Gam^{-Z}, R=(1+y^2)^2-4c^2y^2
    def A(c,y):
        Gam=((1-2*c*y*X+y*y*X*X)**1.5)@CX
        return 2*((1+y*y)**2-4*c*c*y*y)*Gam**(-Z)
    # Taylor in y (even part after c-average): get a0,a2 exactly from expansion
    C0=3*pi/8
    # Gam = int(1-x^2)^{3/2}[1 -3cyx + (3/2) y^2x^2 + (3/8)(4c^2y^2x^2) + O(y^3)] ; int x^2(1-x^2)^{3/2}=pi/16
    g2=lambda c:(1.5+1.5*c*c)*(pi/16)/C0
    a0=2*C0**(-Z); a2=lambda c:2*C0**(-Z)*(2-4*c*c-Z*g2(c))
    S0=2*a0; S2=2*C0**(-Z)*(4-8/3-Z*(1.5*2+1.0)*(pi/16)/C0)
    def avg(y): return sum(wi*A(ci,y) for ci,wi in zip(x,w))
    e=8-3*Z
    NM=60; y1=.5   # y<y1: series Gam/C0=sum_{n even} C_n^{(-3/2)}(c) mu_n y^n, term by term finite part
    mu=[1.]
    for k in range(1,NM//2+1): mu.append(mu[-1]*(2*k-1)/(2*k+4))   # int x^{2k}(1-x^2)^{3/2}/C0
    S=np.zeros(NM//2+1)
    for ci,wi in zip(x,w):
        C=[1.,-3*ci]
        for m in range(2,NM+1): C.append((2*ci*(m-2.5)*C[-1]-(m-5)*C[-2])/m)
        h=np.array([C[2*k]*mu[k] for k in range(NM//2+1)]); q=np.zeros_like(h); q[0]=1
        for m in range(1,NM//2+1): q[m]=sum((-Z*i-(m-i))*h[i]*q[m-i] for i in range(1,m+1))/m
        R=np.zeros_like(h); R[0]=1; R[1]=2-4*ci*ci; R[2]=1
        S+=wi*2*C0**(-Z)*np.convolve(R,q)[:len(h)]
    Ji1=sum(S[k]*y1**(2*k+1-e)/(2*k+1-e) for k in range(len(S)))+sum((1-y1)*wk*avg(y1+(1-y1)*yk)*(y1+(1-y1)*yk)**(-e) for yk,wk in zip(y01,w01))
    # D<1: p=r c, D=r^2, s=r^2(1-c^2): dp ds = 2 r^2 dr dc ; split the interval at x=p for smoothness
    def g1(p,s):
        tot=0
        for lo,hi in ((-1,p),(p,1)):
            phi=lambda z:z
            a=np.arcsin(lo);b=np.arcsin(hi); th=(a+b)/2+(b-a)/2*xq; xx=np.sin(th)
            tot+=np.dot(wq,np.cos(th)**4*((xx-p)**2+s)**1.5)*(b-a)/2
        return tot
    Ji2=0
    for r,wr in zip(y01,w01):
        for c,wc in zip(x,w):
            p=r*c;s=r*r*(1-c*c); Ji2+=wr*wc*2*r*r*((1+r*r)**2-4*p*p)*g1(p,s)**(-Z)
    # Jii: sigma in(0,1), p>1+sigma
    def B(p,s): # sigma=s
        G1=(((X-p)**2-s*s)**1.5)@CX; G2=s**4*(((p+s*X)**2-1)**1.5)@CX
        return ((p-1)**2-s*s)*((p+1)**2-s*s)*(G1+G2)**(-Z)
    Jii=0
    for sg,ws in zip(y01,w01):
        e0=(C0*(1+sg**4))**(-Z); p0=1+sg
        # near range p0..p0*3 , sqrt smoothing not needed; far range p=3p0/t^{7/6..}
        q=3*p0; s1=sum(w01*(q-p0)*np.array([B(p0+(q-p0)*yy,sg) for yy in y01]))
        # tail int_q^inf (B-e0 p^{1/7}) dp, p=q t^{-7/6}
        s2=sum(w01*np.array([(B(q*t**(-7/6),sg)-e0*(q*t**(-7/6))**(4-3*Z))*q*7/6*t**(-13/6) for t in y01]))
        v=s1+s2-e0*q**(5-3*Z)/(5-3*Z)
        Jii+=ws*2*sg*v
    return 2*(Ji1+Ji2+2*Jii)
N=20
x0,w0=np.polynomial.legendre.leggauss(N); xq,wq=np.polynomial.legendre.leggauss(32)
sx=np.sin(pi/2*xq); cx=np.cos(pi/2*xq)*wq*pi/2
def g(w,k):
    r=np.roots([1,4,4+k,0,-w]); r=np.sort(r[abs(r.imag)<1e-10*(1+abs(r))].real); s=0.
    if len(r)==3: r=np.array([r[0],r[-1]])
    if len(r)==4 and r[2]-r[1]<1e-9: r=np.array([r[0],r[3]])
    for i in range(0,len(r)-1,2):
        a,b=r[i],r[i+1]; h=(b-a)/2; t=(a+b)/2+h*sx
        s+=np.dot(cx,np.maximum(w-t*t*((t+2)**2+k),0)**1.5)*h
    return s
def gauss(f,a,b): return (b-a)/2*sum(wi*f((a+b)/2+(b-a)/2*xi) for xi,wi in zip(x0,w0))
def w2(k): # value at the second local minimum, if any (3 critical points): t=0 or 2t^2+6t+4+k=0
    d=36-8*(4+k)
    if d<=0: return None,None
    tm=(-6-d**.5)/4; tx=(-6+d**.5)/4; q=lambda t:t*t*((t+2)**2+k); return q(tm),q(tx)
NT=48
BB=[exp(lgamma(i+.5)+lgamma(2.5)-lgamma(i+3.)) for i in range(NT)]
def series(k,W):
    # h_j: g = (3pi/8)/sqrt(D) w^2 sum h_j w^j ; coefficient [t^{2j}] (D+4t+t^2)^{-(2j+1)/2} by Gegenbauer recursion (Lagrange inversion)
    D=k+4.; r=D**-.5; x=-2*r; h=np.zeros(NT)
    for j in range(NT):
        lam=(2*j+1)/2; c0,c1=1.,2*lam*x; n=2*j
        if n==0: c=c0
        else:
            for i in range(2,n+1): c0,c1=c1,(2*x*(i+lam-1)*c1-(i+2*lam-2)*c0)/i
            c=c1
        h[j]=BB[j]/BB[0]*c*(r*r*W**.5)**j*(r*r*W**.5)**j
    c=np.zeros(NT); c[0]=1.          # c = h^{-Z}
    for n in range(1,NT): c[n]=sum((-Z*i-(n-i))*h[i]*c[n-i] for i in range(1,n+1))/n
    return c
def K(k):
    D=k+4.; C=(3*pi/8/D**.5)**(-Z); e=2*Z
    cr=np.roots([2,6,4+k]); R=min(abs(t*t*((t+2)**2+k)) for t in cr); W=R/3
    c=series(k,W); A=C*W**(1-e)*sum(c[j]/(j+1-e) for j in range(NT))
    lo,hi=w2(k); marks=[W]+([lo,hi] if lo else [])
    B=0.; a=W; top=max(4*D*D,4*marks[-1])
    seq=[]
    for m in marks[1:]+[top]:
        while a<m*(1-1e-13):
            b=min(m,2*a) if m<2.6*a or m!=top else 2*a
            b=min(b,m); seq.append((a,b)); a=b
    for a,b in seq: B+=gauss(lambda y:g(a+(b-a)*y*y*(3-2*y),k)**(-Z)*(b-a)*6*y*(1-y),0,1)
    B+=gauss(lambda y:g(top*y**-4.,k)**(-Z)*4*top*y**-5.,0,1)
    return A+B
def J():
    e=2*Z
    # k_=f.p. int_0^inf (x^2+(x-1)_+^2)^{-Z}
    kk=1/(1-e)+gauss(lambda s:s**(7*(e-2))*(1+(1-s**7)**2)**(-Z)*7*s**6,0,1)
    A0=(3*pi/16)**(-Z)*4**(1-e)*kk
    k1=0.5; p=7.
    def f(y):
        k=k1*y**p; return ((k+4)*K(k)*k**(e-1)-4*A0)*k**(1-e)*p*k/y
    ymin=0.2
    I1=gauss(f,ymin,.6)+gauss(f,.6,1.)+f(ymin)*ymin/(p*(3-e))+4*A0*k1**(2-e)/(2-e)
    I2=gauss(lambda y:(k1+1.5*y*y+4)*K(k1+1.5*y*y)*3*y,0.,1.)+gauss(lambda k:(k+4)*K(k),2.,8.)
    # k>8: k=8/y^2, integrand k^{1+2-7Z/2}
    I3=gauss(lambda y:(8/y**2+4)*K(8/y**2)*16/y**3,0,1)
    return 4*(I1+I2+I3),(I1,I2,I3,A0)
JA=sectionA(20); JB=J()[0]
print('exponent %.6f'%Z,' section A: J = %.7f'%JA,' section B: J = %.7f'%JB)
agree=abs(JA-JB)<1e-4
if CONTROL: print('RESULT valueJ control: the two sections disagree, as they must' if not agree else 'FAILED: control agrees'); sys.exit(int(agree))
print('RESULT valueJ J = %.4f, the two sections agree'%JA if agree else 'FAILED: the sections disagree'); sys.exit(int(not agree))
