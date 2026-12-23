# trajectory.py : NUMERICAL (ordinary floating point, no error bounds). The trajectory that leaves the fixed point B at lambda=infinity
# towards the infrared, followed down to lambda-1 = 1e-12. Prints local exponents, a comparison with the approximate formulas (C3)-(C5)
# of arXiv:2411.13574, the position of the minimum of G, and the speed of the running. The table of the paper is this output.
import math,sys
import numpy as np
from math import comb
P={}
for ln in open('betas.txt'):
    if ln[0]=='#': continue
    n,*r=ln.split(); P.setdefault(n,[]).append([int(z) for z in r])
NAMES=['us','v1','v2','v3','G']; TOP=[5,6,6,6,4]
def build(chart):
    mon=sorted({tuple(q[2:5]) for n in NAMES for q in P[n]}); ix={e:i for i,e in enumerate(mon)}
    C=np.zeros((5,len(mon),10,12)); neg=0
    for i,n in enumerate(NAMES):
        for k,a,e1,e2,e3,c in P[n]:
            for j in range(a+1):                    # lambda^a=(1+s)^a ; chart 0: s=1/p, factor p^TOP ; chart 1: v=w/s
                o=TOP[i]-j if chart==0 else j-e1-e2-e3
                if o<0: neg+=1; NEG[(i,(e1,e2,e3),k,o)]=NEG.get((i,(e1,e2,e3),k,o),0)+c*comb(a,j); continue
                C[i,ix[e1,e2,e3],k,o]+=c*comb(a,j)
    E=np.array(mon); return C.reshape(5*len(mon),10,12),E
NEG={}; TAB=[build(0),build(1)]; assert all(v==0 for v in NEG.values()),'chart not regular'
LK=np.arange(10);LO=np.arange(12)
def rhs(ch,t,y):                                    # y=(u,x1,x2,x3,lnG), t=-ln(lambda-1), x=v (chart 0) or (lambda-1)v (chart 1)
    C,E=TAB[ch]; u=y[0]; tau=math.exp(t if ch==0 else -t)
    m=y[1]**E[:,0]*y[2]**E[:,1]*y[3]**E[:,2]
    N=((C@(tau**LO))@(u**LK)).reshape(5,-1)@m
    if ch==0: T=3+2*tau; Dl=27-3*u*(8*tau-3)-2*u*u*T*T
    else: T=2+3*tau; Dl=27*tau*tau-3*u*tau*(8-3*tau)-2*u*u*T*T
    q=224*T**3*(1+u)**2*u**4*Dl; r=np.array([-u*N[0]/q,N[1]/q,2*N[2]/q,2*N[3]/q,N[4]*T*u*u/q])
    if ch==1: r[1:4]-=y[1:4]
    return r
A=[[],[1/5],[3/40,9/40],[44/45,-56/15,32/9],[19372/6561,-25360/2187,64448/6561,-212/729],[9017/3168,-355/33,46732/5247,49/176,-5103/18656],[35/384,0,500/1113,125/192,-2187/6784,11/84]]
B4=[5179/57600,0,7571/16695,393/640,-92097/339200,187/2100,1/40]; CN=[0,.2,.3,.8,8/9,1,1]
def go(ch,t,y,t1,h,tol,save):
    k1=rhs(ch,t,y)
    while t<t1-1e-13:
        h=min(h,t1-t); k=[k1]
        for i in range(1,7): k.append(rhs(ch,t+CN[i]*h,y+h*sum(a*b for a,b in zip(A[i],k) if a)))
        z=y+h*sum(a*b for a,b in zip(A[6],k) if a); w=y+h*sum(a*b for a,b in zip(B4,k) if a)
        sc=np.abs(y)+1e-30; sc[4]=1; e=max(abs(z-w)/sc)/tol
        if e<=1: t+=h;y=z;k1=k[6]; save.append((t,y,k1,ch))
        h*=min(4,max(.2,.9*(e+1e-30)**-.2))
    return y,h
B=np.array([440.41695272759335,-13566.376854248074,-2.467430376906476,2.96675814653658,0.]); tol=float(sys.argv[1]) if len(sys.argv)>1 else 1e-10
S=[]; y,h=go(0,-15.,B,0.,1e-3,tol,S); y,h=go(1,0.,y,12*math.log(10)+.1,h,tol,S); 
import bisect
ts=[s[0] for s in S]
def at(d):                                         # values at lambda-1=10^d by cubic Hermite interpolation
    t=-d*math.log(10); i=bisect.bisect_right(ts,t)-1; t0,y0,f0,c0=S[i]; t1,y1,f1,c1=S[i+1]; H=t1-t0; x=(t-t0)/H
    return y0*(1+2*x)*(1-x)**2+y1*x*x*(3-2*x)+H*x*(1-x)*((1-x)*f0-x*f1),(1-x)*f0+x*f1
G0=at(-2)[0][4]; print('steps',len(S),'tolerance',tol)
# known values first: exponents of G at the fixed points A and B at lambda=infinity (printed in arXiv:2411.13574, eq. (38): -13.69 and 3.84)
Apt=np.array([21.60474990089495,-17.219811173131035,-11.428689140731134,1.8545908864529703,0.])
for nm,pt,want in (('A',Apt,-13.69),('B',B,3.84)):
    f=rhs(0,-60.,pt); print('point %s: field %.1e (relative), d ln G/d ln(lambda-1) = %.4f, printed %s'%(nm,max(abs(f[:4]/pt[:4])),-f[4],want)); assert abs(-f[4]-want)<.0051 and max(abs(f[:4]/pt[:4]))<1e-8
assert abs(rhs(0,-60.,np.array([500.,*B[1:]]))[0])>1; print('control: the field is not zero at u_s=500')
print('columns: log10 s; u_s; u_s/(C3) with C=2.98; 224 s v1; (112/3) s v2; 28 s v3; G/G(1.01); G/(C4) with C=2.98, equal at lambda=1.01; d lnG/d ln s; d ln u/d ln s; -d ln v1, v2, v3/d ln s   (s=lambda-1)')
print('printed limits:   ratios and v_a: 1; exponents 17/448=%.4f, 241/448=%.4f, 1, 1, 1'%(17/448,241/448))
c4=lambda s: s**(17/448)+2.98*s**(129/224)
for d in range(1,-13,-1):
    y,_=at(d); s=10.**d; f=rhs(1 if d<=0 else 0,-d*math.log(10),y); w=y[1:4]*(s if d>0 else 1); a=s**(241/448); c3=241/17*2.98*a*(1+2.98*a); ex=-f[1:4]/y[1:4]-(1 if d<=0 else 0)
    print('%4d %10.5g %8.4f  %9.4g %8.4f %8.4f  %9.4g %7.4f  %+.4f  %+.4f   %.3f %.3f %.3f'%(d,y[0],y[0]/c3,w[0]*224,w[1]*112/3,w[2]*28,math.exp(y[4]-G0),math.exp(y[4]-G0)*c4(.01)/c4(s),-f[4],-f[0]/y[0],*(-ex)))
# exponents above are with the sign convention v ~ s^(-exponent)
def cross(g):                                      # first s<1 where g(state) changes sign, by linear interpolation in ln s
    for (t0,y0,f0,c0),(t1,y1,f1,c1) in zip(S,S[1:]):
        if t0>1 and c0==1 and g(t0,y0,f0)*g(t1,y1,f1)<0: a,b=g(t0,y0,f0),g(t1,y1,f1); return math.exp(-(t0+(t1-t0)*a/(a-b)))
print('ln G/G(1.01) at log10 s = -2,-2.25,...,-12:',' '.join('%.3f'%(at(-2-.25*i)[0][4]-G0) for i in range(41)))
m=cross(lambda t,y,f:f[4]); print('minimum of G: lambda-1 = %.3g, G/G(1.01) = %.4f'%(m,math.exp(at(math.log10(m))[0][4]-G0))); assert 9e-8<m<1.2e-7
# ---- speed of the running: rho = beta_lambda/(lambda-1) per unit of ln k = -G Dl/(120 pi^2 s^2 (1+u) u)
def rho(s,y): u=y[0]; return -(27*s*s-3*u*s*(8-3*s)-2*u*u*(2+3*s)**2)/(120*math.pi**2*s*s*(1+u)*u)*math.exp(y[4]-G0)
R=[(t,rho(math.exp(-t),y)) for t,y,f,c in S if t>=2*math.log(10)-1e-9]; r7=min(R,key=lambda q:abs(q[0]-7*math.log(10)))[1]
print('d ln(lambda-1)/d ln k divided by G(1.01): %.3g at lambda=1.01, %.3g at lambda-1=1e-7; the second is below 1 only if G(1.01) < %.2g'%(R[0][1],r7,1/r7))
n=sum((b[0]-a[0])*.5*(1/a[1]+1/b[1]) for a,b in zip(R,R[1:])); print('ln k from lambda=1.01 down to 1e-12 above 1: %.3g/G(1.01)'%n)
for Gir in (1e-20,1e-5):
    x=[math.exp(-t) for t,r in R if r*Gir>=1]; print('G(1.01)=%g: d ln(lambda-1)/d ln k = 1 at lambda-1 = %.2g'%(Gir,x[0] if x else float('nan')))
# ---- another start, lambda=2: same end point
S2=[]; y,_=go(1,0.,np.array([1.,.5,-2.5,3.,0.]),60.,1e-4,tol,S2); q=[y[0],y[1]*math.exp(-90),y[2]*math.exp(-30),y[3]]; Qp=[.0021255344553481,2.784647410576568e-12,2.308064879846656e-5,.04940443285325561]
print('start lambda=2, u=1, v=(0.5,-2.5,3), at lambda-1=e^-60: (u,X,Y,z)/Q+ =',['%.6f'%(a/b) for a,b in zip(q,Qp)],'exponent of G %.5f'%(-rhs(1,60.,y)[4])); assert max(abs(a/b-1) for a,b in zip(q,Qp))<1e-2
# ---- comparison with the certified enclosures printed by orbit.cpp (file name as second argument)
if len(sys.argv)>2:
    import re
    n=0
    for l in open(sys.argv[2]):
        if ' chart ' not in l or 'start' in l: continue
        t=float(re.search(r't=(\S+)',l).group(1)); iv=[tuple(map(float,z)) for z in re.findall(r'\[([^,\]]+),([^,\]]+)\]',l)]
        if not -8<=t<=27: continue
        i=bisect.bisect_right(ts,t)-1; y,_=at(-t/math.log(10)); 
        for a,(lo,hi) in zip(y,iv): assert min(lo,hi)-2e-5*abs(a)<=a<=max(lo,hi)+2e-5*abs(a),(t,a,lo,hi)
        n+=1
    assert n>=8; print('agrees with the certified enclosures of orbit.cpp at',n,'times, to 2e-5')
print('RESULT ALL CHECKS PASSED')
