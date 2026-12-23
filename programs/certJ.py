# Interval enclosure of the constant J of Section 5 of the paper (Proposition 9 there).
#   J = 2 (J1 + 2 J2),  J1 = Ji1 + Ji2 (p^2+s > 1 and p^2+s < 1),  J2 = Jii.
# Every number is an interval (lo,hi) of double precision numbers. After every operation the result is widened by 1e-13
# relative (about 450 units in the last place). This covers the rounding if the power, square root and arcsine functions
# of numpy have a relative error below 5e-14; their real error is about 1e-16.
# Bounds used: Jensen's inequality below and the chord above for functions that are convex in x; monotonicity in p, s, c, y, sigma.
# usage: certJ.py            the certificate (grid 16 200 110)
#        certJ.py coarse     control: on a coarse grid the interval contains 0, so the program must refuse to certify
import numpy as np, sys
CONTROL=sys.argv[1:2]==['coarse']
Z=9/7; E=1e-13; NX,N1,N2=(4,10,6) if CONTROL else (16,200,110)
up=lambda a:a+np.abs(a)*E+1e-300
dn=lambda a:a-np.abs(a)*E-1e-300
def add(a,b): return dn(a[0]+b[0]),up(a[1]+b[1])
def mul(a,b):
    c=np.stack(np.broadcast_arrays(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])); return dn(c.min(0)),up(c.max(0))
def sub(a,b): return dn(a[0]-b[1]),up(a[1]-b[0])
def sq(a):
    lo=np.where((a[0]<=0)&(a[1]>=0),0.,np.minimum(a[0]**2,a[1]**2)); return np.maximum(dn(lo),0),up(np.maximum(a[0]**2,a[1]**2))
def pw(a,p): # a>=0 (clipped), monotone power
    lo=np.maximum(a[0],0.);hi=np.maximum(a[1],0.)
    with np.errstate(divide='ignore'):
        l,h=lo**p,hi**p
    return (dn(l),up(h)) if p>0 else (dn(h),up(l))
K=lambda v:(np.float64(v),np.float64(v))
def cells(a,b,n): t=np.linspace(a,b,n+1); return (t[:-1],t[1:])
def wt(lo,hi,p): # int_lo^hi t^p dt, exact formula, padded (p != -1)
    v=(hi**(p+1)-lo**(p+1))/(p+1); s=(np.abs(hi**(p+1))+np.abs(lo**(p+1)))*4*E; return v-s,v+s
# x cells and exact weights int (1-x^2)^{3/2}
xt=np.linspace(-1,1,2*NX+1); prim=lambda x:(x*(5-2*x*x)*np.sqrt(np.maximum(1-x*x,0))+3*np.arcsin(x))/8
xm=np.diff(prim(xt)); WX=(xm-1e-14,xm+1e-14); xc=(xt[:-1],xt[1:])
def inner(h): # h(x-interval) -> interval arrays with last axis x
    v=mul(h,WX); return dn(v[0].sum(-1)*(1-1e-12)),up(v[1].sum(-1)*(1+1e-12))
prim1=lambda x:-np.maximum(1-x*x,0)**2.5/5
xcen=np.diff(prim1(xt))/xm; lam=(xt[1:]-xcen)/np.diff(xt)           # centroid of each cell; chord weights
WN=np.zeros(2*NX+1); WN[:-1]+=xm*lam; WN[1:]+=xm*(1-lam)
XC=(xcen-1e-13,xcen+1e-13); XN=(xt,xt)
def cv(h,lo,hi): # int (1-x^2)^{3/2} h(x)^{3/2}, h^{3/2} convex in x; lo,hi: argument tuples where it is smallest / largest
    a=pw(h(XC,*lo),1.5)[0]; b=pw(h(XN,*hi),1.5)[1]
    return dn((a*xm).sum(-1)*(1-1e-11)),up((b*WN).sum(-1)*(1+1e-11))
pt_=lambda v:(v,v)
ex=lambda a:(a[0][...,None],a[1][...,None])
tot=lambda v:(dn(v[0].sum()-1e-11*np.abs(v[0]).sum()),up(v[1].sum()+1e-11*np.abs(v[1]).sum()))
C0=3*np.pi/8; C0z=(dn(C0**-Z),up(C0**-Z))
# ---- Ji2: |p|<1, 0<s<1-p^2 ; s=(1-p^2) q
p=cells(0,1,N2); q=cells(0,1,N2); P=(p[0][:,None],p[1][:,None]); Q=(q[0][None,:],q[1][None,:])
om=sub(K(1),sq(P)); om=(np.maximum(om[0],0),om[1]); s=mul(om,Q)
X=(xc[0][None,None,:],xc[1][None,None,:])
h=lambda x,p,s:add(sq(sub(x,p)),s)
g=cv(h,(pt_(P[0][...,None]),pt_(s[0][...,None])),(pt_(P[1][...,None]),pt_(s[1][...,None])))
R=mul(add(sq(sub(K(1),P)),s),add(sq(add(K(1),P)),s))
v=mul(mul(R,pw(g,-Z)),om); a=1/N2**2; Ji2=tot((2*a*v[0],2*a*v[1]))
# ---- Ji1: D>1. 2 int_0^1 dc fp int_0^1 dY Y^{-18/7} R Gam^{-Z}
Y1=0.15; c=cells(0,1,N2); C=(c[0][:,None],c[1][:,None]); C2=sq(C)
yt=Y1*(1/Y1)**(np.arange(N1+1)/N1); Y=(yt[:-1][None,:],yt[1:][None,:]); y=pw(Y,.5)
h=lambda x,c,y:add(sq(sub(K(1),mul(mul(c,y),x))),mul(sub(K(1),sq(c)),mul(sq(y),sq(x))))
g=cv(h,(pt_(C[0][...,None]),pt_(y[0][...,None])),(pt_(C[1][...,None]),pt_(y[1][...,None]))); R=sub(sq(add(K(1),Y)),mul(mul(K(4),C2),Y))
v=mul(mul(R,pw(g,-Z)),wt(Y[0],Y[1],-18/7)); Ja=tot((2*v[0]/N2,2*v[1]/N2))
# small Y: W=C0^{-Z} R (1+g2 Y + r)^{-Z}, R=1+(2-4c^2)Y+Y^2, g2=(1+c^2)/4, |r|<=rb Y^2, rb = sum of |coefficients| from order Y^2 on
def coef(nmax=60):
    a=[1.]; 
    for k in range(1,nmax+1): a.append(a[-1]*(1.5-k+1)/k)
    a=np.abs(a); return [float(sum(a[i]*a[n-i] for i in range(n+1))) for n in range(nmax+1)]
bn=coef(); ax=np.maximum(np.abs(xc[0]),np.abs(xc[1]))
mu=lambda n,s:float((ax+s)**n@WX[1])/C0*(1+1e-9)
rb=sum(bn[n]*float(ax**n@WX[1])/C0*(1+1e-9)*Y1**((n-4)/2) for n in range(4,60,2))+1e-6   # tail n>=60 < 1e-20 since b_n<=1, Y1^(n/2)
g2=mul(K(.25),add(K(1),C2)); YY=(np.float64(0),np.float64(Y1)); r1=(-rb,rb)
vv=add(g2,mul(r1,YY)); V=mul(vv,YY)          # v = Y*vv ; (1+v)^{-Z}=1-Z v+Z(Z+1)/2 v^2 (1+xi)^{-Z-2}
q2=mul(mul(K(Z*(Z+1)/2),sq(vv)),pw(add(K(1),(np.minimum(V[0],0),V[1])),-Z-2))
R1=sub(K(2),mul(K(4),C2))
# [R(1+v)^{-Z}]=1+Y(R1-Z g2)+Y^2 rem ; (1+v)^{-Z}=1+Y m, m=-Z vv+Y q2 ; rem=1 - Z r +q2 + R1 m + Y m
m=add(mul(K(-Z),vv),mul(YY,q2)); rem=add(add(add(K(1),mul(K(-Z),r1)),q2),add(mul(R1,m),mul(YY,m)))
rm=tot((rem[0]/N2,rem[1]/N2)); f=2*Y1**(3/7)*7/3
T0=1.; T2=(2-4/3)-Z*(1+1/3)/4      # exact c averages
lead=2*(T0*Y1**(-11/7)/(-11/7)+T2*Y1**(-4/7)/(-4/7))
Jb=mul(C0z,add((lead-1e-12,lead+1e-12),(f*rm[0],f*rm[1]))); Ji1=add(Ja,Jb)
# ---- Jii= int_0^1 2sig dsig fp int_0^{1/(1+sig)} P^{-15/7} R (G1+sig^4 G2)^{-Z} dP
sg=cells(0,1,N2); S=(sg[0][:,None],sg[1][:,None]); S2=sq(S); S4=sq(S2); ws=sg[1]**2-sg[0]**2; ws=(dn(ws),up(ws))
P1=0.2
Pm=1/(1+sg[0]); Pl=1/(1+sg[1])  # sure domain P<Pl; possible domain up to Pm
def bval(P,S,S2,S4):
    Pe=ex(P); a0,a1=pt_(S[0][...,None]),pt_(S[1][...,None])
    def h1(x,s): u=sub(K(1),mul(Pe,x)); return mul(sub(u,mul(s,Pe)),add(u,mul(s,Pe)))
    def h2(x,s): u=add(K(1),mul(mul(s,Pe),x)); return mul(sub(u,Pe),add(u,Pe))
    Se=(S[0][...,None],S[1][...,None])
    G=add(cv(h1,(a1,),(a0,)),mul(S4,cv(h2,(Se,),(Se,))))
    sp=mul(S,P); R=mul(mul(sub(sub(K(1),P),sp),add(sub(K(1),P),sp)),mul(sub(add(K(1),P),sp),add(add(K(1),P),sp)))
    R=(np.maximum(R[0],0),np.maximum(R[1],0)); return mul(R,pw(G,-Z))
fr=np.arange(N1+1)/N1
pt=P1*(Pl[:,None]/P1)**fr[None,:]; P=(pt[:,:-1],pt[:,1:]); P=(P[0]*(1-1e-15),P[1]*(1+1e-15))
v=mul(bval(P,S,S2,S4),wt(pt[:,:-1],pt[:,1:],-15/7)); v=(v[0].sum(1)*(1-1e-12),v[1].sum(1)*(1+1e-12))
PE=(Pl[:,None],Pm[:,None]); vE=mul(bval(PE,S,S2,S4),wt(PE[0],PE[1],-15/7)); v=(v[0],v[1]+np.maximum(vE[1][:,0],0)) # edge strip: integrand>=0
Jc=tot(mul(v,ws))
# small P: Y=P^2<=P1^2; G1/C0=1+Y(1/2-1.5 s^2)+r, G2/C0=1+Y(.5 s^2-1.5)+r', |r|<=rc Y^2
sh=sg[1]; rc1=np.array([sum(bn[n]*mu(n,s)*P1**(n-4) for n in range(4,60,2))+1e-6 for s in sh])   # tail n>=60: (2 P1)^{56}
rc2=np.array([sum(bn[n]*float((ax*s+1)**n@WX[1])/C0*(1+1e-9)*P1**(n-4) for n in range(4,60,2))+1e-6 for s in sh])
YY=(np.float64(0),np.float64(P1**2)); s2=sq(sg); s4=sq(s2); den=add(K(1),s4)
G=add(add(sub(K(.5),mul(K(1.5),s2)),(-rc1*P1**2,rc1*P1**2)),mul(s4,add(sub(mul(K(.5),s2),K(1.5)),(-rc2*P1**2,rc2*P1**2))))
vv=mul(G,pw(den,-1.)); V=mul(vv,YY)          # (G1+s^4G2)/(C0(1+s^4)) = 1+Y vv
mm=mul(mul(K(-Z),vv),pw(add(K(1),(np.minimum(V[0],0),np.maximum(V[1],0))),-Z-1))   # (1+v)^{-Z}=1+Y mm (mean value)
R1=sub(K(-2),mul(K(2),s2)); R2=sq(sub(K(1),s2))      # R=((1-P)^2-s^2P^2)((1+P)^2-s^2P^2)=1-2(1+s^2)Y+(1-s^2)^2Y^2
rem=add(add(R1,mul(YY,R2)),mul(add(K(1),add(mul(R1,YY),mul(R2,sq(YY)))),mm))
fac=mul(C0z,pw(den,-Z)); L=-7/8*P1**(-8/7); F=P1**(6/7)*7/6
Jd=tot(mul(mul(fac,add((L-1e-12,L+1e-12),(F*rem[0],F*rem[1]))),ws)); Jii=add(Jc,Jd)
J=mul(K(2),add(add(Ji1,Ji2),mul(K(2),Jii)))
f=lambda a:'[%.5f, %.5f]'%(float(a[0]),float(a[1]))
print('grid',NX,N1,N2,' remainder bound rb %.5f'%rb,' J1: ',f(Ji2),'+',f(Ji1),' J2:',f(Jii))
lo,hi=float(J[0]),float(J[1]); print('J in',f(J)); ok=lo>0
if CONTROL: print('RESULT certJ control coarse grid: no certificate, as it must' if not ok else 'FAILED: the control was certified'); sys.exit(int(ok))
lo,hi=np.floor(lo*100)/100,np.ceil(hi*100)/100
print('RESULT certJ J in [%.2f, %.2f], J > 0'%(lo,hi) if ok else 'FAILED: interval contains 0'); sys.exit(int(not ok))
