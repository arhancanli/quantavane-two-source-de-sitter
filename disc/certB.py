# Program B (scipy + numpy double precision with explicit error terms; no ball arithmetic, no power series). Usage: certB.py g1 g2   for q(v)=1+g1(v-3/2)+g2(v-3/2)^2
# F(W) = -(1/2 pi i) int_{Re t=-1/2} I(t) W^-t dt,  I(t)=Gamma(t+2)Gamma(t)Gamma(1-t/2) q(1-t/2);  g(Z) = -(4/sqrt6) F(W), W=Z/(4 sqrt(pi/24)).
# Points: trapezoid rule on the line, error (M(-0.9)+M(-0.1))/(2 pi (e^{2 pi 0.4/h}-1)) plus the cut-off tails.
# Between points: |dF/dln y| <= min_c y^{-c} D_c (c in (-1,0) u (0,2)), and <= (sqrt pi/2) y + y^{3/2} D_{-3/2} (contour moved over the pole t=-1).
# Ends: |F-(sqrt pi/2)W| <= |W|^{3/2} E_{-3/2};  |F-q(1)| <= |W|^{-c} E_c, 0<c<2. Constants: trapezoid sums of positive analytic integrands, enlarged by 2 per cent.
import sys, numpy as np
from fractions import Fraction as Fr
from scipy.special import loggamma
g1,g2=[float(Fr(x)) for x in sys.argv[1:3]]; q=lambda v:1+g1*(v-1.5)+g2*(v-1.5)**2; P=np.pi
def line(c,h,T1,T2):                                   # I(c+i tau) e^{-i pi t} on the grid
    t=c+1j*np.arange(-int(round(T1/h)),int(round(T2/h))+1)*h
    return t,np.exp(loggamma(t+2)+loggamma(t)+loggamma(1-t/2)-1j*P*t)*q(1-t/2)
def E(c,p,h=0.1):                                      # (1/2pi) int |t|^p |I| e^{pi tau} dtau, 2 per cent reserve; e^{pi|tau|} on the other half line for all |arg W|<=pi
    t,v=line(c,h,0,70); return float(1.02*2*np.sum(np.abs(t)**p*np.abs(v)*np.where(t.imag==0,.5,1))*h/(2*P))
h=1/16; T1,T2=14,70; t,v=line(-.5,h,T1,T2); wt=-h/(2*P)*v
cs=[-.9,-.5,-.1,.1,.5,1.,1.5]; D={c:E(c,1) for c in cs+[-1.5]}; E0={c:E(c,0) for c in (-1.5,-.9,-.1,1.,1.5)}
y0,Y=1e-2,3e2; n=3000; l=np.linspace(np.log(y0),np.log(Y),n+1); d=l[1]-l[0]; yv=np.exp(l)
err=(E0[-.9]*Y**.9+E0[-.1]*Y**.1)/(np.exp(2*P*.4/h)-1)+3*np.abs(wt[[0,-1]]).max()*Y**.5/h+1e-12*np.abs(wt).sum()*Y**.5     # quadrature + tails + rounding
F=np.concatenate([np.exp(-np.outer(b,t))@wt for b in np.array_split(l,8)])
Lip=np.min([np.maximum(yv[:-1]**-c,yv[1:]**-c)*D[c] for c in cs]+[np.sqrt(P)/2*yv[1:]+yv[1:]**1.5*D[-1.5]],axis=0)
ratio=(Lip*d+2*err)/np.abs(F[:-1]); assert ratio.max()<1,("grid too coarse",ratio.max(),yv[ratio.argmax()])
lo=y0**.5*E0[-1.5]/(np.sqrt(P)/2); hi=min(E0[c]*Y**-c for c in (1.,1.5))/q(1.); assert lo<1 and 0<hi<1,(lo,hi)
turn=np.angle(F[1:]/F[:-1]).sum(); N=(-turn-np.angle(-F[0])+np.angle(F[-1]))/P-1
low=((np.abs(F[:-1])-Lip*d-err)/np.minimum(yv[:-1]*.8862,q(1.))).min()
print("g1,g2",g1,g2,"zeros N = %.9f"%N,"| point error %.1e, largest step/|F| %.3f, small end %.3f, large end %.3f, |F|/min(.886y,q1) >= %.3f"%(err,ratio.max(),lo,hi,low))
for yy in (.1,1,5,20,60): z=(np.exp(-np.log(yy)*t)@wt); print("F(-%g+i0) = %.12f %+.12fi"%(yy,z.real,z.imag))
