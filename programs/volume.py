# Numerical test of Lemma 7 of the paper (volume of the causal interval near a cusp), floating point.
# Thin lens at u = 0, x at u = 1, y at u = -S near -1/2, section function e = t^4 + a t^2 + b t + (kappa/2) eta^2.
# The volume V is found by brute force: lower envelope on a grid, no formula for the minimiser, no root finder.
# It is compared with sum A_i U_i^2, A_i from the formula of the proof. The quotient must be 1 + O(s), s = U/lambda^4,
# with a constant that does not grow when lambda gets smaller.
# usage: volume.py          the test
#        volume.py wrong    control: A_i without the factor det(1+TQ)^(1/2) that the ends of the interval produce
import numpy as np, sys
from math import pi
WRONG=sys.argv[1:2]==['wrong']
xg,wg=np.polynomial.legendre.leggauss(20); xg=(xg+1)/2; wg=wg/2
def V(W,a,b,lam):
    S=1/(2*a+2); kap=1/S+4; tot=np.zeros(len(W)); t=np.linspace(-1.25*lam,1.25*lam,1601); e=t**4+a*t*t+b*t
    for L in (S,1.):
        for y,w in zip(xg,wg):
            rr=y*y; T=L*(1-rr)/rr; mx=np.sqrt(2*T*(W.max()-e.min()))+1.25*lam; mx=min(mx,1.25*lam+3*T*lam**3*4)
            p=np.linspace(-mx,mx,1201)
            # e_T(p)=min_t e+(p-t)^2/2T ; lower envelope through the convex hull = running argmax 
            M=e[None,::4]+(p[:,None]-t[None,::4])**2/(2*T); j=M.argmin(1); jj=np.clip(j,1,M.shape[1]-2); r=np.arange(len(p))
            y0,y1,y2=M[r,jj-1],M[r,jj],M[r,jj+1]; den=y0-2*y1+y2; ev=y1-np.where(den>0,(y0-y2)**2/(8*np.where(den>0,den,1)),0)
            ar=(np.maximum(W[:,None]-ev[None,:],0)**1.5).sum(1)*(p[1]-p[0])
            tot+=w*2*y*L*rr*rr*np.sqrt(1+kap*T)*ar
    return tot*4/3*np.sqrt(2/kap)
def A(well,a,lam): # predicted: A = pi * int J det(Q^-1+P)^{1/2} du = pi sum_L int (r/L)^2 sqrt((1/q11+T)(1/kap+T))... in ordinary units, V=A' U^2
    S=1/(2*a+2); kap=1/S+4; q11=12*well**2+2*a; x,w=np.polynomial.legendre.leggauss(60); x=(x+1)/2; w=w/2; s=0
    for L in (S,1.):
        rr=x*x; T=L*(1-rr)/rr; s+=(w*2*x*L*rr*rr*np.sqrt((1/q11+T*(not WRONG))*(1/kap+T*(not WRONG)))).sum()
    return pi*s
worst=0
for lam in (.3,.15):
    for name,ah,bh in (('one well         ',.8,.3),('two equal wells  ',-1.,0.),('two unequal wells',-1.,.03)):
        a=ah*lam**2;b=bh*lam**3; r=np.roots([4,0,2*a,b]); r=r[abs(r.imag)<1e-9].real; q=r**4+a*r*r+b*r; o=np.argsort(q)
        w1=[(r[i],q[i]) for i in o if 12*r[i]**2+2*a>0]; s=np.array([.02,.04,.08,.12]); W=w1[0][1]+s*lam**4
        v=V(W,a,b,lam); pr=sum(A(t,a,lam)*np.maximum(W-e0,0)**2 for t,e0 in w1); c1=(v/pr-1)/s; worst=max(worst,abs(c1).max())
        print('lambda',lam,name,'(V/sum A_i U_i^2 - 1)/s at s = .02 .04 .08 .12:',np.round(c1,3))
ok=worst<0.35
if WRONG: print('RESULT volume control: the quotient is not 1+O(s), as it must be' if not ok else 'FAILED: control passes'); sys.exit(int(ok))
print('RESULT volume V = sum A_i U_i^2 (1+O(s)), |constant| <= %.2f'%worst if ok else 'FAILED'); sys.exit(int(not ok))
