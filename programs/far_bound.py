# far_bound.py : the region r >= 10 r_h/3 (x<=3/10) by hand, exact fractions. For holes with T''(r_h)>=0, every charge, every l>=2, both deformations of charged_gb6.
# With z=e t/12 at r_h: T''(r_h)>=0 is 6-t^2-12z>=0, t=5/2-(5/2)A/s^2-(3/2)z, s=1+2aK; hence A/s^2 >= 1-2 sqrt(6)/5 =: k. Then
#  Y <= A(1+Z), Z=(8/3)x^5/k;  t <= (5/2)Z/(1+Z);  J >= 3(2-t)^2/(3-t)^2;  q <= sqrt(1+Z);  mu >= c Q^2, c=8/5 (all holes) or 7 (om>=9/10);
#  e <= 24x^3/(5c-8x^3);  X/(rf') <= R=2/(1-(4/(5-3b)) q/(1+q)), b=(x^3/c)/(1-x^3/c);  p f/(rf') <= A1=max(R/6,1/2);  p X f/(rf')^2 <= A2=max(R^2/6,R/4);
#  (C) p/(rf')^2 >= J(1-g)^2/2 - (A2/2)(3g+(1-g)e) - (e/8)(1-g+3A1)^2, g=sg in [g0,g1] on the interval. All bounds get worse with x, so x=upper end is used.
from fractions import Fraction as Fr
from math import isqrt
import sys
def up(q,d=10**12): return Fr(isqrt(q.numerator*d*d//q.denominator)+1,d)   # >= sqrt(q)
def low(x0,x1,c,S0,S1):
    k=1-2*up(Fr(6))/5; Z=Fr(8,3)*x1**5/k; t=Fr(5,2)*Z/(1+Z)
    if t>=2: return None
    J=3*(2-t)**2/(3-t)**2; q=up(1+Z); y=x1**3/c; b=y/(1-y); d=1-4/(5-3*b)*q/(1+q)
    if d<=0: return None
    R=2/d; A1=max(R/6,Fr(1,2)); A2=max(R*R/6,R/4); e=24*x1**3/(5*c-8*x1**3); g0,g1=((S0+S1*(1-x))/20 for x in (x1,x0))
    return J*(1-g1)**2/2-A2/2*(3*g1+(1-g0)*e)-e/8*(1-g0+3*A1)**2
P={'all holes, sg=h/10':(Fr(8,5),Fr(0),Fr(2)),'om>=9/10, sg=(1+3h)/40':(Fr(7),Fr(1,2),Fr(3,2))}; ok=True
for name,(c,S0,S1) in P.items():
    v=[low(a,b,c,S0,S1) for a,b in ((Fr(0),Fr(1,4)),(Fr(1,4),Fr(3,10)))]; ok&=all(w is not None and w>0 for w in v); print('far:',name,'lower bounds on x in [0,1/4], [1/4,3/10]:',' '.join('%.4f'%float(w) for w in v))
w=low(Fr(3,10),Fr(2,5),*P['all holes, sg=h/10']); print('far: control, [3/10,2/5] must fail:',w is None or w<=0); ok&=(w is None or w<=0); sys.exit(not ok)
