# Exact identities of the paper in rational arithmetic.
# usage: exact.py            all identities
#        exact.py wrong      control: one layer coefficient is changed, the identities must fail
import sys
from fractions import Fraction as F
from itertools import product
WRONG=sys.argv[1:2]==['wrong']; bad=[]
def check(name,ok): print(('ok   ' if ok else 'NOT  ')+name); bad.append(name) if not ok else None
def rf(z,n):
    r=F(1)
    for i in range(n): r*=z+i
    return r
P=lambda c,z:sum(F(ci)*rf(F(z),i) for i,ci in enumerate(c))      # int s^{z-1} sum c_i s^i e^{-s} ds = Gamma(z) P(z)
def dP(c,z):                                                     # derivative, by the product rule
    return sum(F(ci)*sum(rf(F(z),j)*rf(F(z)+j+1,i-j-1) for j in range(i)) for i,ci in enumerate(c))
fact=lambda n:1 if n<2 else n*fact(n-1)
f4=[F(1),F(-9 if not WRONG else -10),F(8),F(-4,3)]; f5=[F(1),F(-151,9),F(247,9),F(-32,3),F(28,27)]
f2=[F(1),F(-2),F(1,2)]; f3=[F(1),F(-27,8),F(9,8)]
check('layers 1,-9,16,-8 and 1,-151/9,494/9,-64,224/9',[f4[i]*fact(i) for i in range(4)]==[1,-9,16,-8] and [f5[i]*fact(i) for i in range(5)]==[1,F(-151,9),F(494,9),-64,F(224,9)])
pts=[F(k,3) for k in range(-6,9)]
check('P(z) = -(4/3)(z-1/2)(z-1)(z-3/2)',all(P(f4,z)==-F(4,3)*(z-F(1,2))*(z-1)*(z-F(3,2)) for z in pts))
check('P(9/7) = 22/343',P(f4,F(9,7))==F(22,343))
check('five layers: P5(z) = P(z)(1-7z/9), P5(9/7) = 0, P5(11/7) = 40/3087',all(P(f5,z)==P(f4,z)*(1-7*z/9) for z in pts) and P(f5,F(9,7))==0 and P(f5,F(11,7))==F(40,3087))
check('five layers: 6 P5\'(3/2) = -P\'(3/2) and 6 P5\'(1) = (4/3) P\'(1)',6*dP(f5,F(3,2))==-dP(f4,F(3,2)) and 6*dP(f5,1)==F(4,3)*dP(f4,1))
check('zeros in d = 2: 1, 2; in d = 3: 2/3, 4/3',P(f2,1)==P(f2,2)==0 and P(f3,F(2,3))==P(f3,F(4,3))==0)
e=lambda d:1+F(2,d)-F(9,2*d-1)
check('exponents 1+2/d-9/(2d-1): d = 3: -2/15, d = 4: 3/14, d = 5: 2/5',[e(3),e(4),e(5)]==[F(-2,15),F(3,14),F(2,5)])
# tau-theta^4-a theta^2-b theta = (l^2-(theta-c)^2)((theta+c)^2+s l^2), c=-p l/2: tau=l^4(1-p^2/4)(p^2/4+s), a=l^2(s-1-p^2/2), b=l^3 p(1+s)
def jac(p,s):    # at l=1: determinant of d(tau,a,b)/d(l,p,s)
    t=(1-p*p/4)*(p*p/4+s); a=s-1-p*p/2; b=p*(1+s)
    m=[[4*t,-p/2*(p*p/4+s)+(1-p*p/4)*p/2,1-p*p/4],[2*a,-p,F(1)],[3*b,1+s,p]]
    return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
res=lambda p,s:((1-p)**2+s)*((1+p)**2+s)
grid=[(F(i),F(j)) for i,j in product(range(-5,6),range(-4,5))]    # more points than the degree in p and in s
def quartic(p,s,x): t=(1-p*p/4)*(p*p/4+s); th=x-p/2; return t-th**4-(s-1-p*p/2)*th**2-p*(1+s)*th
check('factorisation of the quartic',all(quartic(p,s,F(x))==(1-F(x)**2)*((F(x)-p)**2+s) for p,s in grid for x in range(-3,4)))
check('|d(tau,a,b)/d(l,p,s)| = 2 l^8 ((1-p)^2+s)((1+p)^2+s)',all(abs(jac(p,s))==2*abs(res(p,s)) for p,s in grid) and len({jac(p,s)/res(p,s) for p,s in grid if res(p,s)})==1)
if WRONG: print('RESULT exact control: identities fail, as they must' if bad else 'FAILED: control passes'); sys.exit(not bad)
print('RESULT exact all identities hold' if not bad else 'FAILED: '+str(bad)); sys.exit(bool(bad))
