"""The compact quotient of the O4/D6 solution: an ordinary six-torus with coordinates (y1,y2,y3,y4,x,y6) and the coframe
 e1=cos(th) dy1+(nu/om) sin(th) dy4, e4=(al/om) sin(th) dy1+cos(th) dy4, e2=dy2+(c/nu)(e1-dy1), e3=dy3, e5=dx, e6=dy6, th=om x, om=sqrt(-al nu).
Each coefficient is written as A cos(th)+B sin(th)+C, so derivatives are exact up to rounding.  Checks: structure equations, periods, O4 involution, O4 loci, D6 leaves."""
import math,itertools as it
from torus_hand_check import values
v=values(); al,nu,c=v['al'],v['nu'],v['c']; om=math.sqrt(-al*nu); I=range(1,7)
E={1:{1:(1,0,0),4:(0,nu/om,0)},4:{1:(0,al/om,0),4:(1,0,0)},2:{2:(0,0,1),1:(c/nu,0,-c/nu),4:(0,c/om,0)},3:{3:(0,0,1)},5:{5:(0,0,1)},6:{6:(0,0,1)}}
val=lambda t,x:t[0]*math.cos(om*x)+t[1]*math.sin(om*x)+t[2]; der=lambda t,x:om*(t[1]*math.cos(om*x)-t[0]*math.sin(om*x))
f={(4,1,5):al,(1,4,5):nu,(2,4,5):c}; M=lambda x:[[val(E[a].get(j,(0,0,0)),x) for j in I] for a in I]; bad=0
for x in (0.,.1,.37,.8):
    m=M(x)
    for a in I:                            # de^a = m'_aj dx^dy^j ; required: -f^a_{b5} e^b^e^5 = +f^a_{b5} dx^e^b
        for j in I: bad=max(bad,abs(der(E[a].get(j,(0,0,0)),x)-sum(f.get((a,b,5),0)*m[b-1][j-1] for b in I)))
print('om = %.9f, period of x 2 pi/om = %.9f; structure equations, largest defect %.1e'%(om,2*math.pi/om,bad))
per=max(abs(p-q) for r,s in zip(M(.3),M(.3+2*math.pi/om)) for p,q in zip(r,s)); print('periodic in x: defect %.1e'%per)
s=lambda i:1 if i==4 else -1               # involution y4 -> y4, all other coordinates -> minus
inv=max(abs(s(j)*M(-x)[a-1][j-1]-s(a)*M(x)[a-1][j-1]) for x in (.1,.37) for a in I for j in I); print('involution: e4 -> e4, e_i -> -e_i, defect %.1e; fixed circles %d'%(inv,len(list(it.product((0,.5),repeat=5)))))
vol=max(abs(M(x)[0][0]*M(x)[3][3]-M(x)[0][3]*M(x)[3][0]-1) for x in (.1,.37,.8)); print('e^123456 = dy1 dy2 dy3 dy4 dx dy6 up to order, defect %.1e'%vol)
for x in (0,math.pi/om/2,math.pi/om): m=M(x); print('  D6 leaf e4=e5=e6=0 at x=%.6f: %.6f dy1 + %.6f dy4 = 0'%(x,m[3][0],m[3][3]))
half=max(abs(M(.2)[3][j]+M(.2+math.pi/om)[3][j]) for j in range(6)); print('  e4 changes sign under x -> x + pi/om: defect %.1e'%half)
print('RESULT all defects below 1e-12:',max(bad,per,inv,vol,half)<1e-12)
