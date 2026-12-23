"""O6-planes along e1,e2,e3 and D4-branes along e4, rank one (Q = -nxz theta theta^T, theta = e6): the fields in 15 letters, and the 18 basic relations (module).
Brackets: [e4,e5] = -p e1, [e2,e3] = -np e1, [e6,e4] = x e2 + Fhb e1, [e6,e5] = y e2 + z e3 - Fha e1, [e6,e2] = -nz e4, [e6,e3] = ny e4 - nx e5.
T = -t_4 > 0 is the D4 charge, t = t_6, L = Lambda.  In this frame dF2 - F0 H = -t e456 and dF4 - H F2 = -T e12356."""
import os, sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.dirname(HERE)]
import equations_a as EA
from flint import fmpq_mpoly_ctx, Ordering, fmpq
N='x y z n p a b F g h k c q w T t L'.split(); ctx=fmpq_mpoly_ctx.get(N,Ordering.degrevlex)
x,y,z,n,p,a,b,F,g,h,k,c,q,w,T,t,L=ctx.gens(); one=ctx.constant(1); half=one*fmpq(1,2)
sg=h-n*k
def algebra(): return {(1,4,5):-p,(1,2,3):-n*p,(2,6,4):x,(1,6,4):F*h*b,(2,6,5):y,(3,6,5):z,(1,6,5):-F*h*a,(4,6,2):-n*z,(4,6,3):n*y,(5,6,3):-n*x}
def fluxes():
    H={(4,5,6):F*h,(2,3,6):F*k,(2,3,4):n*p*a,(2,3,5):n*p*b,(1,2,6):n*a*z,(1,3,6):n*(b*x-a*y)}
    F2={(1,4):F*a,(1,5):F*b,(1,6):F*g,(2,6):-a*w,(2,4):-(sg*y+b*c-g*w),(3,4):-(sg*z+b*q),(2,5):sg*x+a*c,(3,5):a*q}
    F4={(1,2,4,6):-w,(1,2,4,5):c,(1,3,4,5):q}; return H,F2,F4
def sources(): return [(6,{(i,i):one for i in (1,2,3)},'s',t),(4,{(4,4):one},'s',-T)]
def residuals():
    """all residuals of program A with these fields, sources of the Bianchi identities included; returns (those that do not vanish identically, number of equations)"""
    H,F2,F4=fluxes(); out=EA.residuals(6,4,algebra(),L,H,{0:{():F},2:F2,4:F4,6:{}},sources(),half)
    out[('BI',4,5,6)]=out.get(('BI',4,5,6),0*one)+t; out[('BI',1,2,3,5,6)]=out.get(('BI',1,2,3,5,6),0*one)+T
    return {K:v for K,v in out.items() if type(v) is not int and v!=0},len(out)
# abbreviations of the paper
s=a*a+b*b; r=b*c-g*w; u=n*x*z; NN=x*x+y*y+z*z; m=a*x*c+y*r+b*z*q; D=1-sg*sg+n*n; W=w*w*(1+a*a); t1=n*(b*x-a*y); Th1=t1*t1; Th2=n*n*a*a*z*z; Th=Th1+Th2
P=n*n*p*p*(1+s)+F*F*k*k; Pi=n*n*p*p+F*F*(1-h*h); C=p*F*g; nu=1+n*n*(1+s); f2=F*F; Q3=W+r*r+(1+a*a)*c*c; Q1=Q3+(1+s)*q*q; O=1-sg
R1=b*r+(1+a*a)*c+sg*(a*x+b*y); E12=y*(D+n*n*a*a)-sg*r-n*n*a*b*x
# the 18 relations (left side minus right side); K1 is multiplied by n; Lambda = L is kept as a letter
REL={'VI':P-(6*L-T-Th-n*n*NN+2*u),'E22':z*z*(D+n*n*a*a)-(24*L-2*T+2*u-(1+s)*q*q),'E11':x*x*(D+n*n*b*b)-(12*L+2*u+n*n*a*b*x*y+sg*a*x*c),
 'Tq':(1+s)*q*q+sg*b*z*q-8*L+T,'Tn':T-n*z*((1+s)*q+sg*b*z),'Q3':Q3-4*L+sg*(a*x*c+y*r),'VII':W+r*r-4*L-b*c*(r+sg*y)+sg*r*y,
 'Z4':a*(n*n*(y*y+z*z)+Pi-c*c-q*q-w*w)-n*n*b*x*y-sg*x*c,'Z5':b*(n*n*x*x+Pi-q*q)-n*n*a*x*y-sg*(y*c+z*q)-r*c,'Edb':x*y*D+a*b*Pi-(sg*x*r+a*sg*y*c+a*c*r+a*sg*z*q+a*b*q*q),
 'III':f2*((1-h*h)*(1+s)-k*k)-14*L-W,'II':p*p*nu-f2*g*g-W-10*L,'J':C*(h+n*k)-4*L+f2*g*g+W,'B2':f2*k-n*(sg*NN+m+C),
 'n*K1':(1-h)*(f2*(n*h*(1+s)+k)-2*n*C)-34*n*L,'Cor':f2*(1+s)*(1-h)**2+(p+F*g)**2-P+8*L-Th+Q1+O*O*NN-n*n*NN-2*O*m}
