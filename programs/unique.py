# unique.py : at every zero x0 of Q in the allowed range exactly one common zero of eq0, eq1, eq2 satisfies eq3; it is real and is the point of the
# published table. Ball arithmetic. Since R(x0)=0 and eq3 is not zero at the 17 other common zeros, eq3 vanishes at the remaining one. Together with the lemma of the paper (every fixed point has Q(x)=0) this makes the two tables complete.
from flint import arb,acb,fmpz,fmpz_poly,ctx
from elim import load,common_zeros
ctx.prec=3000
# published values: Table 2 of arXiv:2110.14688 (lambda=infinity: u_s,v1,v2,v3) and Table I of arXiv:2411.13574 (lambda,u_s,v1,v2,v3)
INF=['0.01950 0.4994 -2.498 2.999','0.04180 -0.01237 -0.4204 1.321','0.05530 -0.2266 0.4136 0.7177','12.28 -215.1 -6.007 -2.210','21.60 -17.22 -11.43 1.855','440.4 -13566 -2.467 2.967','571.9 -9.401 13.50 -18.25','950.6 -61.35 11.86 3.064']
FIN=['0.1787 60.57 -928.4 -6.206 -1.711','0.2773 390.6 -19.88 -12.45 2.341','0.3288 5.453e4 3.798e8 -48.66 4.736','0.3289 5.732e4 -4.125e8 -49.17 4.734','0.333332 3.528e11 -6.595e23 -1.950e8 4.667']
def agrees(b,s):                       # does the ball b round to the printed decimal s (one unit of the last printed digit allowed)?
    m,_,e=s.partition('e'); d=len(m.partition('.')[2]); u=arb(10)**(int(e or 0)-d); return bool(abs(b-arb(m)*arb(10)**int(e or 0))<=u)
def zero_near(Q,a):                    # ball of radius 2^-2400*x with a proved sign change of Q, near the approximate zero a (Newton's method)
    x=arb(a); d=Q.derivative()
    for _ in range(14): x=(x-Q(x)/d(x)).mid()
    e=abs(x)*arb(2)**-2400; l,r=Q((x-e).lower()),Q((x+e).upper()); assert bool(l*r<0),'no sign change'
    return x+e*arb(0,1.01)
# approximate zeros; count.py proves that there are no others in the allowed range (8 and 5)
X0={'inf':['0.01949824737627','0.04179927790881','0.0553011790737','12.27889321964','21.60474990089','440.4169527276','571.9196779685','950.5530884346'],
    'fin':['24.81264528257','62.57998478271','738.4707720669','757.0897695798','1878306.671752']}
for name,tab in (('inf',INF),('fin',FIN)):
    S,_=load(name); Q=fmpz_poly([fmpz(z) for z in open('Q_%s.txt'%name).read().split()]); assert Q.gcd(Q.derivative()).degree()==0
    R=[zero_near(Q,a) for a in X0[name]]; assert all(bool(x<y) for x,y in zip(R,R[1:])) and R[0]>0 and (name=='inf' or R[0]>5)
    assert len(R)==len(tab),(len(R),len(tab))
    for x,line in zip(R,tab):
        _,Z=common_zeros(S,acb(x),300); hit=[z for z in Z if z[3].contains(0)]; assert len(hit)==1,'number of solutions %d'%len(hit)
        v=hit[0][:3]; assert all(z.imag.contains(0) for z in v)      # the solution is unique, hence equal to its complex conjugate: real
        u=x if name=='inf' else x*x/10-1; val=[u]+[z.real for z in v]
        if name=='fin': l=(x*x-15*x+20)/(3*x*(x-5)); assert 0<l and l<arb(1)/3; val=[l]+val
        assert all(agrees(b,s) for b,s in zip(val,line.split())),(line,[b.str(8) for b in val])
        print(name,'x =',x.str(15,radius=False),': one solution',' '.join(b.str(10,radius=False) for b in val),'; smallest |eq3| at the 17 others above',min((abs(z[3]).lower() for z in Z if z is not hit[0]),key=float).str(3,radius=False))
    _,Z=common_zeros(S,acb(R[0]*arb('1.001')),300); assert not any(z[3].contains(0) for z in Z); print(name,'control: no solution at 1.001 times the first zero')
print('8 fixed points at lambda=infinity with u_s>0; 5 at finite lambda outside [1/3,1] with u_s>0, all with 0<lambda<1/3')
print('RESULT ALL CHECKS PASSED')
