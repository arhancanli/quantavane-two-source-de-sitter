# Exact check (sympy, rational functions) of the positivity of -L on static tau-even trace-free polar l-modes, l>=1. r_h=1, f=1-1/x.
import sympy as sp
f,J,j=sp.symbols('f J j',positive=True); x=1/(1-f)
a=sp.sqrt(f); g=sp.sqrt((J-2)/2); sJ=sp.sqrt(J)
c,e,V,G=sp.symbols('c e V G',real=True)
def P(c,e,V,G):
    T,X,K=-c+e,-c-e,c; k2=1/(4*x**3*(x-1))
    q=2*k2*x**2*((T-X)**2+V**2)+J*T**2+(sJ*X-2*a*V)**2+2*(g*V-a*G)**2+4*(a*(X-K)-sJ*V/2)**2+2*(sJ*K+a*V)**2
    q+=(J-4)*G**2+4*f*V**2-4*a*g*V*G
    return q-(2/x)*(2*T*X-2*K*(T+X)+2*K**2+V**2-G**2)
v=sp.symbols('v',real=True)
q=sp.expand(sp.simplify(P(c,e,a*sJ*v,G)))
print('J>=6: coefficient of G^2:',sp.factor(q.coeff(G,2)))
qv=sp.simplify(q.subs(G,sp.solve(sp.diff(q,G),G)[0]))     # minimum over G
M=sp.simplify(sp.hessian(qv,(c,e,v))/2)
print('matrix (c,e,v):',M.applyfunc(sp.factor))
for n in (1,2,3):
    d=sp.factor(sp.together(M[:n,:n].det())); num,den=sp.fraction(d)
    pj=sp.Poly(sp.expand(num.subs(J,6+j)),j)
    print('minor',n,'denominator',den,' coefficients in j=J-6:',[sp.factor(t) for t in pj.all_coeffs()])
# l=1: J=2, G absent
X=sp.symbols('X',positive=True) # radius
F=1-1/X; A=sp.sqrt(F)
q1=P(c,e,V,0).subs(J,2).subs(f,F)
P1=sp.simplify(sp.hessian(sp.expand(q1),(c,e,V))/2)
S=sp.Matrix([[2*F*(X-2)-8*(X-1),0,sp.sqrt(2)*A*(X-2)],[0,0,0],[sp.sqrt(2)*A*(X-2),0,-3*(X-1)]])
D=sp.diag(4,2,2)
Q=sp.simplify(P1-S.diff(X)-S*D.inv()*S/(X*(X-1)))
u0=sp.Matrix([-1,0,sp.sqrt(2)*A])/X**2
print('l=1: Q u0 =',list(sp.simplify(Q*u0)),' first order eq:',list(sp.simplify(X*(X-1)*D*u0.diff(X)-S*u0)))
de=sp.symbols('delta',real=True); w=sp.Matrix([0,e,sp.sqrt(2)*A*de])
R=sp.simplify(sp.hessian(sp.expand((w.T*Q*w)[0]),(e,de))/2).subs(X,1/(1-f))
print('Q on (e,delta):',sp.simplify(R).applyfunc(sp.factor),' det',sp.factor(sp.simplify(R.det())))
# control: the same matrix for l=0 (J=0, V=G=0) must fail to be positive at x=1
q0=P(c,e,0,0).subs(J,0); print('control l=0, c^2 coefficient at f=0:',sp.simplify(sp.diff(q0,c,2)/2).subs(f,0))
# ---- explicit assertions ----
def positive_on_unit(p):   # p must be a polynomial in f after cancellation
    n,d=sp.fraction(sp.cancel(sp.together(p))); assert d.is_number and d>0
    p=sp.Poly(sp.expand(n),f); assert p.eval(sp.Rational(1,2))>0; return sp.count_roots(p,sp.Rational(1,10**9),1-sp.Rational(1,10**9))==0
ok=sp.simplify(Q*u0)==sp.zeros(3,1) and sp.simplify(X*(X-1)*D*u0.diff(X)-S*u0)==sp.zeros(3,1)
for n in (1,2,3):
    num,den=sp.fraction(sp.factor(sp.together(M[:n,:n].det()))); assert den in (1,f)
    for t in sp.Poly(sp.expand(num.subs(J,6+j)),j).all_coeffs(): ok=ok and positive_on_unit(t)
num,den=sp.fraction(sp.together(sp.simplify(R.det()))); assert den==f or den==-f or den==1
ok=ok and positive_on_unit(num*sp.sign(den.subs(f,sp.Rational(1,2)))) and positive_on_unit(sp.expand(R[0,0]*f))
bad=sp.expand(M[:3,:3].det()*f).subs(J,2)   # control: the pointwise criterion must fail for l=1
ctl=bool(bad.subs(f,sp.Rational(1,3))>0 and M[0,0].subs(J,2).subs(f,sp.Rational(1,100))>0)
print('CLAIM static positivity:',bool(ok),' control (must be False):',ctl)
import sys; sys.exit(0 if ok and not ctl else 1)
