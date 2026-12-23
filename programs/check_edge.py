# EXACT (sympy). The algebra of the edge theorem (Section 5 of the paper): the limit problem on the half-space Z^1 > 0 of flat space.
# In momentum space Z^a acts as i d/dk_a and the pair part of the first-order generator is
#   S(N1) = |D| N1 |D| + d_a N1 d_a   ->   |k| N1 |k| - k_c N1 k_c .
import sympy as sp
failed=0
def check(name,value,expected=True):
    global failed
    good=(bool(value)==expected); failed+=not good
    print(('ok      ' if good else 'FAILED  ')+name+('' if expected else '   [control: must be false]'))
kap,R,th,ze=sp.symbols('kappa R theta zeta',real=True)
for n in (3,):
    k=sp.symbols('k1:%d'%(n+1),real=True); w=sp.sqrt(sum(x*x for x in k)); psi=sp.Function('psi')(*k)
    A=sp.Matrix(n,n,lambda i,j:sp.Symbol('A%d%d'%tuple(sorted((i+1,j+1))),real=True))
    Akk=sum(A[i,j]*k[i]*k[j] for i in range(n) for j in range(n)); trA=A.trace()
    # order zero: N0 = kappa Z^1 (the boost) has no pair part
    b0=sp.I*kap*(w*sp.diff(w*psi,k[0])-sum(c*sp.diff(c*psi,k[0]) for c in k))
    check('n=%d  boost lapse kappa Z^1: no pair part'%n, sp.simplify(b0)==0)
    # order one: N1 = (kappa/2) A_ab Z^a Z^b -> -(kappa/2) A_ab d_a d_b
    S=0; S_wrong=0
    for i in range(n):
        for j in range(n):
            t=w*sp.diff(w*psi,k[i],k[j]); u=sum(c*sp.diff(c*psi,k[i],k[j]) for c in k)
            S+=-(kap/2)*A[i,j]*(t-u); S_wrong+=-(kap/2)*A[i,j]*t
    target=-(kap/2)*(trA-Akk/w**2)*psi
    check('n=%d  S(N1) is the multiplier -(kappa/2)(tr A - A(k,k)/|k|^2)'%n, sp.simplify(sp.expand(S-target))==0)
    check('n=%d  the same without the gradient term'%n, sp.simplify(sp.expand(S_wrong-target)).subs({x:i+2 for i,x in enumerate(k)}).doit()==0, False)
    # M(k) = (kappa/2)(tr A - A(k,k)/|k|^2) + p vanishes for all k only if A = theta 1 and p = -(n-1) theta kappa/2
    p=sp.Symbol('p',real=True)                                          # kappa = 1 here
    pol=sp.Poly(sp.expand((trA/2+p)*w**2-Akk/2),*k); unk=sorted(set(A),key=str)+[p]
    sol=sp.solve(pol.coeffs(),[x for x in unk if x!=A[0,0]],dict=True)
    want={A[i,j]:(A[0,0] if i==j else 0) for i in range(n) for j in range(i,n) if (i,j)!=(0,0)}; want[p]=-sp.Rational(n-1,2)*A[0,0]
    check('n=%d  M = 0 for all k only if A = theta 1, p = -(n-1) theta kappa/2'%n, len(sol)==1 and all(sp.simplify(sol[0][x]-want[x])==0 for x in want))
    sol0=sp.solve(sp.Poly(pol.as_expr().subs(p,0),*k).coeffs(),sorted(set(A),key=str),dict=True)
    check('n=%d  without extra term (p = 0): only A = 0'%n, len(sol0)==1 and all(v==0 for v in sol0[0].values()) and len(sol0[0])==len(set(A)))
# round ball of radius R: rho = R - r, theta = -1/R, N = (R^2-r^2)/(2R), kappa = 1
n,rho=sp.symbols('n rho',positive=True); N=sp.expand(((R**2-(R-rho)**2)/(2*R))); a=N.coeff(rho,2)
check('ball: N = rho + theta rho^2/2 with theta = -1/R', sp.simplify(a-(-1/R)/2)==0 and N.coeff(rho,1)==1)
r=sp.Symbol('r',positive=True); lap=lambda f:sp.diff(f,r,2)+(n-1)/r*sp.diff(f,r); Nr=(R**2-r**2)/(2*R)
Pz=sp.simplify(-2*ze*lap(Nr)); need=-(n-1)*(-1/R)/2
check('ball: coupling zeta gives P = 2 n zeta/R, needed P = (n-1)/(2R): equal at zeta = (n-1)/(4n)', sp.simplify(Pz-2*n*ze/R)==0 and sp.simplify((Pz-need).subs(ze,(n-1)/(4*n)))==0)
check('ball: the minimal tensor (zeta = 0) is enough', sp.simplify((Pz-need).subs(ze,0))==0, False)
# general edge, coupling zeta: P on the edge = -2 zeta kappa (tr k + 2a) with tr k = (n-1) theta, 2a = theta
eq=sp.factor(-2*ze*((n-1)*th+th)+(n-1)*th/2)
check('coupling zeta: the edge condition is theta (4 n zeta - (n-1)) = 0', sp.simplify(eq+th*(4*n*ze-(n-1))/2)==0)
# exact boost on a bent slice Z^0 = (eps/2) K_ab Z^a Z^b with K_ij = 0 (i,j along the edge): h, N unchanged at order eps, shift as used in Lemma 6
eps=sp.Symbol('eps'); Z=sp.symbols('Z1:4'); K11,K12,K13=sp.symbols('K11 K12 K13'); K=sp.Matrix([[K11,K12,K13],[K12,0,0],[K13,0,0]])
f=eps/2*(sp.Matrix(Z).T*K*sp.Matrix(Z))[0]; eta=sp.diag(-1,1,1,1); first=lambda e:sp.expand(sp.diff(e,eps).subs(eps,0))
e_=[sp.Matrix([sp.diff(f,Z[i])]+[1 if j==i else 0 for j in range(3)]) for i in range(3)]; nu=sp.Matrix([1]+[sp.diff(f,z) for z in Z]); xi=sp.Matrix([kap*Z[0],kap*f,0,0])
ip=lambda x,y:(x.T*eta*y)[0]
check('bent slice: h and N unchanged at order eps', all(first(ip(e_[i],e_[j]))==0 for i in range(3) for j in range(3)) and first(-ip(xi,nu))==0)
b=[first(ip(xi,e_[i])) for i in range(3)]
check('bent slice: shift = -kappa (Z^1)^2 (K_11/2, K_1i)', all(sp.expand(b[i]+kap*Z[0]**2*(K11/2,K12,K13)[i])==0 for i in range(3)))
print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); raise SystemExit(1 if failed else 0)
