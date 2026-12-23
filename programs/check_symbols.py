# EXACT (sympy). The symbols and the curvature formula of Sections 4 and 5 of the paper.
import sympy as sp
failed=0
def check(name,value,expected=True):
    global failed
    good=(bool(value)==expected); failed+=not good
    print(('ok      ' if good else 'FAILED  ')+name+('' if expected else '   [control: must be false]'),flush=True)
eps,t=sp.symbols('eps t'); n=3
# --- A. Riccati symbol of a Hadamard state, metric -dt^2+h(t), h = 1 + 2 t K + t^2 L (n=3, spatially homogeneous)
k=sp.symbols('k1:4',real=True); sy=lambda a:sp.Matrix(3,3,lambda i,j:sp.Symbol(a+''.join(map(str,sorted((i,j)))),real=True))
K,L=sy('K'),sy('L'); kv=sp.Matrix(k); k2=(kv.T*kv)[0]; w=sp.sqrt(k2)
hinv2=sp.expand(4*(kv.T*K*K*kv)[0]-(kv.T*L*kv)[0])           # t^2 coefficient of h^{ab}k_a k_b
kk=k2-2*t*(kv.T*K*kv)[0]+t**2*hinv2
trK=K.trace()+t*(L.trace()-2*(K*K).trace())                  # K^a_a(t) = 1/2 tr h^-1 h' up to O(t^2)
W1=sp.sqrt(kk)                                                # phi_t=-i Om phi :  i Om' + Om^2 + i trK Om - h^{ab}k_a k_b = 0
W0=-sp.I*(sp.diff(W1,t)+trK*W1)/(2*W1)
Wm=-(sp.I*sp.diff(W0,t)+W0**2+sp.I*trK*W0)/(2*W1)
at0=lambda e:sp.simplify(e.subs(t,0))
Kkk=(kv.T*K*kv)[0]/k2; Lkk=(kv.T*L*kv)[0]/k2
check('A1 Omega_0 = -(i/2)(tr K - K(k,k))',sp.simplify(at0(W0)+sp.I/2*(K.trace()-Kkk))==0)
check('A1 the same with tr K alone',sp.simplify(at0(W0)+sp.I/2*K.trace())==0,False)
L2=sy('M'); d=at0(Wm)-at0(Wm).subs({L[i,j]:L2[i,j] for i in range(3) for j in range(3)},simultaneous=True)
D=L-L2                                                        # K_ab(t)=K+tL so D is the difference of dK_ab/dt
check('A2 difference of Omega_-1 = -(tr D - D(k,k))/(4|k|), D = difference of dK/dt',sp.simplify(d+(D.trace()-(kv.T*D*kv)[0]/k2)/(4*w))==0)
# --- A3. frozen flow with an extra term Q phi pi: symbols constant in x: Om N Om = N k^2 - 2 i Q Om, so Om_0 = -i Q/N
NN,QQ,lam=sp.symbols('N Q Lambda',positive=True); o0,o1=sp.symbols('o0 o1'); Om=lam*w+o0+o1/lam
ex=sp.expand(NN*Om**2-NN*lam**2*k2+2*sp.I*QQ*Om); sol=sp.solve(ex.coeff(lam,1),o0)
check('A3 extra term Q phi pi: the frozen Omega_0 changes by -i Q/N',len(sol)==1 and sp.simplify(sol[0]+sp.I*QQ/NN)==0)
# --- B. static flow, h flat, N = 1+eps nu(x): Omega-hat to first order in eps, exact kernel in momentum space
c,q,z=sp.symbols('c q z',positive=True)                       # p=k+z q/2, p'=k-z q/2, |k|=1, angle cosine c
P=sp.sqrt(1+z*q*c+z**2*q**2/4); Q=sp.sqrt(1-z*q*c+z**2*q**2/4); dot=1-z**2*q**2/4
ker=(dot-P*Q)/(P+Q)
check('B  static flow, flat slice: first-order kernel = -(q^2-(k.q)^2)/(4|k|) + ...',sp.simplify(sp.series(ker,z,0,3).removeO()+z**2*q**2*(1-c**2)/4)==0)
# --- C. frozen metric near the edge, D=4: h=drho^2+(1+2 eps rho k_ij)dy dy + eps^2.., N=kap rho(1+eps(a rho+c.y)), beta=eps rho^2 b
T,r,y,zz=X=sp.symbols('T rho y z'); kap=sp.symbols('kappa',positive=True); a,c1,c2,b0,b1,b2=sp.symbols('a c1 c2 b0 b1 b2')
k11,k12,k22=sp.symbols('k11 k12 k22')
h=sp.Matrix([[1,0,0],[0,1+2*eps*r*k11,2*eps*r*k12],[0,2*eps*r*k12,1+2*eps*r*k22]])
N=kap*r*(1+eps*(a*r+c1*y+c2*zz)); be=eps*r**2*sp.Matrix([b0,b1,b2])      # c1,c2 = tangential gradient of kappa, kept as a test
tr1=lambda e:sum(sp.expand(sp.simplify(sp.diff(e,eps,j).subs(eps,0)))*eps**j/sp.factorial(j) for j in (0,1))
g=sp.zeros(4); g[0,0]=-kap**2*r**2*(1+2*eps*(a*r+c1*y+c2*zz))
for i in range(3):
    g[0,i+1]=g[i+1,0]=be[i]
    for j in range(3): g[i+1,j+1]=h[i,j]
g0=g.subs(eps,0); g0i=g0.inv(); g1=g.diff(eps); gi=(g0i-eps*g0i*g1*g0i)
Gam=[[[tr1(sum(gi[l,m]*(sp.diff(g[m,i],X[j])+sp.diff(g[m,j],X[i])-sp.diff(g[i,j],X[m])) for m in range(4))/2) for j in range(4)] for i in range(4)] for l in range(4)]
def Rie(l,i,j,m): # R^l_{i j m}
    return tr1(sp.diff(Gam[l][i][m],X[j])-sp.diff(Gam[l][i][j],X[m])+sum(Gam[l][j][s]*Gam[s][i][m]-Gam[l][m][s]*Gam[s][i][j] for s in range(4)))
nv=[(1/(kap*r))*(1-eps*(a*r+c1*y+c2*zz)),*[-eps*r*b/kap for b in (b0,b1,b2)]]   # unit normal n=(d_T-beta)/N
def Rnn(i,j): return tr1(sum(g[l,s]*Rie(s,i,m,j)*nv[l]*nv[m] for l in range(4) for s in range(4) for m in range(4) if nv[l]!=0))
kt=[[k11,k12],[k12,k22]]
vals=[[sp.simplify(Rnn(i+2,j+2)) for j in range(2)] for i in range(2)]
check('C  R(n,i,n,j) = eps k_ij/rho for i,j along the edge; no other data enter',all(sp.simplify(vals[i][j]-eps*kt[i][j]/r)==0 for i in range(2) for j in range(2)))
check('C  R(n,rho,n,rho) = 2 eps a/rho',sp.simplify(Rnn(1,1)-2*a*eps/r)==0)
check('C  R(n,rho,n,i) = eps (d_i kappa/kappa)/rho',sp.simplify(Rnn(1,2)-c1*eps/r)==0)
check('C  the curvature does not see the second-order term of the lapse',sp.simplify(Rnn(1,1))==0,False)
# extrinsic curvature of T=0 in this metric: Khat = -(D_a beta_b + D_b beta_a)/(2N); tangential part must vanish at the edge
Kh=lambda i,j:tr1(-(sp.diff(be[i],X[j+1])+sp.diff(be[j],X[i+1]))/(2*kap*r))
check('C  second fundamental form of the frozen metric vanishes along the edge',[Kh(1,1),Kh(1,2),Kh(2,2)]==[0,0,0])
# --- D. trace structure: Y(k,k)=tr Y for all unit k only if Y=0 (n=2,3)
for m in (2,3):
    Y=sp.Matrix(m,m,lambda i,j:sp.Symbol('Y%d%d'%tuple(sorted((i,j))))); v=sp.symbols('v0:%d'%m)
    pol=sp.Poly(sp.expand(Y.trace()*sum(x*x for x in v)-(sp.Matrix(v).T*Y*sp.Matrix(v))[0]),*v)
    so=sp.solve(pol.coeffs(),list(set(Y)),dict=True); check('D  n=%d: tr Y = Y(k,k) for all unit k only if Y = 0'%m,len(so)==1 and len(so[0])==len(set(Y)) and all(v==0 for v in so[0].values()))
print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); raise SystemExit(1 if failed else 0)
