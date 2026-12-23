# Certificate for the end point Q of the flow at lambda -> 1+ (ball arithmetic, python-flint).
# Chart: s=lambda-1=sigma^2, v3=z/s, v2=Y/s^(3/2), v1=X/s^(5/2).  Limiting field (sigma=0), ell=ln s:
#  u' = -N_us/(14336 (1+u)^2 u^5), X'=5X/2+N_v1/(14336(1+u)^2u^6), Y'=3Y/2+2N_v2/(..), z'=z+2N_v3/(..)
#  (ln G)' = N_G/(7168 (1+u)^2 u^4)
from flint import arb,arb_mat,acb_mat,ctx,fmpq
from limit2 import T
import sys
ctx.prec=200
for n in T: assert all(x[0]>=0 for x in T[n]),'chart not regular'
print('chart regular: no negative power of sigma in any of the five polynomials')
L={n:{(k,*e):c for (o,k,e),c in T[n].items() if o==0} for n in T}
def ev(p,x):
    r=arb(0)
    for e,c in p.items():
        t=arb(c)
        for a,b in zip(x,e):
            for _ in range(b): t=t*a
        r+=t
    return r
def dif(p,i):
    r={}
    for e,c in p.items():
        if e[i]: f=list(e);f[i]-=1;r[tuple(f)]=r.get(tuple(f),0)+c*e[i]
    return r
SPEC=[('us',-1,5,(0,0)),('v1',1,6,(1,fmpq(5,2))),('v2',2,6,(2,fmpq(3,2))),('v3',2,6,(3,fmpq(1)))]
def F(x):
    u=x[0]; r=[]
    for n,A,k,(i,lin) in SPEC: r.append((arb(lin)*x[i] if i else arb(0))+A*ev(L[n],x)/(14336*(1+u)**2*u**k))
    return r
def J(x):
    u=x[0]; M=[]
    for n,A,k,(i,lin) in SPEC:
        d=14336*(1+u)**2*u**k; N=ev(L[n],x); row=[]
        for j in range(4):
            t=A*ev(dif(L[n],j),x)/d
            if j==0: t-=A*N/d*(arb(k)/u+2/(1+u))
            if i and i==j: t+=arb(lin)
            row.append(t)
        M.append(row)
    return M
SC=[arb('1e-3'),arb('1e-12'),arb('1e-5'),arb('1e-2')]     # units of (u,X,Y,z)
def scaled(M): return arb_mat(4,4,[M[i][j]*SC[j]/SC[i] for i in range(4) for j in range(4)])
def certify(x0,rad,name):
    m=[arb(a) for a in x0]
    for _ in range(8):
        d=scaled(J(m)).solve(arb_mat(4,1,[F(m)[i]/SC[i] for i in range(4)])); m=[(m[i]-d[i,0]*SC[i]).mid() for i in range(4)]
    B=[m[i]+SC[i]*arb(0,rad) for i in range(4)]
    C=arb_mat(4,4,[scaled(J(m)).inv()[i,j].mid() for i in range(4) for j in range(4)])
    f=arb_mat(4,1,[F(m)[i]/SC[i] for i in range(4)]); I=arb_mat(4,4,[int(i==j) for i in range(4) for j in range(4)])
    e=arb_mat(4,1,[arb(0,rad)]*4)
    K=(I-C*scaled(J(B)))*e-C*f                      # Krawczyk: image relative to the centre
    ok=all(abs(K[i,0])<arb(rad) for i in range(4))
    r2=max(float(abs(K[i,0]).upper()) for i in range(4))
    print(name,'Krawczyk test on radius',rad,'(units 1e-3,1e-12,1e-5,1e-2):',ok,'image radius %.2e'%r2)
    assert ok
    f2=[abs(f[i,0]) for i in range(4)]
    # sharpen: the zero lies in B; repeat with the small radius
    rr=1e-40; B2=[m[i]+SC[i]*arb(0,rr) for i in range(4)]; e=arb_mat(4,1,[arb(0,rr)]*4); K=(I-C*scaled(J(B2)))*e-C*f
    assert all(abs(K[i,0])<arb(rr) for i in range(4)); return B2
Q=certify(('0.0021255344553','2.7846474105765e-12','2.308064879846e-5','0.0494044328532556'),1e-5,'Q')
print(' u*,X*,Y*,z* =',[q.str(16,radius=False) for q in Q])
def kap(x): return ev(L['G'],x)/(7168*(1+x[0])**2*x[0]**4)
k=kap(Q); print(' kappa = d ln G/d ln(lambda-1) =',k.str(18),' negative:',bool(k<0))
M=scaled(J(Q))
def charpoly(M):  # Faddeev-LeVerrier: det(x-M)=x^4+c3x^3+c2x^2+c1x+c0
    n=4;I=arb_mat(4,4,[int(i==j) for i in range(4) for j in range(4)]);A=I;c=[]
    for k in range(1,5):
        B=M*A;t=sum((B[i,i] for i in range(4)),arb(0));ck=-t/k;c.append(ck);A=B+I*ck
    return c
c3,c2,c1,c0=charpoly(M)
a3,a2,a1,a0=-c3,c2,-c1,c0        # characteristic polynomial of -M: Hurwitz test means all eigenvalues of M have positive real part
hur=[a3>0,a3*a2-a1>0,(a3*a2-a1)*a1-a3*a3*a0>0,a0>0]
print(' Hurwitz test (all eigenvalues of the ell-flow have positive real part, so Q attracts as lambda decreases to 1):',[bool(h) for h in hur]); assert all(bool(h) for h in hur)
ev_=acb_mat(M).eig(); print(' eigenvalues:',[str(e.real.str(12,radius=False))+(' + i '+e.imag.str(12,radius=False) if not e.imag.contains(0) else '') for e in ev_])
P=[arb('0.002834638286946936839'),arb(0),arb(0),arb('0.07488553875977105491')]
P=certify(('0.002834638286946936839','0','0','0.07488553875977105491'),1e-5,'P (v2-, v1-coefficients zero)')
print(' kappa at P =',kap(P).str(20)); e2=acb_mat(scaled(J(P))).eig(); print(' eigenvalues:',[e.real.str(10,radius=False)+(' + i '+e.imag.str(10,radius=False) if not e.imag.contains(0) else '') for e in e2])
