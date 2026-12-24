"""Program 3. Linearised Einstein-Maxwell equations from the full metric and potential (needs numpy).
Everything is computed in Taylor series modulo the prime P = 2^29 - 3. The dimension n, K, lambda, M, Q, k^2, sigma, the radius and the
normalisation of the potential are random elements of the field, so an identity that is false would pass only by a rare accident.
1. metric (gauge X_a = 0, H_T = 0) and potential (gauge a_i = 0) with six unknown radial functions, all field equations to first order,
2. null space of the resulting linear system: all scalar-type solutions (four, as it must be),
3. on this null space: the master fields of Kodama and Ishibashi, their two printed potentials, and the formulas of Sections 2 and 3 of the paper.
usage: python3 check_einstein_maxwell.py [seed] [general|l1]     l1: k^2 = nK (m = 0), in the gauge F^a_a + 2(n-2)F = 0"""
import numpy as np, random, sys
P=2**29-3; R=6; NJ=3*(R+1); NU=6*(R+1)
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; case=sys.argv[2] if len(sys.argv)>2 else 'general'
assert case in ('general','l1'); rnd=random.Random(1000+seed)
inv=lambda a:pow(int(a)%P,P-2,P)
ix=lambda i,j:3*i+j                                         # coefficient of (r-r0)^i (theta-theta0)^j, i <= R, j <= 2
SRC=np.full((NJ,NJ),-1)
for i in range(R+1):
    for j in range(3):
        for a in range(i+1):
            for b in range(j+1): SRC[ix(i,j),ix(a,b)]=ix(i-a,j-b)
MASK=(SRC>=0)
def mat(a): return np.where(MASK,a[SRC],0)
class J:                                                    # a = background series, b = first-order part, linear in the NU unknowns
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=a; s.b=b
    def __add__(s,o):
        o=L(o); b=s.b if o.b is None else o.b if s.b is None else (s.b+o.b)%P
        return J((s.a+o.a)%P,b)
    __radd__=__add__
    def __neg__(s): return J((-s.a)%P,None if s.b is None else (-s.b)%P)
    def __sub__(s,o): return s+(-L(o))
    def __rsub__(s,o): return L(o)-s
    def __mul__(s,o):
        if isinstance(o,int): o%=P; return J(s.a*o%P,None if s.b is None else s.b*o%P)
        A=mat(s.a); b=None if o.b is None else A@o.b%P
        if s.b is not None: c=mat(o.a)@s.b%P; b=c if b is None else (b+c)%P
        return J(A@o.a%P,b)
    __rmul__=__mul__
    def inv(s):
        y=L(inv(s.a[0]))
        for _ in range(4): y=y*(2-s*y)
        return y*(2-s*y)
    def d(s,v,sig):                                         # derivative with respect to t (0), r (1), theta (2)
        if v==0: return J(np.zeros(NJ,int),None if s.b is None else s.b*sig%P)
        def D(m):
            r=np.zeros_like(m)
            for i in range(R+1):
                for j in range(3):
                    if v==1 and i<R: r[ix(i,j)]=(i+1)*m[ix(i+1,j)]%P
                    if v==2 and j<2: r[ix(i,j)]=(j+1)*m[ix(i,j+1)]%P
            return r
        return J(D(s.a),None if s.b is None else D(s.b))
def L(o):
    if isinstance(o,J): return o
    a=np.zeros(NJ,int); a[0]=int(o)%P; return J(a)
def rser(c):
    a=np.zeros(NJ,int)
    for i in range(R+1): a[ix(i,0)]=c[i]%P
    return J(a)
def tser(c):
    a=np.zeros(NJ,int); a[:3]=[x%P for x in c]; return J(a)
def powser(r0,e,v0):                                        # v0 (r/r0)^e with e in the field
    c=[v0%P]; ri=inv(r0)
    for i in range(R): c.append(c[-1]*(e-i)%P*ri%P*inv(i+1)%P)
    return c
def unk(k):
    b=np.zeros((NJ,NU),int)
    for i in range(R+1): b[ix(i,0),k*(R+1)+i]=1
    return J(np.zeros(NJ,int),b)
def nullspace(M):
    M=M.copy()%P; rk=0; piv=[]
    for c in range(M.shape[1]):
        nz=np.nonzero(M[rk:,c])[0]
        if len(nz)==0: continue
        q=rk+nz[0]; M[[rk,q]]=M[[q,rk]]; M[rk]=M[rk]*inv(M[rk,c])%P
        o=M[:,c].copy(); o[rk]=0; M=(M-np.outer(o,M[rk])%P)%P; piv.append(c); rk+=1
        if rk==M.shape[0]: break
    free=[c for c in range(M.shape[1]) if c not in piv]; B=np.zeros((M.shape[1],len(free)),int)
    for k,c in enumerate(free):
        B[c,k]=1
        for i,pc in enumerate(piv): B[pc,k]=-M[i,c]%P
    return B
rank=lambda M:M.shape[1]-nullspace(M).shape[1]
g_=lambda:rnd.randrange(2,P)
n,lam,r0,k2,M,sig,s0,c0,q,mu=[g_() for _ in range(10)]; N=n-1
K=(1-c0*c0)*inv(s0*s0)%P                                    # the horizon space is written as d theta^2 + s^2 (sphere), s'^2 = 1 - K s^2
if case=='l1': k2=n*K%P; m=0; mu=M; Q2=g_()                  # mu^2 = M^2 + 4 m Q^2/(n+1)^2
else: m=(k2-n*K)%P; Q2=(mu*mu-M*M)*(n+1)**2*inv(4*m)%P
kap2=Q2*n*(n-1)*inv(q*q)%P                                  # Q^2 = kappa^2 q^2/(n(n-1))
r=rser([r0,1]+[0]*(R-1)); w=rser(powser(r0,2-n,g_())); ri=r.inv()      # w = r^(2-n)
x=2*M*(w*ri); v=w*ri*ri; z=Q2*((w*ri)*(w*ri)); y=lam*(r*r); f=K-y-x+z; fi=f.inv(); s=w*ri
X,Y,Z,G,at,ar=[unk(i) for i in range(6)]; rows=[]; O=L(0); h=inv(2)     # F^t_t = w(X+2G), F^r_r = w(Y+2G), F^r_t = wZ, F = wG
def put(e,what):
    assert not e.a[[ix(i,0) for i in range(R-1)]].any(),('background equation',what)
    if e.b is not None: rows.append(e.b[[ix(i,0) for i in range(R-1)]])
for _ in range(2):
    S0,S1=g_(),g_(); S=tser([S0,S1,(-(n-1)*c0*inv(s0)*S1-k2*S0)*inv(2)]); sn=tser([s0,c0,-K*s0*inv(2)])
    g=[[L(0)]*3 for _ in range(3)]
    g[0][0]=-1*(f+f*w*(X+2*G)*S); g[1][1]=fi+fi*w*(Y+2*G)*S; g[0][1]=g[1][0]=w*fi*Z*S; g[2][2]=r*r+2*(r*r*w*G*S); W=r*sn+r*sn*w*G*S
    dt=(g[0][0]*g[1][1]-g[0][1]*g[0][1]).inv()
    gi=[[g[1][1]*dt,-1*(g[0][1]*dt),O],[-1*(g[0][1]*dt),g[0][0]*dt,O],[O,O,g[2][2].inv()]]
    dg=[[[g[i][j].d(k,sig) for k in range(3)] for j in range(3)] for i in range(3)]
    low=[[[h*(dg[l][i][j]+dg[l][j][i]-dg[i][j][l]) for j in range(3)] for i in range(3)] for l in range(3)]
    nzi={0:(0,1),1:(0,1),2:(2,)}
    Ga=[[[sum((gi[a][l]*low[l][i][j] for l in nzi[a]),O) for j in range(3)] for i in range(3)] for a in range(3)]
    dW=[W.d(i,sig) for i in range(3)]; Wi=W.inv(); S_t=S.d(2,0)
    Frt=q*v+(at.d(1,sig)-sig*ar)*S; Fth_t=at*S_t; Fth_r=ar*S_t           # background field strength q r^-n
    FF=[[O,-1*Frt,-1*Fth_t],[Frt,O,-1*Fth_r],[Fth_t,Fth_r,O]]
    Fu=[[sum((gi[i][a]*gi[j][b]*FF[a][b] for a in nzi[i] for b in nzi[j] if a!=b),O) for j in range(3)] for i in range(3)]
    F2=sum((FF[i][j]*Fu[i][j] for i in range(3) for j in range(3) if i!=j),O)
    He=[[dW[i].d(j,sig)-sum((Ga[l][i][j]*dW[l] for l in range(3)),O) for j in range(3)] for i in range(3)]
    for i in range(3):                                       # R_ij = (n+1) lambda g_ij + kappa^2 (F_ia F_j^a - F^2 g_ij/(2n))
        for j in range(i,3):
            Rij=O
            for l in range(3):
                Rij=Rij+Ga[l][i][j].d(l,sig)-Ga[l][i][l].d(j,sig)
                for a in range(3): Rij=Rij+Ga[l][l][a]*Ga[a][i][j]-Ga[l][j][a]*Ga[a][i][l]
            T=sum((FF[i][a]*gi[a][b]*FF[j][b] for a in range(3) for b in nzi[a] if a!=i and b!=j),O)
            put(Rij-(n-1)*(He[i][j]*Wi)-((n+1)*lam)*g[i][j]-kap2*(T-inv(2*n)*(F2*g[i][j])),(i,j))
    box=sum((gi[i][j]*He[i][j] for i in range(3) for j in nzi[i]),O); gr=sum((gi[i][j]*dW[i]*dW[j] for i in range(3) for j in nzi[i]),O)
    put((n-2)*(1-gr)-W*box-((n+1)*lam)*(W*W)+(kap2*inv(2*n))*(F2*W*W),'other angles')
    det=g[2][2]*(g[0][0]*g[1][1]-g[0][1]*g[0][1]); di=det.inv(); lg=[h*(det.d(i,sig)*di)+(n-1)*(dW[i]*Wi) for i in range(3)]
    for j in range(3): put(sum((Fu[i][j].d(i,sig)+Fu[i][j]*lg[i] for i in range(3)),O),'Maxwell %d'%j)
if case=='l1': rows.append((X+Y+2*n*G).b[[ix(i,0) for i in range(R-1)]])
B=nullspace(np.vstack(rows)); low_=[k*(R+1)+i for k in range(6) for i in range(3)]; tests=[]
def ok(name,c): tests.append((name,bool(c))); print('  %-78s %s'%(name,'yes' if c else 'NO, FAILED'))
val=lambda e,upto=1:np.array([[sum(int(a)*int(b) for a,b in zip(e.b[ix(i,0)],B[:,k]))%P for k in range(B.shape[1])] for i in range(upto+1)])
null=lambda e:not val(e).any()
Df=lambda e:e.d(1,0); c=n*(n+1)*inv(2)%P; c4=inv(4)
A=(n+1)*(M+mu)%P; D0=(A*A+4*m*Q2)%P; de=Q2*inv((n+1)**2*M*M)%P if case=='l1' else (mu-M)*inv(2*m*M)%P; b=(1+m*de)%P
Zt=(-inv(sig))*Z                                            # Z/(i omega), exp(-i omega t) = exp(sigma t)
H=m+c*x-(n*n)*z; Hm=m+(n*A*h%P)*s; Hp=1-(2*n*Q2*inv(A)%P)*s
psi=-1*((r*(X+Y)-n*Zt)*H.inv())                              # r^(n/2-1) Phi, equation (5.37)
E=at.d(1,0)-sig*ar; MA=(-inv(k2))*(v.inv()*E-(q*h)*(w*(X+Y+4*G)-(2*n)*(w*G)))      # Maxwell master field, equation (5.19)
Psi={'-':(A-(2*n*Q2)*s)*psi-(4*n*Q2*inv(q))*MA,'+':(m*inv(n)+(A*h%P)*s)*psi+(A*inv(q)%P)*MA}    # (5.56), (5.57); '+' divided by Q
Um=(-4*n**3*(n+2)*(n+1)**2*b*b*(x*x)+48*n*n*(n+1)*(n-2)*m*b*x-16*(n-2)*(n-4)*m*m)*y-(n**3*(3*n-2)*(n+1)**4*de*b**3)*(x*x*x*x)-(4*n*n*(n+1)**2*b*b*((n+1)*(3*n-2)*m*de-n*n))*(x*x*x)+(4*(n+1)*b*(m*(n-2)*(n-4)*(n+1)*(m+n*n*K)*de+4*n*(2*n*n-3*n+4)*m+n*n*(n-2)*(n-4)*(n+1)*K))*(x*x)-(16*m*((n+1)*m*(-4*m+3*n*n*(n-2)*K)*de+3*n*(n-4)*m+3*n*n*(n+1)*(n-2)*K))*x+(64*m**3+16*n*(n+2)*m*m*K)
Up=(-4*n**3*(n+2)*(n+1)**2*de*de*(x*x)-48*n*n*(n+1)*(n-2)*de*x-16*(n-2)*(n-4))*y-(de**3*n**3*(3*n-2)*(n+1)**4*b)*(x*x*x*x)+(4*de*de*n*n*(n+1)**2*((n+1)*(3*n-2)*m*de+4*n*n+n-2))*(x*x*x)+(4*de*(n+1)*((n-2)*(n-4)*(n+1)*(m+n*n*K)*de-7*n**3+7*n*n-14*n+8))*(x*x)+(16*(n+1)*(-4*m+3*n*n*(n-2)*K)*de-16*(3*n-2)*(n-2))*x+(64*m+16*n*(n+2)*K)
gg=((n-2)*h)*ri; u={}
print('case',case,' seed',seed)
ok('the field equations have exactly four scalar-type solutions',rank(B[low_].T)==4)
for t,Hh,UU in (('-',Hm,Um),('+',Hp,Up)):
    p=Psi[t]; V=inv(64)*(f*UU*ri*ri*Hh.inv()*Hh.inv()); fD=f*(Df(p)-gg*p); e=f*(Df(fD)-gg*fD)-(V+sig*sig)*p
    ok('Phi_%s: master equation with the printed potential'%t,null(e) and val(p,0).any())
    ok('Phi_%s: control, a changed potential is rejected'%t,not null(e-inv(1000003)*(f*ri*ri*p)))
    u[t]=Hh*p; U=k2*(1+(2*inv(n))*(r*Df(Hh)*Hh.inv())); hh=gg+Df(Hh)*Hh.inv()
    ok('u_%s = h Phi_%s: its equation with U = k^2(1-2Nw/n)'%(t,t),null(f*Df(f*Df(u[t]))-2*(f*hh*f*Df(u[t]))-(f*ri*ri*U+sig*sig)*u[t]))
um,up=u['-'],u['+']; W1=H*psi; Wh=inv(D0)*(A*(Hp*Df(um))+(4*n*Q2)*(Hm*Df(up)))
ok('u_- - nA u_+ = -(n/q)(A^2+4mQ^2) Maxwell master field',null(um-(n*A)*up+(n*inv(q)*D0)*MA))
ok('(A^2+4mQ^2) H psi = A H_+ u_- + 4nQ^2 H_- u_+',null(D0*W1-A*(Hp*um)-(4*n*Q2)*(Hm*up)))
ok('2 H F = k^2 W/(n r) + f What',null(2*(H*G)-(k2*inv(n))*(ri*W1)-f*Wh))
ok('X = What/n - 2 (r F)\'',null(X-inv(n)*Wh+2*Df(r*G)))
ok('Z/(i omega) = W/n - 2 r F',null(Zt-inv(n)*W1+2*(r*G)))
ok('boundary potential: a_t = r^(2-n) f (Maxwell master field)\' up to sign',null(at-w*f*Df(MA)) or null(at+w*f*Df(MA)))
ok('control: X with a wrong factor is rejected',not null(X-inv(n)*Wh+3*Df(r*G)))
print('RESULT','ALL CHECKS PASSED' if all(t for _,t in tests) else 'FAILED')
