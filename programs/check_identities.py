"""Program 1. Exact rational arithmetic, standard library only: the identities and the finite inequalities of the paper.
Conventions: D = n+2, N = n-1, horizon radius 1, s = r^-N, y = Lam r^2 with f = K + y - x s + q s^2 (Lam = -lambda > 0: anti-de Sitter),
A = (n+1) a >= 0 the larger root of A^2 - (n+1) x A = 4 m q, H = m + (n A/2) s, k2 = m + n K. At a point r the numbers y and s are free.
An identity at sample points is a test, not a proof; the inequalities for single n are complete checks for these n.
usage: python3 check_identities.py [seed]"""
from fractions import Fraction as F
import random, sys
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 11)
R=lambda a,b,d:F(rnd.randint(a,b),d)
cnt={}
def ok(name,cond,info=''):
    assert cond,(name,info); cnt[name]=cnt.get(name,0)+1
def Uprinted_minus(n,K,m,d,x,y):       # hep-th/0308128, (5.61)-(5.63), potential V_S-, with y -> -y (there y = lambda r^2)
    b=1+m*d; Y=-y
    return ((-4*n**3*(n+2)*(n+1)**2*b*b*x*x+48*n*n*(n+1)*(n-2)*m*b*x-16*(n-2)*(n-4)*m*m)*Y
      -n**3*(3*n-2)*(n+1)**4*d*b**3*x**4-4*n*n*(n+1)**2*b*b*((n+1)*(3*n-2)*m*d-n*n)*x**3
      +4*(n+1)*b*(m*(n-2)*(n-4)*(n+1)*(m+n*n*K)*d+4*n*(2*n*n-3*n+4)*m+n*n*(n-2)*(n-4)*(n+1)*K)*x*x
      -16*m*((n+1)*m*(3*n*n*(n-2)*K-4*m)*d+3*n*(n-4)*m+3*n*n*(n+1)*(n-2)*K)*x+64*m**3+16*n*(n+2)*m*m*K)
def Uprinted_plus(n,K,m,d,x,y):
    Y=-y
    return ((-4*n**3*(n+2)*(n+1)**2*d*d*x*x-48*n*n*(n+1)*(n-2)*d*x-16*(n-2)*(n-4))*Y
      -d**3*n**3*(3*n-2)*(n+1)**4*(1+m*d)*x**4+4*d*d*n*n*(n+1)**2*((n+1)*(3*n-2)*m*d+4*n*n+n-2)*x**3
      +4*d*(n+1)*((n-2)*(n-4)*(n+1)*(m+n*n*K)*d-7*n**3+7*n*n-14*n+8)*x*x
      +(16*(n+1)*(-4*m+3*n*n*(n-2)*K)*d-16*(3*n-2)*(n-2))*x+64*m+16*n*(n+2)*K)
def C_from_V(n,K,m,q,x,y,s,V,aa,th):  # r^2 (V + f S' - S^2)/f with r S = f (r h'/h) + th (1-s); aa = a s for the chosen root
    N=n-1; f=K+y-x*s+q*s*s; Df=2*y+N*x*s-2*N*q*s*s
    w=F(n*(n+1),2)*aa/(m+F(n*(n+1),2)*aa); g=F(n,2)-1-N*w; Dg=N*N*w*(1-w)
    rS=f*g+th*(1-s); DrS=Df*g+f*Dg+th*N*s
    return f,(V+f*(DrS-rS)-rS*rS)/f
for n in range(2,16):
    N=n-1
    for K in (1,0,-1):
        for _ in range(8):
            m=R(1,300,7); x=R(1,200,40); d=R(0,40,13)/m; y=R(-200,300,50); s=R(1,99,100); q=(n+1)**2*x*x/4*d*(1+m*d); k2=m+n*K; th=R(-200,200,9)
            f=K+y-x*s+q*s*s
            if f==0: continue
            for sign in (1,-1):         # the two scalar-type master fields = the two roots a_+ and a_-
                a=(1+m*d)*x if sign>0 else -m*d*x
                assert a*a-x*a==4*m*q/(n+1)**2
                H=m+F(n*(n+1),2)*a*s
                if H==0: continue
                X=x*s
                if sign>0: V=f*Uprinted_minus(n,K,m,d,X,y)/(64*H*H)
                else: V=f*Uprinted_plus(n,K,m,d,X,y)/(64*(H/m)**2)
                f,C=C_from_V(n,K,m,q,x,y,s,V,a*s,th)
                w=F(n*(n+1),2)*a*s/H; phi=R(1,300,40); A=(n+1)*a; B=n*A/(2*m)
                form=k2-N*th-th*th/phi+2*N*s*(th-B*(k2/n-th))/(1+B*s)+th*th*(1/phi-(1-s)**2/f)
                ok('Lemma 4 from the printed potential V_S'+('-' if sign>0 else '+'),C==form,(n,K,sign))
# extremal parametrisation, lower bound of f, cubic
for n in range(2,16):
    N=n-1
    for K in (1,0,-1):
        for _ in range(10):
            m=R(1,300,7); A=R(1,900,11); k2=m+n*K; q=A*(A-2*K)/(2*n*A+4*m); x=2*(K+n*q)/(n+1); Lam=N*(q-K)/(n+1)
            ok('extremal data',K+Lam-x+q==0 and 2*Lam+N*x-2*N*q==0 and A*A-(n+1)*x*A==4*m*q)
            phi=((n+2)*q-K)/(n+1); s=R(0,100,100); v=1-s; r2=R(1,900,100)
            ok('lower bound of f',K+Lam*r2-x*s+q*s*s-phi*v*v==(q-K)/(n+1)*(N*r2-N-2*v-v*v))
            cub=(n+2)*A**3+2*(m-K*(n+1)*(n+2))*A*A-4*m*K*(2*n+3)*A-8*m*m*K
            ok('inequality <=> cubic',2*(n+1)*(n*A+2*m)*(phi*(2*m+n*A)*(2*m+A)-A*A*k2)==(2*m+n*A)*cub,(n,K))
            if K==1:
                l=1+R(1,200,9); m=(l-1)*(l+n); A1=2*(l+n)
                cub=(n+2)*A**3+2*(m-(n+1)*(n+2))*A*A-4*m*(2*n+3)*A-8*m*m
                ok('factorisation of the cubic',cub==(A-A1)*((n+2)*A*A+2*(l-1)*(l+2*n+2)*A+4*(l-1)**2*(l+n)))
# de Sitter side, l = 2 (general l for the identity T)
for n in range(3,30):
    N=n-1
    for _ in range(12):
        l=F(rnd.randint(2,9)); m=(l-1)*(l+n); k2=l*(l+N); A=R(20,900,40); q=A*(A-2)/(2*n*A+4*m); x=2*(1+n*q)/(n+1); L=R(1,200,30); s=R(1,99,100); r2=R(100,900,100)
        lam=N*(1-q)/(n+1); f=1-lam*r2-x*s+q*s*s; H=m+n*A*s/2; w=n*A*s/(2*H); G=N*r2-2*n*s+(n+1)*s*s; A1=2*(l+n)
        ok('l=2 trial function: f with G',f==(1-s)**2-(1-q)*G/(n+1))
        T=L*L*f/(1-s)**2+k2*(1-F(2*N,n)*w)+l*N*s-(N-2*N*w)*l*(1-s)-2*l*L
        ok('trial function: T',T==L*L*f/(1-s)**2-2*l*L+l*l+l*N*(l-1)*(A1-A)*s/H)
        E=4*k2*(2*m-(n-2)*A)/(2*m+n*A)+N*(n*q-1)
        ok('near-horizon bound as a quadratic in A',E*2*(n*A+2*m)==n*N*A*A-4*(n*N+2*k2*(n-2))*A+4*m*(4*k2-N))
for n in range(6,400):
    N=n-1; q=F(5,n)
    ok('near-horizon bound at q=1/n, 5/n (l=2, n>=6)',all(32-8*(n-2)*(n+1)*z+N*(n*n*z*z+n*z-2)<0 for z in (F(1,n),q)))
    ok('nu<1',4*(n+1)<N*((n+2)*q-1))
    ok('boundary term',F(9,10)*N*((n+2)*q-1)>=2*(n+2+(2*n+2+n*n*q)/10))
    # s_c <= 1/10 : N 10^(2/N) < bound ; the root z = 10^(2/N) is bounded above by a rational z with z^N >= 100
    z=F(int(1000*100**(1/N))+2,1000); assert z**N>=100
    ok('r_c^N >= 10',(1-q)*(N*z-F(2*n,10)+F(n+1,100))<F(81,100)*(n+1),n)
# D = 6
for _ in range(400):
    A=R(516,1200,100); q=A*(A-2)/(8*(A+3)); v=R(1,99,100); s=1-v; c3=R(0,300,100); r2=1+F(2,3)*v+F(5,9)*v*v+c3*v**3; lam=3*(1-q)/5; x=2*(1+4*q)/5
    f=1-lam*r2-x*s+q*s*s; Df=-2*lam*r2+3*x*s-6*q*s*s; w=A*s/(3+A*s); U=5*(6-A*s)/(3+A*s); L=F(3,2); P=L*f/(1-s); DP=L*(Df/(1-s)-3*s*f/(1-s)**2)
    C=U+DP-3*P+6*w*P-L*L*f/(1-s)**2
    Dv=5*(6-A+A*v)+(F(9,4)*(3+A-A*v)-27*v)*(4*q-1)/3-4*(1-q)*(3+A-A*v)*v
    ok('D=6 remainder',C*(3+A*s)-Dv==F(9,20)*(1-q)*(15+12*s-7*A*s+16*A*s*s)*c3*v,)
    c1=(A**3-12*A*A+66*A-72)/(8*(A+3)); ok('D=6 quadratic',Dv==(3*A*A-52*A+222)/8+c1*v+A*(12-A)*(A+2)/(2*(A+3))*v*v)
    ok('D=6 signs',c1>0 and 15+12*s-7*A*s+16*A*s*s>0)
# closed end points: q = (67 -+ 4 sqrt10)/108 at A = (26 -+ sqrt10)/3, arithmetic in Q(sqrt10)
class Z:
    def __init__(z,a,b=0): z.a,z.b=F(a),F(b)
    def __add__(z,o): o=o if isinstance(o,Z) else Z(o); return Z(z.a+o.a,z.b+o.b)
    __radd__=__add__
    def __mul__(z,o): o=o if isinstance(o,Z) else Z(o); return Z(z.a*o.a+10*z.b*o.b,z.a*o.b+z.b*o.a)
    __rmul__=__mul__
for e in (1,-1):
    A=Z(F(26,3),F(e,3)); q=Z(F(67,108),F(4*e,108)); l0=A*(A+(-2)); r0=8*(A+3)*q; z0=3*A*A+(-52)*A+222
    ok('D=6 end points',(l0.a,l0.b)==(r0.a,r0.b) and (z0.a,z0.b)==(0,0))
# smoothness at a horizon (Lemma 2) and the near-horizon value U(1) against (5.77)-(5.79) of hep-th/0308128
for _ in range(600):
    n=rnd.randint(2,15); N=n-1; K=rnd.choice((1,0,-1)); m=R(1,300,7); k2=m+n*K; A=R(1,900,11); q=R(1,200,23); sg=R(1,90,17); D0=A*A+4*m*q
    x=(A-4*m*q/A)/(n+1); f1=(n+1)*x-2*n*q-2*K; Hm=m+n*A/2; Hp=1-2*n*q/A; H=Hm*Hp
    if k2<=0 or Hp==0 or 2*sg+f1==0: continue
    dHm=-N*n*A/2; dHp=2*n*N*q/A; dH=dHm*Hp+Hm*dHp
    ok('H = H_+ H_- and its value at a horizon',H==m+F(n*(n+1),2)*x-n*n*q==k2+n*f1/2)
    for fld in '-+':
        Hh,dHh=(Hm,dHm) if fld=='-' else (Hp,dHp); U=k2*(1+F(2,n)*dHh/Hh); du=(U+2*sg*(F(n,2)-1+dHh/Hh))/(2*sg+f1)       # u = 1 at r = 1
        if fld=='-': W0=A*Hp/D0; W1=A*(Hp*du+dHp)/D0; J=-2*n*N*q/D0
        else: W0=4*n*q*Hm/D0; W1=4*n*q*(Hm*du+dHm)/D0; J=2*n*n*N*q*A/D0
        rF1=(k2*W1/n+sg*W0+sg*W1+f1*(W1+J))/(2*H)-dH*(k2/n+sg)*W0/(2*H*H); F0=(k2/n+sg)*W0/(2*H)
        ok('smoothness at a horizon, field '+fld,(W1+J)/n-2*rF1+n*F0==0)
    qe=A*(A-2*K)/(2*n*A+4*m); kap=N*(n*qe-K); U1=k2*(2*m-(n-2)*A)/(2*m+n*A)
    ok('U(1) against the product geometry',(k2+kap-U1)**2==kap**2+4*N*N*qe*k2)
# S^2 x S^2 horizon with Ric = 3 g, lowest scalar eigenvalue k2 = 6, m = 2, D = 6, q = 1/2: A = 3 + sqrt13 > 3, and 4 U(1) + 3 (4q-1) < 0 iff A > 3
for z in (F(29,10),F(3),F(31,10)):
    ok('S^2 x S^2 example',(4*6*(4-2*z)/(4+4*z)+3<0)==(z>3))
# controls that must fail
bad=0
for n in range(3,16):          # wrong theta (one percent too small) breaks positivity at the flat extremal point
    l=F(2); m=(l-1)*(l+n); k2=l*(l+n-1); A=2*(l+n); B=n*A/(2*m); th=l*F(99,100); bad+= th-B*(k2/n-th)<0
ok('control: theta 1 percent smaller fails',bad==13)
bad=0
for _ in range(200):
    n=rnd.randint(3,12); K=1; m=R(1,300,7); d=R(1,40,13)/m; x=R(1,200,40); y=R(-200,300,50); s=R(1,99,100); q=(n+1)**2*x*x/4*d*(1+m*d); f=K+y-x*s+q*s*s
    if f==0: continue
    V=f*(Uprinted_minus(n,K,m,d,x*s,y)*F(101,100))/(64*(m+F(n*(n+1),2)*(1+m*d)*x*s)**2)
    _,C=C_from_V(n,K,m,q,x,y,s,V,(1+m*d)*x*s,F(0)); bad+= C!=(m+n*K)*(1-F(2*(n-1),n)*F(n*(n+1),2)*(1+m*d)*x*s/(m+F(n*(n+1),2)*(1+m*d)*x*s))
ok('control: potential changed by 1 percent is caught',bad>190)
for k,v in cnt.items(): print(f'{v:6d}  {k}')
print('RESULT ALL CHECKS PASSED')
