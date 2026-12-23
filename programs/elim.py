# elim.py : the common zeros of the three equations eq0, eq1, eq2 (from beta_us, beta_v2, beta_v3) in (v1,v2,v3) at a given parameter x,
# as complex balls, and from them the resultant R(x) of all four equations (Poisson's formula). Used by verify_elim.py and unique.py.
#   eq0 = p v1^2 + q v1 + r (p free of v2,v3),  eq1 = a v1 + b,  eq2 without v1 (cubic in v2,v3),  eq3 cubic.
# F = p b^2 - q a b + r a^2. v3 is eliminated first (norm.c eliminates v2 first): T(v2)=Res_v3(eq2,F), degree 18, leading coefficient L.
# If p and L are not zero and T has 18 different zeros with s1, a not zero there, then eq0,eq1,eq2 have exactly 18 common zeros, all
# simple and finite (18 = 2*3*3), and R = (p^6 L)^3 * product of eq3 over them is, up to a fixed sign, the resultant of the four equations.
from flint import arb,acb,acb_poly,acb_mat,fmpz_poly,ctx
def load(name):
    S=[{} for _ in range(4)];dx=0
    for ln in open('sys_%s.txt'%name):
        a=[int(z) for z in ln.split()]; S[a[0]][tuple(a[1:4])]=fmpz_poly(a[5:]); dx=max(dx,a[4])
    assert [len(s) for s in S]==[10,16,10,20]
    assert (2,0,0) in S[0] and all(e[0]<=2 and sum(e)<=2 for e in S[0]) and all(e[0]<=1 and sum(e)<=3 for e in S[1])
    assert all(e[0]==0 and sum(e)<=3 for e in S[2]) and all(sum(e)<=3 for e in S[3])
    return S,dx
def peval(f,x):
    r=acb(0)
    for c in reversed(f.coeffs()): r=r*x+c
    return r
def nonzero(z): return not z.contains(0) and z.is_finite()
def common_zeros(S,x,tolbits):              # returns (p^6 L), list of (v1,v2,v3,eq3) as balls; raises if the position is not generic
    C=[{e:peval(f,x) for e,f in s.items()} for s in S]
    def biv(eq,e1): return {(e[1],e[2]):c for e,c in C[eq].items() if e[0]==e1}
    def mul(a,b):
        r={}
        for k,v in a.items():
            for m,w in b.items(): q=(k[0]+m[0],k[1]+m[1]); r[q]=r.get(q,acb(0))+v*w
        return r
    E3=biv(2,0);a=biv(1,1);b=biv(1,0);q=biv(0,1);r=biv(0,0);p=C[0][(2,0,0)]
    assert nonzero(p),'p = 0'
    F={}
    for d,sg in ((mul(b,b),p),(mul(mul(q,a),b),acb(-1)),(mul(r,mul(a,a)),acb(1))):
        for k,v in d.items(): F[k]=F.get(k,acb(0))+v*sg
    n=19; vals=[[],[],[]]; w=[acb(arb(2*j)/n).exp_pi_i() for j in range(n)]
    for z in w:                             # interpolation in v2 at the 19th roots of unity (all three determinants have degree <= 18)
        e=[acb(0)]*4; f=[acb(0)]*7
        for (i,j),v in E3.items(): e[j]+=v*z**i
        for (i,j),v in F.items(): f[j]+=v*z**i
        M=[[acb(0)]*9 for _ in range(9)]
        for i in range(6):
            for j in range(4): M[i][i+3-j]=e[j]
        for i in range(3):
            for j in range(7): M[6+i][i+6-j]=f[j]
        vals[0].append(acb_mat(M).det())
        g=[[acb(0)]*8 for _ in range(7)]     # first subresultant s1*v3+s0
        for i in range(5):
            for j in range(4): g[i][i+3-j]=e[j]
        for i in range(2):
            for j in range(7): g[5+i][i+6-j]=f[j]
        vals[1].append(acb_mat([h[:7] for h in g]).det()); vals[2].append(acb_mat([h[:6]+[h[7]] for h in g]).det())
    def idft(y): return [sum((y[j]*w[(-j*k)%n] for j in range(n)),acb(0))/n for k in range(n)]
    T,s1,s0=[acb_poly(idft(y)) for y in vals]; L=T.coeffs()[18]; assert nonzero(L),'L = 0'
    Z=T.roots(tol=arb(2)**(-tolbits),maxprec=2*ctx.prec); assert len(Z)==18   # 18 disjoint balls, one zero in each, or an exception
    out=[]
    for v2 in Z:
        assert nonzero(s1(v2)),'s1 = 0'
        v3=-s0(v2)/s1(v2); P2=[acb(1),v2,v2*v2,v2**3];P3=[acb(1),v3,v3*v3,v3**3]
        A=sum((c*P2[i]*P3[j] for (i,j),c in a.items()),acb(0)); B=sum((c*P2[i]*P3[j] for (i,j),c in b.items()),acb(0)); assert nonzero(A),'a = 0'
        v1=-B/A; P1=[acb(1),v1,v1*v1,v1**3]
        out.append((v1,v2,v3,sum((c*P1[e[0]]*P2[e[1]]*P3[e[2]] for e,c in C[3].items()),acb(0))))
    return p**6*L,out
def value(S,x,tolbits):
    l,Z=common_zeros(S,x,tolbits); r=l**3
    for z in Z: r*=z[3]
    return r
