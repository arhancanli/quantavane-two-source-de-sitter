# Independent proof that  R(x) = c * trivial(x) * Q(x)  (Q from recon.py), by ball arithmetic at roots of unity.
# R = (p^6 L)^3 * prod_{18 common zeros of eq0,eq1,eq2} eq3 is the resultant of the four equations (an integer polynomial in x of
# degree at most dx*81).  Here v3 is eliminated first (norm.c eliminates v2 first), the zeros are computed as complex balls.
# Two integer polynomials of degree < N whose values differ by less than 1 at all N-th roots of unity are equal.
# usage: verify_elim.py inf|fin [part parts]
import sys,time
from flint import arb,acb,acb_poly,acb_mat,fmpz,fmpz_poly,ctx
name=sys.argv[1]; part,parts=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1)
TR={'inf':[([0,1],138),([1,1],138)],'fin':[([0,1],276),([-10,0,1],43),([-2,1],69)]}[name]
SY=[{} for _ in range(4)];dx=0
for ln in open('sys_%s.txt'%name):
    a=[int(z) for z in ln.split()]; SY[a[0]][tuple(a[1:4])]=fmpz_poly(a[5:]); dx=max(dx,a[4])
N=dx*81+1
Q=fmpz_poly([fmpz(z) for z in open('Q_%s.txt'%name).read().split()])
tr=fmpz_poly([1])
for t,m in TR: tr*=fmpz_poly(t)**m
G=tr*Q; assert G.degree()<N
bits=max(int(abs(c)).bit_length() for c in G.coeffs())
def peval(f,x):
    r=acb(0)
    for c in reversed(f.coeffs()): r=r*x+c
    return r
def value(x):
    C=[{e:peval(f,x) for e,f in s.items()} for s in SY]
    def biv(eq,e1): return {(e[1],e[2]):c for e,c in C[eq].items() if e[0]==e1}
    def mul(a,b):
        r={}
        for k,v in a.items():
            for m,w in b.items(): q=(k[0]+m[0],k[1]+m[1]); r[q]=r.get(q,acb(0))+v*w
        return r
    E3=biv(2,0);a=biv(1,1);b=biv(1,0);q=biv(0,1);r=biv(0,0);p=C[0][(2,0,0)]
    F={}
    for d,sg in ((mul(b,b),p),(mul(mul(q,a),b),acb(-1)),(mul(r,mul(a,a)),acb(1))):
        for k,v in d.items(): F[k]=F.get(k,acb(0))+v*sg
    n=19; vals=[[],[],[]]
    w=[acb(arb(2*j)/n).exp_pi_i() for j in range(n)]
    for z in w:
        e=[acb(0)]*4; f=[acb(0)]*7
        for (i,j),v in E3.items(): e[j]+=v*z**i
        for (i,j),v in F.items(): f[j]+=v*z**i
        M=[[acb(0)]*9 for _ in range(9)]
        for i in range(6):
            for j in range(4): M[i][i+3-j]=e[j]
        for i in range(3):
            for j in range(7): M[6+i][i+6-j]=f[j]
        vals[0].append(acb_mat(M).det())
        g=[[acb(0)]*8 for _ in range(7)]
        for i in range(5):
            for j in range(4): g[i][i+3-j]=e[j]
        for i in range(2):
            for j in range(7): g[5+i][i+6-j]=f[j]
        vals[1].append(acb_mat([h[:7] for h in g]).det()); vals[2].append(acb_mat([h[:6]+[h[7]] for h in g]).det())
    def idft(y): return [sum((y[j]*w[(-j*k)%n] for j in range(n)),acb(0))/n for k in range(n)]
    T,s1,s0=[acb_poly(idft(y)) for y in vals]
    L=T.coeffs()[18]; pr=(p**6*L)**3
    for v2 in T.roots(tol=arb(2)**(-(ctx.prec-200)),maxprec=2*ctx.prec):
        v3=-s0(v2)/s1(v2)
        P2=[acb(1),v2,v2*v2,v2**3];P3=[acb(1),v3,v3*v3,v3**3]
        A=sum((c*P2[i]*P3[j] for (i,j),c in a.items()),acb(0)); B=sum((c*P2[i]*P3[j] for (i,j),c in b.items()),acb(0)); v1=-B/A
        P1=[acb(1),v1,v1*v1,v1**3]
        pr*=sum((c*P1[e[0]]*P2[e[1]]*P3[e[2]] for e,c in C[3].items()),acb(0))
    return pr
# constant: from one real point, must be an integer up to sign
ctx.prec=bits+1200+4*int(name=='fin')*300
t0=time.time(); x=acb(3); c=(value(x)/peval(G,x)).real; c0=c.unique_fmpz()
print(name,'N',N,'precision',ctx.prec,'constant is the integer with',int(abs(c0)).bit_length() if c0 is not None else None,'bits; time per value %.2f s'%(time.time()-t0)); assert c0 is not None
ctx.prec=bits+int(abs(c0)).bit_length()+800+4*int(name=='fin')*300
worst=arb(0);cnt=0
for j in range(N//2+1):
    if j%parts!=part: continue
    x=acb(arb(2*j)/N).exp_pi_i(); d=abs(value(x)-c0*peval(G,x)); assert d<1,'values differ at %d'%j
    cnt+=1; worst=max(worst,d.upper())
print('RESULT',name,'part',part,'of',parts,': equality checked at',cnt,'roots of unity (the others by complex conjugation); largest difference bound %s; %.0f s'%(worst.str(3),time.time()-t0))
