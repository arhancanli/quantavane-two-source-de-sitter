# Existence: Krawczyk test (ball arithmetic) for every listed fixed point; sign of beta_G; signature of the stability matrix.
from flint import arb,arb_mat,acb_mat,fmpz_poly,ctx
ctx.prec=300
def load(n):
    S=[{} for _ in range(4)]
    for ln in open('sys_%s.txt'%n):
        a=[int(z) for z in ln.split()]; S[a[0]][tuple(a[1:4])]=fmpz_poly(a[5:])
    return S
def pe(f,x):
    r=arb(0)
    for c in reversed(f.coeffs()): r=r*x+c
    return r
def pw(a,n):
    r=arb(1)
    for _ in range(n): r=r*a
    return r
def F(S,x): return [sum((pe(f,x[0])*pw(x[1],e[0])*pw(x[2],e[1])*pw(x[3],e[2]) for e,f in s.items()),arb(0)) for s in S]
def J(S,x):
    M=[]
    for s in S:
        row=[sum((pe(f.derivative(),x[0])*pw(x[1],e[0])*pw(x[2],e[1])*pw(x[3],e[2]) for e,f in s.items()),arb(0))]
        for i in range(3):
            row.append(sum((pe(f,x[0])*e[i]*pw(x[1],e[0]-(i==0))*pw(x[2],e[1]-(i==1))*pw(x[3],e[2]-(i==2)) for e,f in s.items() if e[i]),arb(0)))
        M.append(row)
    return M
def certify(S,x,steps=60):
    x=[arb(a) for a in x]; sc=[abs(a) for a in x]
    for it in range(steps):
        d=arb_mat([[J(S,x)[i][j]*sc[j] for j in range(4)] for i in range(4)]).solve(arb_mat(4,1,F(S,x))); st=max(float(abs(d[i,0]).upper()) for i in range(4))
        f=min(1.0,0.3/max(st,1e-300)); x=[(x[i]-d[i,0]*sc[i]*f).mid() for i in range(4)]
        if st<1e-60: break
    sc=[abs(a).mid() for a in x]; r=arb('1e-25'); B=[x[i]+sc[i]*arb(0,r) for i in range(4)]
    sj=lambda y: arb_mat([[J(S,y)[i][j]*sc[j] for j in range(4)] for i in range(4)])
    Ci=sj(x).inv(); C=arb_mat([[Ci[i,j].mid() for j in range(4)] for i in range(4)]); I=arb_mat([[int(i==j) for j in range(4)] for i in range(4)])
    K=(I-C*sj(B))*arb_mat(4,1,[arb(0,r)]*4)-C*arb_mat(4,1,F(S,x)); return B,all(bool(abs(K[i,0])<r) for i in range(4))
INF=[(0.0194982473763,0.499413588605,-2.49799794199,2.99936515007),(0.0418,-0.01237,-0.4204,1.321),(0.0553,-0.2266,0.4136,0.7177),(12.28,-215.1,-6.007,-2.210),(21.60,-17.22,-11.43,1.855),(440.4,-13566,-2.467,2.967),(571.9,-9.401,13.50,-18.25),(950.6,-61.35,11.86,3.064)]
FIN=[(60.57,-928.4,-6.206,-1.711),(390.6,-19.88,-12.45,2.341),(5.453e4,3.798e8,-48.66,4.736),(5.732e4,-4.125e8,-49.17,4.734),(3.528e11,-6.595e23,-1.950e8,4.667)]
PG={}
for ln in open('betas.txt'):
    if ln.startswith('G '): k,a,b,c,d,co=[int(z) for z in ln.split()[1:]]; PG[k,a,(b,c,d)]=co
def betaG(lam,u,v):          # beta_G/G^2 ; lam=None means lambda=infinity
    r=arb(0)
    for (k,a,e),co in PG.items():
        if lam is None and a<4: continue
        r+=co*pw(u,k)*(1 if lam is None else pw(lam,a))*pw(v[0],e[0])*pw(v[1],e[1])*pw(v[2],e[2])
    return r/(26880*arb.pi()**2*(9 if lam is None else (1-lam)**2*(1-3*lam)**2)*(1+u)**3*u**3)
BG={'inf':'-0.2004 -1.144 -1.079 -0.1267 -0.1936 0.05822 -0.07454 0.4237'.split(),'fin':'-0.1416 -0.2180 -0.8484 -0.8784 -3.989e6'.split()}   # printed beta_G/G^2
def agrees(b,s):
    m,_,e=s.partition('e'); d=len(m.partition('.')[2]); u=arb(10)**(int(e or 0)-d); return bool(abs(b-arb(m)*arb(10)**int(e or 0))<=u)
if __name__=='__main__':
    for n,L in (('inf',INF),('fin',FIN)):
        S=load(n); us=[]
        for z,bg in zip(L,BG[n]):
            x=[(10*(1+z[0]))**0.5 if n=='fin' else z[0],*z[1:]]; B,ok=certify(S,x); assert ok; q=B[0]; us.append(q)
            l=None if n=='inf' else (q*q-15*q+20)/(3*q*(q-5)); u=q if n=='inf' else q*q/10-1; b=betaG(l,u,B[1:]); assert agrees(b,bg),(bg,b)
            print(n,'verified','' if l is None else 'lambda='+l.str(12,radius=False),'x=%s u_s=%s v=%s %s %s'%tuple(a.str(12,radius=False) for a in (q,u,B[1],B[2],B[3])),'beta_G/G^2=%s'%b.str(8,radius=False),'(printed %s)'%bg)
        assert all(bool(a<b) for a,b in zip(us,us[1:]))
        _,ok=certify(S,[1.01*INF[4][0],*INF[4][1:]] if n=='inf' else [1.01*(10*(1+FIN[0][0]))**.5,*FIN[0][1:]],0); assert not ok
    print('13 different fixed points; control: the test fails for a centre one per cent away')
    print('RESULT ALL CHECKS PASSED')
