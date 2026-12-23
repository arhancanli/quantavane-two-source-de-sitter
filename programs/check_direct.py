"""Program 3 (exact rational arithmetic, Python standard library only; shares no code with programs 1 and 2).
Takes the potential V_S exactly as printed by Kodama and Ishibashi and the closed-form S of the theorem,
builds V_S + f dS/dr - S^2 at rational points with Taylor series in r, and tests its sign directly.
Points: random and extreme rational values of radius, horizon radius, angular number, n = 2..12.
Usage: check_direct.py [seed] [loops]; the default is 12 loops for each n, 60 loops give about 10,000 points.
Controls: the same test must fail for V_S alone, and for a wrong S."""
from fractions import Fraction as F
import random, sys
def series_quot(p,q):                       # first two Taylor coefficients of p/q
    return (p[0]/q[0],(p[1]*q[0]-p[0]*q[1])/q[0]**2)
def mul(p,q): return (p[0]*q[0],p[0]*q[1]+p[1]*q[0])
def add(*a): return (sum(t[0] for t in a),sum(t[1] for t in a))
def sc(c,p): return (c*p[0],c*p[1])
def power(r,k): return (r**k,k*r**(k-1))
def pot(n,K,lam,M2,k2,r):
    x=M2/r**(n-1); y=lam*r*r; m=k2-n*K; H=m+F(n*(n+1),2)*x
    Q=(-(n**3*(n+2)*(n+1)**2*x*x-12*n*n*(n+1)*(n-2)*m*x+4*(n-2)*(n-4)*m*m)*y+n**4*(n+1)**2*x**3
       +n*(n+1)*(4*(2*n*n-3*n+4)*m+n*(n-2)*(n-4)*(n+1)*K)*x*x-12*n*((n-4)*m+n*(n+1)*(n-2)*K)*m*x+16*m**3+4*K*n*(n+2)*m*m)
    return (K-y-x)*Q/(16*r*r*H*H)
def deformed(n,K,lam,M2,k2,r,alpha):        # alpha(r) -> (value, derivative)
    x=sc(M2,power(r,1-n)); f=add((F(K),F(0)),sc(-lam,power(r,2)),sc(-1,x)); m=k2-n*K; H=add((m,F(0)),sc(F(n*(n+1),2),x))
    H2=n*(n+1)*F(n-1,2)*n*M2*r**(-n-1)     # H'' = c n (n-1) 2M r^(-n-1)
    R=(1/r,-1/r**2); logh=add(sc(F(n,2)-1,R),series_quot((H[1],H2),H)); S=mul(f,add(logh,mul(alpha(r),R)))
    return pot(n,K,lam,M2,k2,r)+f[0]*S[1]-S[0]**2, f[0]
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 20261223); E=lambda:F(rnd.randint(1,40),rnd.randint(1,40))
ext=[F(1,10**6),F(1,1000),F(1,50),F(1,3),F(1),F(3),F(50),F(1000),F(10**6)]
def pick(): return rnd.choice(ext) if rnd.random()<.5 else E()
cnt={}; ctl=0; tot=0; mn={}; LOOPS=int(sys.argv[2]) if len(sys.argv)>2 else 12
def run(tag,n,K,lam,rh,k2,rs,alpha):
    global ctl,tot
    M2=(K-lam*rh*rh)*rh**(n-1)
    for r in rs:
        v,f=deformed(n,K,lam,M2,k2,r,alpha)
        if f<=0: continue
        assert v>0,(tag,n,K,lam,rh,k2,r,v); cnt[tag]=cnt.get(tag,0)+1; q=v*r*r/f/k2; mn[tag]=min(mn.get(tag,9),q)
        tot+=1; ctl+= pot(n,K,lam,M2,k2,r)<0
for n in range(2,13):
    N=n-1
    for _ in range(LOOPS):
        # AdS, lam=-1: choose t and x_h, then k^2 = t(t+n-1) x_h
        for K in (1,0,-1):
            u=pick(); rh=1+u if K==-1 else u; xh=K+rh*rh; t=pick()
            if K==1:
                while t*(t+N)*xh<=n: t*=2     # k^2 > n: also covers every Einstein horizon
            A=t*xh; run('AdS K=%d M>0'%K,n,K,F(-1),rh,t*(t+N)*xh,[rh*(1+pick()) for _ in range(3)],lambda r:(A/(K+r*r),-2*r*A/(K+r*r)**2))
        # K=-1, M<0: (n-1)/(n+1) < r_h^2 < 1, alpha=0
        while True:
            rh=1-F(rnd.randint(1,99),100)*F(1,n+1)
            if rh*rh>F(n-1,n+1): break
        run('AdS K=-1 M<0',n,-1,F(-1),rh,pick(),[rh*(1+pick()) for _ in range(3)],lambda r:(F(0),F(0)))
        # Lambda >= 0, K=1: horizon radius 1, x_h=1-lam between 2/(n+1) and 1, l>=2 (integers and rationals)
        l=2+rnd.choice([0,0,1,2,3,10,100,pick()]); lam=rnd.choice([F(0),F(1,10**6),F(1,1000),F(rnd.randint(1,999),1000)])*F(n-1,n+1); be=F(l+n-3)/(2*l+n-3)
        run('dS/flat K=1',n,1,lam,F(1),l*(l+n-1),[1+pick()*F(1,n) for _ in range(5)],lambda r:(l/(1-be*lam*r*r),2*be*lam*r*l/(1-be*lam*r*r)**2))
bad=0                                       # wrong S: alpha doubled, must fail somewhere
for n in (3,5,8):
    for l in (2,3,5):
        for r in (F(3,2),F(3),F(10)):
            v,f=deformed(n,1,F(0),F(1),F(l*(l+n-1)),r,lambda r:(F(2*l),F(0))); bad+=v<0
assert bad>0 and ctl>0
print('points:',cnt)
print('smallest value of C/k^2:',{k:float('%.3g'%v) for k,v in mn.items()})
print('the deformed potential is positive at all',tot,'exact points')
print('controls: V_S itself is negative at',ctl,'of them; with alpha doubled the test fails at',bad,'of 27 points')
print('RESULT ALL CHECKS PASSED')
