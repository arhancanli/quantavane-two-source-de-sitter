"""Program 7 (exact rational arithmetic, Python standard library only): static scalar-type modes (sigma = 0).
A static solution u of the master equation is expanded in powers of r - r0 at random rational data, n = 2..8, K = 1, 0, -1, both signs
of lambda.  F, F^t_t, F^r_r are built from u.  Tested as power series:
 (A) the r i equation  (r^(n-2)F^r_r)' + f'/(2f) (r^(n-2)F^r_r - r^(n-2)F^t_t) = 2 (r^(n-2)F)'   and   F^t_t + F^r_r = -2(n-2)F,
 (B) Newton's equation (P Y')' = R Y for Y = r^(n-2)(F^r_r - 2F), P = f^2/(r^(n-2) f'^2), R = f [k^2 - 2(n-1)K + (n-2)f]/(r^n f'^2).
Control: (B) with k^2 - 2nK in place of k^2 - 2(n-1)K must fail for K = 1, -1."""
from fractions import Fraction as Q
import random
L=7; one=[Q(1)]+[Q(0)]*(L-1)
def mul(a,b):
    c=[Q(0)]*L
    for i,x in enumerate(a):
        for j in range(L-i): c[i+j]+=x*b[j]
    return c
def inv(a):
    c=[Q(0)]*L; c[0]=1/a[0]
    for k in range(1,L): c[k]=-sum(a[j]*c[k-j] for j in range(1,k+1))/a[0]
    return c
def d(a): return [(j+1)*a[j+1] for j in range(L-1)]+[Q(0)]
def add(*t): return [sum(z) for z in zip(*t)]
def s(k,a): return [Q(k)*x for x in a]
def zero(e,k): return all(x==0 for x in e[:k])
rnd=random.Random(1); q=lambda:Q(rnd.randint(1,9),rnd.randint(1,7)); tot=0; bad=0; ctl=0
for n in range(2,9):
    for K in (1,0,-1):
        for sign in (1,-1):
            lam,M2,k2,r0,u0,u1=sign*q(),q(),q()+n,q(),q(),q()+Q(1,97); r=[r0,Q(1)]+[Q(0)]*(L-2); ri=inv(r)
            def rp(k):
                z=one
                for _ in range(abs(k)): z=mul(z,r if k>0 else ri)
                return z
            x=s(M2,rp(1-n)); f=add(s(K,one),s(-lam,rp(2)),s(-1,x)); m=k2-n*K; H=add(s(m,one),s(Q(n*(n+1),2),x)); hh=add(s(Q(n,2)-1,ri),mul(d(H),inv(H)))
            V1=s(Q(k2)/2,mul(mul(f,mul(rp(-2),inv(H))),add(s(2*m,one),s(-(n+1)*(n-2),x)))); fi=inv(f); fp=d(f)
            g1=add(s(2,hh),s(-1,mul(fp,fi))); g0=mul(V1,mul(fi,fi)); u=[u0,u1]+[Q(0)]*(L-2)
            for k in range(L-2): u[k+2]=(sum(g1[j]*(k-j+1)*u[k-j+1] for j in range(k+1))+sum(g0[j]*u[k-j] for j in range(k+1)))/((k+2)*(k+1))
            half=s(Q(1,2),inv(H)); fu=mul(f,d(u)); lo=s(-1,mul(r,mul(fp,fi))); hi=s(2,mul(r,hh)); rV=mul(r,mul(V1,fi))
            F=mul(half,add(s(Q(k2)/n,mul(ri,u)),fu))                                              # r^(n-2) F
            T=s(-1,mul(half,add(mul(add(s(k2,ri),rV),u),mul(fu,add(s(n+2,one),lo,hi)))))          # r^(n-2) (F^t_t - 2F)
            Y=mul(half,add(mul(add(s(-k2,ri),rV),u),mul(fu,add(s(2-n,one),lo,hi))))               # r^(n-2) (F^r_r - 2F)
            A=add(Y,s(2,F)); B=add(T,s(2,F)); assert zero(add(A,B,s(2*(n-2),F)),4)
            assert zero(add(d(A),s(Q(1,2),mul(mul(fp,fi),add(A,s(-1,B)))),s(-2,d(F))),4)
            w=inv(mul(fp,fp)); P=mul(mul(mul(f,f),rp(2-n)),w)
            def newton(c): return zero(add(d(mul(P,d(Y))),s(-1,mul(mul(mul(mul(f,rp(-n)),w),add(s(c,one),s(n-2,f))),Y))),3)
            assert newton(k2-2*(n-1)*K); tot+=1
            if K: ctl+=1; bad+=not newton(k2-2*n*K)
assert bad==ctl>0
print('static equations and Newton\'s equation hold in',tot,'random cases'); print('control: the changed equation fails in',bad,'of',ctl,'cases'); print('RESULT ALL CHECKS PASSED')
