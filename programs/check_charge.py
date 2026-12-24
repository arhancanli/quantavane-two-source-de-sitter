#!/usr/bin/env python3
"""Program 6. Exact rational arithmetic for the critical-charge theorem (D = 6, 7), the higher harmonics (D >= 8) and the explicit regions.
Written from the statements alone; shares no code with check_order.py. Each part has a control that must fail."""
from fractions import Fraction as Q
import random, sys
random.seed(52)
def rnd(a,b,d=97): return Q(a)+(Q(b)-Q(a))*Q(random.randint(1,d-1),d)
def bg(n,q,lam,r):
    s=Q(1)/r**(n-1); x=1-lam+q; N=n-1
    return s, 1-lam*r*r-x*s+q*s*s, -2*lam*r*r+N*x*s-2*N*q*s*s
def F1():                                   # f falls with q at fixed r_h/r_c; f(r_c) stays 0
    for _ in range(300):
        n=random.randint(3,12); N=n-1; rc=rnd(1,3); sc=1/rc**N; l0=(1-sc)/(rc**2-sc); r=1+(rc-1)*rnd(0,1); q1=rnd(0,1); q2=q1+rnd(0,1)
        L=lambda q: l0*(1-q*sc)
        a=bg(n,q1,L(q1),r)[1]; b=bg(n,q2,L(q2),r)[1]; s=1/r**N
        if not b<a or bg(n,q1,L(q1),rc)[1]!=0: return False
        if (b-a)/(q2-q1)*r**(2*N)!=l0*sc*r**(2*N+2)-(1+l0*sc)*r**N+1: return False
    return True
def V(n,m,k2,A,f,rf,s):
    """r^2 V_-/f for free f, r f', from V + f S' - S^2 = f U/r^2, S = f h'/h, h = r^(n/2-1) H, H = m + nAs/2 (derivatives by hand rules)"""
    N=n-1; H=m+n*A*s/2; e=Q(n,2)-1-N*(n*A*s/2)/H              # e = r h'/h
    # r e' = -N r (1 - m/H)' ; r H' = -N nAs/2
    re=-N*(m*(-N*n*A*s/2)/H**2)*1; w=1-m/H; U=k2*(1-Q(2*N,n)*w)
    return U-(rf*e+f*re-f*e)+f*e*e, w
def F4(bad=False):                              # derivative in w, checked by finite differences of the exact quadratic in w
    for _ in range(300):
        n=random.randint(3,12); N=n-1; l=random.randint(2,5); m=Q((l-1)*(l+n)); k2=Q(l*(l+N)); f,rf,s=rnd(-1,2),rnd(-3,3),rnd(0,1); A1,A2=rnd(0,9),rnd(9,20)
        v1,w1=V(n,m,k2,A1,f,rf,s); v2,w2=V(n,m,k2,A2,f,rf,s); wm=(w1+w2)/2          # quadratic in w: slope of the chord = derivative at the middle
        if (v2-v1)/(w2-w1)!=N*(rf-2*N*f*(1-(1 if bad else 2)*wm)-2*k2/n): return False
    return True
def quad(n):
    """a - c and b - c, times 1 + ns, as coefficient triples (s^2, s, 1); discriminants"""
    c=Q(4*(n+1),n*(n-1)); a=(Q(-n),2*n+3-c*n,-2-c); b=(Q(-2*(n+2)),2*n+6-c*n,-2-c)
    for _ in range(40):
        s=rnd(0,1); q=rnd(0,1); w1=(n*s-1)/(1+n*s)                          # 2w-1 at w = ns/(1+ns)
        lhs=s*(1+q-2*q*s)+2*(1-s)*(1-q*s)*w1-c; ev=lambda p:p[0]*s*s+p[1]*s+p[2]
        assert lhs*(1+n*s)==(1-q)*ev(a)+q*ev(b)
    return a[1]**2-4*a[0]*a[2], b[1]**2-4*b[0]*b[2]
def F4num():                                    # the whole of step 4 at random real holes with lam > 0: Z < 4(n+1)/n
    for _ in range(1500):
        n=random.choice((4,5)); N=n-1; q=rnd(0,1); lam=Q(N,n+1)*(1-q)*rnd(0,1); r=rnd(1,4); s,f,rf=bg(n,q,lam,r)
        if f<0: continue
        w=n*s/(1+n*s)
        if not rf-2*N*f*(1-2*w)<Q(4*(n+1),n): return False
    return True
def H():                                        # 2(2m+nA)[4U_l(1)+N(nq-1)] = N n A^2 - [4nN+8k2(n-2)]A + 16k2 m - 4Nm
    T=lambda n,l,A: (lambda N,m,k2: N*n*A*A-(4*n*N+8*k2*(n-2))*A+16*k2*m-4*N*m)(n-1,(l-1)*(l+n),l*(l+n-1))
    for _ in range(300):
        n=random.randint(3,14); l=random.randint(2,8); A=rnd(2,40); N=n-1; m=(l-1)*(l+n); k2=l*(l+N); q=A*(A-2)/(2*n*A+4*m)
        U=k2*(2*m-(n-2)*A)/(2*m+n*A)
        if 2*(2*m+n*A)*(4*U+N*(n*q-1))!=T(n,l,A): return False
    q=lambda n,l,A: Q(A)*(Q(A)-2)/(2*n*Q(A)+4*(l-1)*(l+n)); ok=True
    ok&= T(6,3,Q(14))==0==T(6,3,Q(78,5)) and T(6,3,Q(15))<0 and q(6,3,14)==Q(7,10) and q(6,3,Q(78,5))==Q(221,270)
    ok&= T(7,3,Q(68,7))==0==T(7,3,Q(20)) and T(7,3,Q(15))<0 and q(7,3,Q(68,7))==Q(17,49) and q(7,3,20)==1
    for n in range(6,60): ok&= T(n,3,Q(14))==-108*(n-6)*(n+3) and Q(1,n)<q(n,3,14)==Q(14,3*n+2)<1        # l = 3 in every D >= 9
    disc=lambda n,l: (4*n*(n-1)+8*l*(l+n-1)*(n-2))**2-4*(n-1)*n*(16*l*(l+n-1)-4*(n-1))*(l-1)*(l+n)
    ok&= disc(5,3)<0 and disc(6,4)<0 and T(4,2,Q(8))==4*(3*64-52*8+222)
    return ok
def G():                                        # q_c: B = B_c <=> q = q_c at fixed r_h/r_c ; q_s ; the D = 6 numbers
    for _ in range(200):
        n=random.randint(5,12); N=n-1; rc=rnd(1,2); sc=1/rc**N; l0=(1-sc)/(rc**2-sc); A=rnd(3,2*(n+2)); m=n+2
        q=(A*A-(n+1)*A*(1-l0))/(4*m+(n+1)*A*(1+l0*sc)); lam=l0*(1-q*sc)
        if A*A-(n+1)*(1-lam+q)*A!=4*m*q: return False
        A0=Q(2*(n+2),n-2); q=rnd(0,1); lam=rnd(0,1)                          # A <= A0  <=>  p(A0) >= 0  <=>  linear inequality
        if (A0*A0-(n+1)*(1-lam+q)*A0-4*m*q>=0)!=((n+1)*(1-lam)+3*N*q<=2*Q(n+2,n-2)): return False
    # Lambda r_h^2 = 10 lam = 6(1-q) at the D = 6 extremal line; (67 -+ 4 t)/108 -> (41 +- 4 t)/18
    return all(6*(1-(67+4*t)/108)==(41-4*t)/18 for t in (Q(3),Q(-3),Q(19,6)))
if __name__=='__main__':
    d4,d5,d6=quad(4),quad(5),quad(6)
    R={'F step 1':F1(),'F step 4, derivative':F4(),'F step 4, control (wrong factor) rejected':not F4(True),
       'F step 4, discriminants D=6: -359/9, -1100/9; D=7: -15, -396/5':d4==(Q(-359,9),Q(-1100,9)) and d5==(Q(-15),Q(-396,5)),
       'F control: D=8 fails (first discriminant 449/25 > 0)':d6[0]==Q(449,25),'F step 4 at random holes':F4num(),'H':H(),'explicit regions':G()}
    for k,v in R.items(): print(f'{k}: {v}')
    ok=all(R.values()); print('RESULT ALL CHECKS PASSED' if ok else 'RESULT NOT PASSED'); sys.exit(0 if ok else 1)
