# Exact limiting flow at lambda -> 1+ : s=lambda-1, v_a=w_a/s, u=u_s fixed, s->0.
#  d ln u/d ln s = -N_us/(14336 (1+u)^2 u^6),  d w_1/d ln s = w_1+N_v1/(14336 (1+u)^2 u^6), w_2,w_3 the same with 2N,
#  d ln G/d ln s = N_G/(7168 (1+u)^2 u^4);  N = the s^0 part of sum u^n P_n(1+s, w/s).
from fractions import Fraction as F
from math import comb
P={}
for ln in open('betas.txt'):
    if ln[0]=='#': continue
    n,k,a,b,c,d,co=ln.split(); P.setdefault(n,[]).append((int(k),int(a),(int(b),int(c),int(d)),int(co)))
LIM={};LOW={}
for n in P:
    acc={}
    for k,a,e,co in P[n]:
        for j in range(a+1):
            o=j-sum(e)
            if o<=0: acc[o,k,e]=acc.get((o,k,e),0)+co*comb(a,j)
    LOW[n]=[x for x,c in acc.items() if c and x[0]<0]
    LIM[n]={(k,e):c for (o,k,e),c in acc.items() if c and o==0}
def N(n,u,w):
    r=0
    for (k,e),c in LIM[n].items(): r+=c*u**k*w[0]**e[0]*w[1]**e[1]*w[2]**e[2]
    return r
def field(x):
    u,w=x[0],x[1:]; d=14336*(1+u)**2*u**6
    return [-u*N('us',u,w)/d, w[0]+N('v1',u,w)/d, w[1]+2*N('v2',u,w)/d, w[2]+2*N('v3',u,w)/d]
def kG(x): u=x[0]; return N('G',u,x[1:])/(7168*(1+u)**2*u**4)
if __name__=='__main__':
    print('terms that would blow up as s->0:',LOW)
    for n in LIM:
        print(n)
        for k in sorted({k for k,e in LIM[n]}): print('   u^%d:'%k,{e:c for (kk,e),c in LIM[n].items() if kk==k})
    # integrate towards s->0 from a point typical for the published trajectory
    import math
    for u0,w0 in ((3.0,(1/224,3/112,1/28)),(14.0,(0.2,-0.2,0.1)),(0.3,(0,0,0)),(1e-3,(0.01,0.02,0.03))):
        x=[u0,*w0]; t=0; out=[]
        h=1e-3
        try:
            while t>-120:
                f=lambda z:[-c for c in field(z)]
                k1=f(x);k2=f([a+h/2*b for a,b in zip(x,k1)]);k3=f([a+h/2*b for a,b in zip(x,k2)]);k4=f([a+h*b for a,b in zip(x,k3)])
                y=[a+h/6*(p+2*q+2*r+s) for a,p,q,r,s in zip(x,k1,k2,k3,k4)]
                sc=max(abs(a-b)/(abs(a)+1e-9) for a,b in zip(y,x))
                if sc>0.02: h/=2; continue
                x=y;t-=h
                if sc<0.002: h=min(h*1.5,0.05)
                if h<1e-12: break
                if max(map(abs,x))>1e9: break
        except (OverflowError,ZeroDivisionError): pass
        print('start',u0,w0,'-> ln s change %.3f'%t,'u,w=',x,'exponent of G',kG(x),'field',field(x))
