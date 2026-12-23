# Theorem: T(p,...,p) > 0 for all p in [PLO,PHI] (all ten labels equal to p); with the option "small" also for all p in [0,PLO].
# f(p) = (2 pi^2)^4 T(p,...,p).  On [p,p1]: f >= min(f(p),f(p1)) - (p1-p)^2/8 * F(p),  F(p) >= sup_{q>=p} |f''(q)|  (function curv).
# f(p) at the grid points: certified by explicit_symbol.py (subprocess, all labels equal).
# curv: f'' = sum_e T[d^2 K_e] + 2 sum_{e<e'} T[dK_e dK_e'].  Outer pair (1,2); a term is at most
#   4 pi int_0^inf sinh^2 r k_a(r)/sinh r prod_{j=3,4,5} ( chi_j J_j(r) )^(1/2) dr,  chi(a,b) = int |K^a K^b| K_0,  J(a,b)(r) = int (K^a(x_1,.) K^b(x_2,.))^2,
#   |d_q^n K_q| sinh r <= k_n: k_0 = min(r,1/q), k_1 = min(r^2/2, r/q+1/q^2), k_2 = min(r^3/3, r^2/q+2r/q^2+2/q^3)  (K_q sinh r = int_0^r cos(q t) dt); decreasing in q, increasing in r.
# small: for 0<=q<=p: f(q) >= f(p) - 0.4346*10*Tail(pi/p), Tail(x) = 4 pi int_x^inf r sinh r (pi^5/2 I2_0(r))^(3/2) dr: sinc decreases on [0,pi] and |sinc|<=0.2173 beyond pi.
# usage: equal_labels.py PLO PHI guess_of_f(PLO) [small] [plan]
import sys, math, subprocess, time, os
from fractions import Fraction as Fr
import numpy as np
from math import comb, factorial
PI=math.pi; UP=1+1e-6; g=.02; N=4000; tr=(np.arange(N)+1)*g; tl=np.arange(N)*g; shl=np.where(tl>0,np.sinh(tl),1.)
def kern(q,n,r):
    if n==0: return np.minimum(r,1/q)
    if n==1: return np.minimum(r*r/2,r/q+1/q**2)
    return np.minimum(r**3/3,r*r/q+2*r/q**2+2/q**3)
pairs=((0,0),(0,1),(0,2),(1,1)); DL=5; RC=160      # cells in r of length .1 up to 16, then closed form up to 80
def curv(q):
    k=[kern(q,n,tr) for n in range(3)]; c=[1/q,max(1/q,1/q**2),max(1/q,1/q**2,2/q**3)]
    X={}; J={}; J4=[]
    sq=[]
    for v in k: s=v*v/shl; s[0]=v[0]**2/g; sq.append(s); u=v**4/shl**2; u[0]=v[0]**4/g**2; J4.append(4*PI*(np.sum(u)*g+1e-20))
    H=[np.append(np.cumsum(s[::-1])[::-1]*g,0)+1e-20 for s in sq]
    n0=np.arange(RC)*DL
    for a,b in pairs:
        v=k[a]*k[b]*tr/shl; v[0]=k[a][0]*k[b][0]; X[a,b]=4*PI*(np.sum(v)*g+1e-20)*UP; out=[]
        for n in n0:
            j=np.arange(2400); m=np.maximum(0,np.maximum(n-1-j,j-n-DL)); lo=np.maximum(H[b][m],0)      # H(d+r) is dropped
            val=2*PI/math.sinh(n*g)*(np.sum(sq[a][j]*lo)*g+1e-20) if n else 1e300; out.append(min(val,math.sqrt(J4[a]*J4[b])))
        x=16+.1*np.arange(640); kk=2*(a+b); P=(x+1.1)*sum(comb(kk,i)*(1.1+x)**(kk-i)*factorial(i) for i in range(kk+1)); J[a,b]=np.append(np.array(out),4*PI/np.sinh(x)**2*P*(c[a]*c[b])**2)*UP
    r1=.1*(np.arange(RC+640)+1); s=lambda a,b,c:math.sqrt(X[a]*X[b]*X[c]); w=lambda a,b,c:np.sqrt(J[a]*J[b]*J[c]); z=(0,0); o=(0,1); t=(0,2); d=(1,1)
    T=[6*w(t,z,z)*s(z,z,z)+3*w(z,z,z)*s(t,t,z)+2*(3*w(d,z,z)*s(z,z,z)+12*w(o,o,z)*s(z,z,z)+18*w(o,z,z)*s(o,o,z)+3*w(z,z,z)*s(d,o,o)), 2*(6*w(o,z,z)*s(z,z,z)+3*w(z,z,z)*s(o,o,z)), w(z,z,z)*s(z,z,z)]
    return UP*4*PI*(sum(np.sum(.1*np.sinh(r1)*kern(q,n,r1)*T[n]) for n in range(3))+1e-12)
def tail0(x):
    r=x+.01*np.arange(6000); r1=r+.01; I2=PI/4*(r1+1)*(r1**4+4*r1**3+12*r1**2+24*r1+24)/np.sinh(r)**2; return UP*4*PI*(np.sum(r1*np.sinh(r1)*(PI**5/2*I2)**1.5)*.01+1e-9)
def cert(p,fg):
    st=5 if p<=3 else 8 if p<=6 else 10; here=os.path.dirname(os.path.abspath(__file__))
    out=subprocess.run([sys.executable,'-I',os.path.join(here,'explicit_symbol.py')]+[str(p)]*5+['auto:%g'%(fg*.08),'%g'%(1e3*fg),'step=%d'%st],capture_output=True,text=True).stdout
    v=[l for l in out.splitlines() if l.startswith('VALUE')]; assert len(v)==1 and 'no cut found' not in out,out[-600:]; return tuple(map(float,v[0].split()[1:]))
def main():
    plo,phi=Fr(sys.argv[1]),Fr(sys.argv[2]); fg=float(sys.argv[3]); t0=time.time(); p=plo; ok=True; n=1
    if 'plan' in sys.argv:       # only the grid that would be used, with f replaced by a power law; proves nothing
        q=float(p); f=fg
        while q<phi: F=curv(q); st=.9*math.sqrt(8*.55*f*.8/F); n+=1; q+=st; f*=(1-st/q)**(10 if q>1 else 6); print('%.3f %.3g %.3g %.4f'%(q,f,F,st),flush=True) if n%10==2 else 0
        print('about %d points'%n); return
    lo,hi=cert(p,fg); print('p=%s f in [%.6g, %.6g] (%.0f s)'%(p,lo,hi,time.time()-t0),flush=True); ok&=lo>0
    if 'small' in sys.argv: c=4.346*tail0(PI/float(p)); print('all q in [0,%s]: f(q) >= %.4g'%(p,lo-c)); ok&=lo-c>0
    while ok and p<phi:
        F=curv(float(p)); d=Fr(int(1000*math.sqrt(8*.55*lo/F)),1000); 
        while True:
            assert d>0; p1=min(p+d,phi); l1,h1=cert(p1,lo*float(p/p1)**8); low=min(lo,l1)-float(p1-p)**2/8*F*UP
            if low>0: break
            d/=2; d=Fr(int(d*1000),1000)
        n+=1; print('p=%s f in [%.6g, %.6g], |f\'\'|<=%.3g, on the interval f >= %.3g (%.0f s)'%(p1,l1,h1,F,low,time.time()-t0),flush=True); p,lo=p1,l1
    print('RESULT equal labels: T(p,...,p) > 0 %s for all p in [%s,%s], %d certificates (%.0f s)'%('certified' if ok else 'NOT certified',0 if 'small' in sys.argv else plo,phi,n,time.time()-t0)); sys.exit(0 if ok else 1)
main()
