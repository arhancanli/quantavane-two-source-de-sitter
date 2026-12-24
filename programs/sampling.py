# From certified values of g and g' at p = k*delta to the sign of g on a whole interval.  g(p) = p^10 (2 pi^2)^4 T(p,...,p).
# g is analytic and |g(z)| <= C_a on the strip |Im z| <= a < 1/2.  With psi(x) = exp(-x^2/(2 s^2)), x_k = p-k delta, u_k = x_k/delta,
#   H(p) = sum_k sinc(pi u_k)^2 psi(x_k) [ g(k delta)(1+x_k^2/s^2) + x_k g'(k delta) ],
#   |g(p)-H(p)| <= C_a exp(a^2/(2 s^2)) / (pi sinh(pi a/delta)^2) * int exp(-x^2/(2 s^2)) / sqrt(x^2+a^2) dx        (residue theorem).
# usage: sampling.py PLO PHI 1/delta file_with_VALUE_lines ...
import sys, math, glob
import numpy as np; np.seterr(all="ignore")
from fractions import Fraction as Fr
PI=math.pi; UP=1+1e-6
def Ca(a):
    c=1-2*a; L=sum(1/(n*(n+c)) for n in range(1,20001))+1/20000.; E1=4/math.tanh(.5)*2/(1-math.exp(-2))*math.exp(-c)/c
    r0=np.concatenate([np.arange(0,1,.0005),np.arange(1,60,.002)]); r1=np.append(r0[1:],60.); sh=np.maximum(np.sinh(r0),1e-300)
    A=4*PI*np.exp(2*a*r0)/sh**2*(r0*0+r0/c+L)                                             # J_a(r) <= A(r), decreasing in r
    x1=np.minimum(np.tanh(r1/2)/math.tanh(.5),.999999); B=np.where(r1<.9,2*PI/sh*(math.exp(2*a)*PI**2/2+E1*np.tanh(r1/2)*np.arctanh(x1)/x1),np.inf)
    J=np.minimum(A,B); f=np.sinh(r1)*np.cosh(a*r1)*J**1.5*(r1-r0); f[0]=0.
    first=(2*PI*(math.exp(2*a)*PI**2/2+E1*.001))**1.5*2*.0005**.5*1.01                      # cell [0,.0005]: sinh r J^(3/2) <= const r^(-1/2)
    tail=(4*PI*4.0001*(60/c+L)*math.exp(-.0))**1.5*math.exp(-60*(2-4*a))*10/(2-4*a)         # r > 60
    return UP*4*PI*(PI**3/2/math.cos(PI*a)**2)**1.5*(np.sum(f)+first+tail)
def main():
    lo,hi=Fr(sys.argv[1]),Fr(sys.argv[2]); m=int(sys.argv[3]); dl=1/m; s=.2; W=1.7; nw=int(math.ceil(W*m))
    val={}
    for fn in sys.argv[4:]:
        for l in open(fn):
            if l.startswith('VALUE'): v=l.split(); val[Fr(v[1])]=tuple(map(float,v[2:6]))
    need=range(math.floor(lo*m)-nw,math.ceil(hi*m)+nw+1); miss=[k for k in need if Fr(k,m) not in val]
    if miss: print('RESULT missing %d of %d points, first %s: no statement'%(len(miss),len(need),Fr(miss[0],m))); sys.exit(1)
    best=min(((Ca(a)*math.exp(a*a/(2*s*s))/(PI*math.sinh(PI*a/dl)**2)*(math.sqrt(2*PI)*s/a)*UP),a) for a in np.arange(.25,.45,.01)); es,a=best; c=Ca(a)
    out=sum((1+(k*dl/s)**2+k*dl/a)*math.exp(-(k*dl)**2/(2*s*s)) for k in range(nw,nw+400))*2*c/(PI*W/dl)**2*UP      # nodes outside the window: |g|<=C_a, |g'|<=C_a/a
    N=4000; x=(np.arange(N+1)/N)*dl; eta=dl/N; ks=np.arange(-nw,nw+2); X=x[:,None]-ks[None,:]*dl; u=np.where(np.abs(X)<1e-15,1.,np.sin(PI*X/dl)/np.where(np.abs(X)<1e-15,1.,PI*X/dl))**2*np.exp(-X**2/(2*s*s)); f0=u*(1+X**2/s**2); f1=u*X
    L0=2*PI/3*1.2131/dl+.62/s; L1=s*.6066*2*PI/3/dl+1                                      # Lipschitz constants of the two kernels
    worst=(9e9,None); k=math.floor(lo*m); ok=True
    print('strip a=%.2f C_a=%.3g, sampling error %.3g, nodes outside the window %.3g'%(a,c,es,out))
    while Fr(k,m)<hi:
        v=np.array([val[Fr(k+i,m)] for i in ks]); g,ge,h,he=v.T; H=f0@g+f1@h-f0@ge-np.abs(f1)@he; lip=eta/2*np.sum(L0*(np.abs(g)+ge)+L1*(np.abs(h)+he))*UP
        low=H.min()*(1-1e-9)-lip-es-out; q=low/g[nw]; ok&=low>0; worst=min(worst,(q,k*dl)); k+=1
        if k%(10*m)==0: print('p up to %5.1f: lower bound / value %.3f (H-errors %.3g, Lipschitz %.2g, sampling %.2g)  smallest so far %.3f at p near %.1f'%(k*dl,q,H.min(),lip,es+out,worst[0],worst[1]),flush=True)
    print('RESULT equal labels: T(p,...,p) > 0 %s for all p in [%s,%s]; smallest quotient lower bound/value %.3f near p=%.1f; %d points'%('certified' if ok else 'NOT certified',lo,hi,worst[0],worst[1],len(need))); sys.exit(0 if ok else 1)
if __name__=='__main__': main()
