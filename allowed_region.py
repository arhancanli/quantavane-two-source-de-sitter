# Averaged Lorentzian 10j symbol W = int dp12 p12^2 10j (up to a positive constant) when ALL five tetrahedron inequalities can hold strictly.
# Nodes 1,2 are collapsed; spokes K_a_j K_b ; outer labels p34, p35, p45. NUMERICAL (floating point).
import numpy as np
h=0.004; d=h*np.arange(1,5001)      # the integrands are even and analytic in d and vanish at 0: the plain sum is exponentially accurate
co=1/np.tanh(d); sh=np.sinh(d)
def phi(p,L):
    # sqrt(p^2+(l+1)^2) f_{l+1} = (2l+1) coth f_l - sqrt(p^2+l^2) f_{l-1}. Upward from l=0,1 where sinh d > cut (stable there),
    # downward (Miller, long start, normalised by l=0,1) where sinh d <= cut. Downward alone is WRONG at large d: the wanted solution decays only for l > e^d.
    p=max(p,1e-5); cut=max(L/6.,1.0); f0=np.sin(p*d)/(p*sh); f1=(co*f0-np.cos(p*d)/sh)/np.sqrt(p*p+1); out=np.zeros((max(L,1)+1,len(d))); out[0]=f0; out[1]=f1
    up=sh>cut
    for l in range(1,L): out[l+1]=((2*l+1)*co*out[l]-np.sqrt(p*p+l*l)*out[l-1])/np.sqrt(p*p+(l+1)**2)
    lo=~up; c=co[lo]; y1=np.zeros(lo.sum()); y=np.full(lo.sum(),1e-250); dn=np.zeros((max(L,1)+1,lo.sum()))
    for l in range(L+300+int(3*p),0,-1):
        y1,y=y,((2*l+1)*c*y-np.sqrt(p*p+(l+1)**2)*y1)/np.sqrt(p*p+l*l)
        if l-1<=max(L,1): dn[l-1]=y
        s=np.where(np.abs(y)>1e100,1e-100,1.0)
        if (s<1).any(): y=y*s; y1=y1*s; dn*=s
    a,b=f0[lo],f1[lo]; u=np.abs(a)>np.abs(b); out[:,lo]=dn*np.where(u,a/np.where(u,dn[0],1),b/np.where(u,1,dn[1]))
    return out[:L+1]
L=60; lw=2*np.arange(L+1)+1
def spoke(a,b,f,g): return (np.sin(a*d)*np.sin(b*d)/(a*b)*f*g).sum(1)*h
f=phi(1.0,L); print('control sum rule (=1):',(lw[:,None]*f*f).sum(0)[[50,200,300,800]], '(d=3.2 needs large L)')
g=phi(1e-4,L); A=spoke(4,1,g,g); print('control p->0, compare check_exact (-1.7313e-06):',(lw*(8*A)**3).sum())
print('Lorentzian family a3=p45=D, a4=a5=p34=p35=l=0.6 D, b=0.5 ; Euclidean control l=0.9 D')
for q in (0.6,0.9):
    row=[]
    for D in np.arange(4,17,1.0):
        l=q*D; fl=phi(l,L); fD=phi(D,L); A=spoke(D,.5,fl,fl); B=spoke(l,.5,fl,fD); row.append((D,(lw*A*B*B).sum()*D*l*l))
    print('l/D=',q,' '.join('%g:%+.2e'%r for r in row))
