# One Lorentzian 10j symbol at given labels (NUMERICAL): node 1 at the origin, the other four points expanded in spherical harmonics.
# 10j = (2 pi^2)^-4 (4 pi)^4 sum over l on the six edges among nodes 2..5 of prod(2l+1) (-1)^(sum l) {6j} prod_nodes (3j 000) prod_nodes R_node,
# R_node[l,m,n] = int_0^inf sinh^2 d K_{p1j}(d) phi_l phi_m phi_n dd ,  K_p(d) = sin(p d)/(p sinh d).
# usage: pointwise.py LMAX MODE   MODE = table | negative | allowed
import sys, math, numpy as np
from functools import lru_cache
h=0.01; d=h*np.arange(1,2401); co=1/np.tanh(d); sh=np.sinh(d)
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
f=math.factorial
def tri(a,b,c): return f(a+b-c)*f(a-b+c)*f(-a+b+c)/f(a+b+c+1)
def ok(a,b,c): return abs(a-b)<=c<=a+b and (a+b+c)%2==0
@lru_cache(None)
def w000(a,b,c):
    if not ok(a,b,c): return 0.0
    g=(a+b+c)//2; return (-1)**g*math.sqrt(tri(a,b,c))*f(g)/(f(g-a)*f(g-b)*f(g-c))
@lru_cache(None)
def sixj(a,b,c,x,y,z):
    q=math.sqrt(tri(a,b,c)*tri(a,y,z)*tri(x,b,z)*tri(x,y,c)); lo=max(a+b+c,a+y+z,x+b+z,x+y+c); hi=min(a+b+x+y,b+c+y+z,a+c+x+z)
    return q*float(sum((-1)**t*f(t+1)//1*1.0/(f(t-a-b-c)*f(t-a-y-z)*f(t-x-b-z)*f(t-x-y-c)*f(a+b+x+y-t)*f(b+c+y+z-t)*f(a+c+x+z-t)) for t in range(lo,hi+1)))
@lru_cache(None)
def weights(L):
    r=range(L+1); I=[]; W=[]
    for x in r:
      for y in r:
        for z in r:
          if not ok(x,y,z): continue
          for u in r:
            for v in r:
              if not ok(u,v,z): continue
              for w in r:
                if ok(x,v,w) and ok(u,y,w):
                    c=w000(x,y,z)*w000(x,v,w)*w000(u,y,w)*w000(u,v,z)
                    I.append((x,y,z,u,v,w)); W.append((-1)**(x+y+z+u+v+w)*c*sixj(x,y,z,u,v,w)*(2*x+1)*(2*y+1)*(2*z+1)*(2*u+1)*(2*v+1)*(2*w+1))
    return np.array(I).T,np.array(W)
def tenj(p,L):   # p[(i,j)], i<j in 1..5 ; edges x=23,y=24,z=25,u=45,v=35,w=34
    F={e:phi(p[e],L) for e in p if e[0]>1}; K={j:np.sin(max(p[(1,j)],1e-5)*d)/(max(p[(1,j)],1e-5)*sh)*sh*sh*h for j in (2,3,4,5)}
    R=lambda j,a,b,c: np.einsum('ld,md,nd,d->lmn',F[a],F[b],F[c],K[j],optimize=True)
    R2=R(2,(2,3),(2,4),(2,5));R3=R(3,(2,3),(3,5),(3,4));R4=R(4,(2,4),(4,5),(3,4));R5=R(5,(2,5),(4,5),(3,5))
    (x,y,z,u,v,w),W=weights(L); t=W*R2[x,y,z]*R3[x,v,w]*R4[y,u,w]*R5[z,u,v]; m=np.maximum.reduce([x,y,z,u,v,w])
    c=(4*math.pi)**4/(2*math.pi**2)**4; s=[c*t[m<=k].sum() for k in range(L+1)]; return s
E10=[(i,j) for i in range(1,6) for j in range(i+1,6)]
if __name__=='__main__':
    L=int(sys.argv[1]); mode=sys.argv[2]
    if mode=='table':   # Baez-Christensen gr-qc/0110044, Table 2: 53.42, 9.526e-3, 9.095e-6
        for q in (0,1,2): s=tenj({e:float(q) for e in E10},L); print('all labels',q,'partial sums',['%.5g'%v for v in s])
    elif mode=='allowed':  # every tetrahedron inequality strict; the six large labels are edge lengths of a tetrahedron in R^(2,1) with spacelike faces
        for D in np.arange(4.,16.1,0.5):
            l=0.6*D; p={(1,2):.6,(1,3):D,(1,4):l,(1,5):l,(2,3):.5,(2,4):.5,(2,5):.5,(3,4):l,(3,5):l,(4,5):D}
            s=tenj(p,L); print('D=%.1f'%D,'%.6e'%s[-1],'cutoffs L-2,L-1: %.6e %.6e'%(s[-3],s[-2]),flush=True)
    else:               # labels of CLAIM.md Theorem 1, p12 free: a negative value must occur for some p12
        tot=0
        for p12 in np.arange(0.25,10.01,0.25):
            p={(1,2):p12,(1,3):4.,(1,4):4.,(1,5):4.,(2,3):1.,(2,4):1.,(2,5):1.,(3,4):0.,(3,5):0.,(4,5):0.}
            s=tenj(p,L); tot+=0.25*p12**2*s[-1]; print('p12=%.2f'%p12,'%.6e'%s[-1],'cutoffs L-2,L-1: %.6e %.6e'%(s[-3],s[-2]),flush=True)
        A=[float((2*np.sin(4*d)*np.sin(d)*q*q).sum()*h) for q in phi(0.,L)]; ex=(2/math.pi)**3/512*sum((2*l+1)*a**3 for l,a in enumerate(A))
        print('CONTROL int p12^2 10j dp12 = %.5e , from the averaged formula with the same cutoff %.5e , full formula -8.7243e-10'%(tot,ex))
