# independent of exact1.py: starts from K_0(r)=r/sinh r only. No Legendre Q, no residues.
import numpy as np
from numpy.polynomial.legendre import leggauss, legval
def gl(a,b,n): x,w=leggauss(n); return (b-a)/2*x+(a+b)/2,(b-a)/2*w
L=24; d,wd=gl(0,14,260); s0,ws=leggauss(160)
c=np.eye(L+1); f2=np.zeros((L+1,len(d)))
for i,D in enumerate(d):          # phi_l(d)^2 = (1/2) int K_0(s) P_l(cos) dcos , cosh s = 1+sinh^2 d (1-cos)
    s=D*(s0+1); w=D*ws; f2[:,i]=(legval(1-(np.cosh(s)-1)/np.sinh(D)**2,c)*s*w).sum(1)/(2*np.sinh(D)**2)
def U(a,b): 
    A=(2*np.sin(a*d)*np.sin(b*d)*f2*wd).sum(1); return ((2*np.arange(L+1)+1)*A**3).sum(),A
for a,b in ((4,1),(3.5,1),(3,1),(5,2)): u,A=U(a,b); print(a,b,'U=%.6e'%u,'A_l(first)',A[:4]*1)
# control 1: sum over l against the direct angular integral of K0 K0 K0 at one point (three points at distances d3,d4,d5)
K=lambda ch: np.where(ch>1+1e-12,np.arccosh(np.maximum(ch,1+1e-12))/np.sqrt(np.maximum(ch*ch-1,1e-24)),1.0)
D=(0.7,1.1,0.5); x,wx=gl(-1,1,60); ph=(np.arange(48)+.5)*np.pi/24
X,Y,P=np.meshgrid(x,x,ph,indexing='ij'); W=wx[:,None,None]*wx[None,:,None]/4/48
ch=lambda p,q,c: np.cosh(p)*np.cosh(q)-np.sinh(p)*np.sinh(q)*c
dirc=(K(ch(D[0],D[1],X))*K(ch(D[0],D[2],Y))*K(ch(D[1],D[2],X*Y+np.sqrt((1-X*X)*(1-Y*Y))*np.cos(P)))*W).sum()
def sq(l,D): s=D*(s0+1); return (legval(1-(np.cosh(s)-1)/np.sinh(D)**2,c[l])*s*D*ws).sum()/(2*np.sinh(D)**2)
print('control angular: direct %.10f  sum over l %.10f'%(dirc,sum((2*l+1)*sq(l,D[0])*sq(l,D[1])*sq(l,D[2]) for l in range(L+1))))
# control 2: full collapse x3=x4 (must be positive): sum_l not needed, U-type quantity with K_0 squared weights
print('control positivity at a=b (must be >0):',U(1,1)[0],U(4,4)[0])
# control 3: wrong normalisation (2l+1)^2 or missing cube must change the number
A=U(4,1)[1]; print('control wrong weight:',((2*np.arange(L+1)+1)**2*A**3).sum(), 'l=0 only:',A[0]**3)
