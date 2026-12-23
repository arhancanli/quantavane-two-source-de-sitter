# The constant N of Theorem 3 (double smeared null energy, d = 4). (A) the formula; (B) direct diagonalisation in a product basis. Floating point.
import numpy as np, math, sys
from scipy.special import loggamma
from constants import nodes
from numpy.polynomial.legendre import leggauss
def weyl2(mu2):    # m for chi'' = (1 + mu^2 x^2) chi, parabolic cylinder function at 0
    mu=np.sqrt(mu2); a=1/(4*mu); return -2*np.sqrt(mu)*np.exp(loggamma(.75+a)-loggamma(.25+a))
def Phi(y,ng):     # g = 1 + cos(theta)
    x,w=leggauss(ng); th=np.pi*(x+1)/2; g=1+np.cos(th); m=weyl2(1j*g[None,:]/(2*np.pi**2*y[:,None]))
    return ((m+1)/(m-1)*(1-np.cos(th))*w*np.pi/2).sum(1)/np.pi
def formula(ng,sign=-1):
    t,w=nodes(-30,8,24); y=np.exp(t); norm=1/(64*np.pi**2)      # |v|^2; the tail y > e^8 uses |Phi| = 2|v|^2/y
    return -(w*y*np.log(1+sign*np.abs(Phi(y,ng))**2)).sum()/(2*np.pi)+4*norm**2*np.exp(-8.)/(2*np.pi)
def direct(M,N):   # M nodes of the operator with kernel e^(-|q-q'|) (Gauss quadrature of its spectral measure), N Laguerre modes in p
    k0=1/(8*np.pi**2); tot=0; H=[];v=[]
    th=np.pi*(np.arange(M)+1)/(M+1); g=1+np.cos(th); r=np.sin(th)/math.sqrt(M+1)
    B=np.array([[k0*2*(-1)**(k+l)*(math.comb(6,3+k-l) if abs(k-l)<=3 else 0)/8*math.sqrt((k+1)*(k+2)*(l+1)*(l+2)) for l in range(N)] for k in range(N)])
    A=np.kron(np.diag(g),B); v=np.kron(r,np.eye(N)[0]*math.sqrt(k0*2/8)); V=2*np.outer(v,v); L=np.linalg.cholesky(A+V)
    return -.5*(np.sqrt(np.maximum(np.linalg.eigvalsh(L.T@(A-V)@L),0)).sum()-np.trace(A))
ok=True; c=16*np.pi**2; a,b=formula(40),formula(80); print('formula: N = %.6e, 16 pi^2 N = %.7f (40 nodes %.7f)'%(b,c*b,c*a)); ok&=abs(a-b)<1e-7
d=[c*direct(M,N) for M,N in ((2,3),(4,6),(6,8),(9,10))]; print('direct, 6, 24, 48, 90 modes: 16 pi^2 N >= %.6f %.6f %.6f %.6f'%tuple(d)); ok&=d[0]<d[1]<d[2]<d[3]<c*b and d[3]>.95*c*b
bad=c*formula(40,sign=1); print('control: wrong sign of the pair term gives %.6f'%bad); ok&=abs(bad-c*b)>1e-3
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
