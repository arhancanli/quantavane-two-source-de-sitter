# NUMERICAL (floating point). The limit problem at the edge of the region for D = 4 (Section 5 of the paper), tested without microlocal analysis.
# Flat slice, edge with second fundamental form k_ij = D_i D_j rho, lapse N = rho + a rho^2, extra term (1/2) P phi^2, transverse momentum p = 1.
# To first order in the inverse of the transverse momentum the generator is
#   (1/2) int dz { (z + eps a z^2)(pi^2 + psi_z^2 + psi^2) + eps (-2 k(p,p) z^2 + tr k/2 + P) psi^2 },  z = distance from the edge.
# The program computes the first-order change of the vacuum covariance after the flow parameter s = 0.6, on smooth test functions at z of order one,
# and its squared Hilbert-Schmidt norm. This is a quadratic form in (a, k(p,p), tr k/2 + P). The edge theorem says that it can vanish for all directions p
# only if k = theta h, a = theta/2 and P = -theta (for D = 4, kappa = 1); in particular the edge is umbilic.
# The part of the vacuum covariance that comes from the curved edge coordinates is included.
import numpy as np
from scipy.special import k0,k1
failed=0
def check(name,good):
    global failed
    failed+=not good; print(('ok      ' if good else 'FAILED  ')+name,flush=True)
def gram(n,s=0.6,v0=-10.,v1=2.6):          # v = log z, cut off at z = exp(v0) and exp(v1)
    dv=(v1-v0)/(n+1); v=v0+dv*np.arange(1,n+1); z=np.exp(v); ze=np.exp(v0+dv*(np.arange(n+1)+.5))
    D=np.zeros((n+1,n)); i=np.arange(n); D[i,i]=1/dv; D[i+1,i]=-1/dv
    e,O=np.linalg.eigh(D.T@D+np.diag(z**2)); w=np.sqrt(e); co=1/np.tanh(np.pi*w); q=co/(2*w); p=co*w/2      # vacuum = thermal state at 2 pi
    R=lambda M:O.T@M@O
    pert={'a':(R(np.diag(z)),R(D.T@(ze[:,None]*D)+np.diag(z**3))),'k':(0*O,R(np.diag(z**3))),'P':(0*O,R(np.diag(z)))}
    x,g=np.polynomial.legendre.leggauss(40); t=(x+1)*s/2; g=g*s/2
    c=np.cos(np.outer(t,w)); S=np.sin(np.outer(t,w)); I=lambda a,b:(a*g[:,None]).T@b
    d=np.abs(z[:,None]-z[None,:]); sm=z[:,None]+z[None,:]; np.fill_diagonal(d,1.); K0=k0(d); K1=d*k1(d)
    np.fill_diagonal(K0,-np.log(z*dv/2)-np.euler_gamma+1.5); np.fill_diagonal(K1,1.)
    Cq1=R(-sm*K1/(8*np.pi)*dv); Cp1=R(sm*K0/(8*np.pi)*np.outer(z,z)*dv); cs,ss=np.cos(s*w),np.sin(s*w)
    B=np.array([np.exp(-(v-m)**2/(2*.18**2))*np.cos(kk*v+f) for m in (-.6,-.3,0.,.3) for kk in (0.,4.) for f in (0.,1.5)]).T
    B=B[:,np.linalg.norm(B,axis=0)>1e-9]; B=B/np.linalg.norm(B,axis=0); T=O.T@B
    out=[]
    for name,(a,b) in pert.items():
        Xqq=I(c,S*w*q)*a-I(S/w,c*q)*b; Xqp=I(c,c*p)*a+I(S/w,S/w*p)*b; Xpq=-I(w*S,S*w*q)*a-I(c,c*q)*b; Xpp=-I(w*S,c*p)*a+I(c,S/w*p)*b
        Aq,Ap,Am=Xqq+Xqq.T,Xpp+Xpp.T,Xqp+Xpq.T
        if name=='k':
            c_,s1,s2=cs[:,None],(ss/w)[:,None],(ss*w)[:,None]
            Aq=Aq+c_*Cq1*c_.T+s1*Cp1*s1.T-Cq1; Ap=Ap+s2*Cq1*s2.T+c_*Cp1*c_.T-Cp1; Am=Am-c_*Cq1*s2.T+s1*Cp1*c_.T
        out.append(np.concatenate([(T.T@Aq@T).ravel(),(T.T@Ap@T).ravel(),np.sqrt(2)*(T.T@Am@T).ravel()]))
    M=np.array(out); return M@M.T
def f(G,a,kpp,P,trk):
    x=np.array([a,-2*kpp,trk/2+P]); return x@G@x
grids=((-6,200),(-10,290),(-18,470)); Gs=[gram(n,v0=v0) for v0,n in grids]
conf=[f(G,-.5,-1,1,-2) for G in Gs]; mini=[f(G,-.5,-1,0,-2) for G in Gs]; flat=[f(G,1,0,0,0) for G in Gs]
fm=lambda x:' '.join('%.2e'%y for y in x)
print('cut-off log z >             :',[g[0] for g in grids])
print('ball, P = 1 (conformal)     :',fm(conf)); print('ball, P = 0 (minimal)       :',fm(mini)); print('flat edge, a = 1, P = 0     :',fm(flat))
check('ball with the conformal term: the response tends to 0 with the cut-off',conf[0]>2*conf[1]>4*conf[2] and conf[2]<1e-3)
check('ball with the minimal tensor: the response stays (control)',min(mini)>1)
check('flat edge with a second-order term in the lapse: the response stays',min(flat)>.3)
th=np.linspace(0,np.pi/2,41); cyl=[]; sph=[]     # edge curved in one direction only, k = diag(-1,0): mean over directions p, minimum over a and P
for G in Gs[1:]:
    cyl.append(min(np.mean([f(G,a,-np.cos(x)**2,P,-1) for x in th]) for a in np.linspace(-.6,.2,33) for P in np.linspace(-.5,1.5,41)))
    sph.append(min(f(G,a,-1,P,-2) for a in np.linspace(-1,0,41) for P in np.linspace(0,2,41)))
print('k = diag(-1,0) , min over a,P:',fm(cyl)); print('k = diag(-1,-1), min over a,P:',fm(sph))
check('an edge that is not umbilic: no choice of a and P removes the response',min(cyl)>1e-2)
check('the round edge: some a and P remove it (control)',sph[1]<sph[0] and sph[1]<1e-3)
print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); raise SystemExit(1 if failed else 0)
