# The table of the paper: rho_* = -c_0/2 + (1/2 pi) int_0^oo tr C_-(E) dE, in units 1/(1440 pi^2) (scalar) and 1/(720 pi^2) (electromagnetic field).
# Bounds for the integral, F(E) = tr C_-(E), step h, L = max |C''|_1 on the cell (trace norm):
#   lower: C -> tr C_- is a maximum of the linear maps -tr(QC), 0<=Q<=1, so int_cell F >= h F(midpoint) - h^3 L/24.
#   upper: it is convex, and C differs from its chord by (E-a)(b-E) L/2, so int_cell F <= h (F(a)+F(b))/2 + h^3 L/12.
# Cells on which C(E) > 0 is certain (smallest eigenvalue at the midpoint against the slope) give 0. C(E) > 0 beyond Emax is checked with norms. The bounds hold for exact arithmetic; rounding errors (double precision) are not enclosed.
import numpy as np, math, sys
ETA=np.diag([1.,-1,-1,-1]); PAIRS=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; P2=2*math.pi
def Kmat(k,t,u): return np.array([[0,k,0,0],[k,0,t,0],[0,-t,0,u],[0,0,-u,0]],float)
def laurent(K,maxwell=False,r=0.6,n=48):
    """coefficients of s^-4 ... s^0 of w(s) from its values on a circle (exact exponentials, fast Fourier transform)"""
    s=r*np.exp(2j*np.pi*np.arange(n)/n); A=np.zeros((5,5)); A[:4,:4]=K; A[4,0]=1
    M=np.broadcast_to(np.eye(5,dtype=complex),(n,5,5)).copy(); T=M.copy()
    for j in range(1,40): T=T@A*(s/j)[:,None,None]; M=M+T
    e=M[:,:4,:4]; z=M[:,4,:4]; z2=np.einsum('ni,ij,nj->n',z,ETA,z)
    H=(-2*e@ETA/z2[:,None,None]**2+8*np.einsum('ni,nj->nij',np.einsum('nij,nj->ni',e@ETA,z),z@ETA)/z2[:,None,None]**3)/(4*np.pi**2)
    if maxwell:
        G=e@ETA; W=np.zeros((n,6,6),complex)
        for i,(a,b) in enumerate(PAIRS):
            for j,(c,d) in enumerate(PAIRS): W[:,i,j]=-(G[:,b,d]*H[:,a,c]-G[:,b,c]*H[:,a,d]-G[:,a,d]*H[:,b,c]+G[:,a,c]*H[:,b,d])
        H=W
    f=np.fft.fft(H,axis=0)/n
    return [(f[(m-4)%n]*r**(4-m)).real for m in range(5)]
def coeff(w,drop=False):   # C(E) = sum_p B[p] E^p
    B=[P2*w[4-k]*(1j**k)/math.factorial(k-1) for k in (1,2,3,4)]
    if drop: B[0]=0*B[0]
    return B
def symbol(B,E): E=np.asarray(E,float)[:,None,None]; return ((B[3]*E+B[2])*E+B[1])*E+B[0]
def neg(B,E): return -np.minimum(np.linalg.eigvalsh(symbol(B,E)),0).sum(1)
nrm=lambda A,p: np.linalg.norm(A,p) if p==2 else np.linalg.svd(A,compute_uv=False).sum()
def enclosure(w,N=20000,drop=False):
    B=coeff(w,drop); low=np.linalg.eigvalsh(B[3])[0]; Em=1.
    while low*Em**3<=1.0001*(nrm(B[2],2)*Em**2+nrm(B[1],2)*Em+nrm(B[0],2)): Em*=1.05     # then C(E) > 0 for all E >= Em
    x=np.linspace(0,Em,2*N+1); ev=np.linalg.eigvalsh(symbol(B,x)); F=-np.minimum(ev,0).sum(1); h=Em/N; a=F[0::2]; m=F[1::2]; y=x[2::2]
    pos=ev[1::2,0]>h/2*(3*nrm(B[3],2)*y**2+2*nrm(B[2],2)*y+nrm(B[1],2))          # then C(E) > 0 on the whole cell and F = 0 there
    L=np.where(pos,0,6*nrm(B[3],1)*y+2*nrm(B[2],1))
    c0=-0.5*np.trace(w[4]); lo=(h*m-h**3*L/24).sum()/P2; up=(h*(a[:-1]+a[1:])/2+h**3*L/12).sum()/P2
    return c0+lo,c0+up
def tetrad_bound(w,om):   # long-time bound of the published inequality for a tetrad with constant angular velocity om relative to Frenet-Serret
    M=np.zeros((4,4)); M[1:,1:]=[[0,-om[2],om[1]],[om[2],0,-om[0]],[-om[1],om[0],0]]
    t=np.eye(4); s=0.
    for m in range(5): s+=np.trace(t@w[4-m])/math.factorial(m); t=t@M
    return -0.5*s
def optimum(w,start,scale):
    f=lambda v: tetrad_bound(w,v)*scale
    v=np.array(start,float); h=1e-3; I=np.eye(3)*h
    for _ in range(12):      # Newton iteration for the maximum (a polynomial of degree 4)
        g=np.array([(f(v+d)-f(v-d))/(2*h) for d in I]); H=np.array([[(f(v+a+b)-f(v+a-b)-f(v-a+b)+f(v-a-b))/(4*h*h) for a in I] for b in I])
        v=v-np.linalg.solve(H,g)
    return f(v),v,np.linalg.eigvalsh(H).max()<0
def closed(k,t,u,E,sign):
    R=np.array([[0,t,0],[-t,0,u],[0,-u,0]],float); Z=np.array([[0,0,-1],[0,0,0],[1,0,0]],float); P=np.asarray(E)[:,None,None]*np.eye(3)-1j*R
    return (2/3*(P@P@P+k*k*P)+sign*1j*k*t/3*(P@Z+Z@P))/P2
def rindler(k,t,u):
    A=k*k-t*t-u*u; c2=(A+math.sqrt(A*A+4*(k*u)**2))/2
    if c2<1e-12: return None
    C2=(k*k+c2-A)/(2*c2-A); return -(14*C2+19)*c2**2/C2**2, -(44*C2-11)*c2**2/C2**2
if __name__=='__main__':
    ok=True; U=1440*math.pi**2; V=720*math.pi**2
    print('scalar field, units 1/(1440 pi^2)'); print('kappa tau ups |     rho_* lies in      | beta_* | best published bound | Fulling-Rindler vacuum')
    for k,t,u in [(1,.25,0),(1,.5,0),(1,.5,.5),(1,1,0),(1,1,1),(1,2,0)]:
        w=laurent(Kmat(k,t,u)); lo,up=(U*x for x in enclosure(w)); b,v,mx=optimum(w,(u,0,.9*t),U); fr=rindler(k,t,u); fr=fr and fr[0]
        fw=U*tetrad_bound(w,(u,0,t)); ok&=abs(fw+33*k**4+32*(k*t)**2)<1e-6 and mx and -33*k**4-32*(k*t)**2<b<-33*k**4-26*(k*t)**2
        ok&=up-lo<1e-3 and b<lo and (fr is None or up<fr)
        print('%4g %4g %4g | %.5f %.5f | %.4f | %.4f | %s'%(k,t,u,lo,up,-(lo+up+66*k**4)/2/(k*t)**2,b,'%.4f'%fr if fr else 'no boost part'))
    print('electromagnetic field, units 1/(720 pi^2)')
    for k,t,u in [(1,.25,0),(1,.5,0),(1,.5,.5),(1,1,0),(1,1,1),(1,2,0)]:
        w=laurent(Kmat(k,t,u),True); lo,up=(V*x for x in enclosure(w,N=12000)); r=t*t+u*u; fr=rindler(k,t,u); fr=fr and fr[1]
        e=np.array([.3,.9,1.7])*(k+t+u); d=np.sort(np.concatenate([np.linalg.eigvalsh(closed(k,t,u,e,x)) for x in (1,-1)],axis=1),axis=1)
        ok&=abs(d-np.linalg.eigvalsh(symbol(coeff(w),e))).max()<1e-9        # the 3 x 3 matrices D_+ and D_- of the paper have the same eigenvalues
        ok&=abs(-V*.5*np.trace(w[4])+33*k**4+32*(k*t)**2+60*(2*k*k+r)*r)<1e-6 and -33*k**4-32*(k*t)**2<lo and (fr is None or up<fr) and up-lo<4e-3
        print('%4g %4g %4g | %.5f %.5f | published %.4f | Fulling-Rindler %s'%(k,t,u,lo,up,-33*k**4-32*(k*t)**2,'%.4f'%fr if fr else 'no boost part'))
    print('tests: a straight line in a rotating tetrad must give 0, uniform acceleration in a rotating tetrad must give -33')
    for (k,t,u),val in (((0,1,0),0),((0,1,1),0),((1,0,1),-33)):
        lo,up=(U*x for x in enclosure(laurent(Kmat(k,t,u)))); ok&=lo-1e-9<=val<=up+1e-9; print(k,t,u,'%.5f %.5f'%(lo,up))
    print('test: the four values printed in X. Wang, doi:10.5281/zenodo.22885179, Table 1')
    for k,t,u,val in ((1,math.sqrt(2),0,-.00374376),(1,1,0,-.00305309),(1,.6,0,-.00259018),(1,.8,.4,-.00277971)):
        lo,up=enclosure(laurent(Kmat(k,t,u))); ok&=abs((lo+up)/2-val)<1.6e-8; print('%g %.4f %g  %.9f  printed %.8f'%(k,t,u,(lo+up)/2,val))
    lo,up=(U*x for x in enclosure(laurent(Kmat(1,0,1)),drop=True)); print('control, C without its constant term: %.5f %.5f (must miss -33)'%(lo,up)); ok&=not lo<=-33<=up
    print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
