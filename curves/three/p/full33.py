"""Own code: full equations (from the ten-dimensional system, tensors) and the full Hessian on all 33 left-invariant O4-even scalars (16 metric, dilaton, B_4i, C_4, C_4ij). frame labels 1..6 -> 0..5, E=4 -> 3."""
import numpy as np
from itertools import combinations,permutations
def psign(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def form(k,comp):
    A=np.zeros((6,)*k)
    for I,v in comp.items():
        for p in permutations(range(k)): A[tuple(I[i]-1 for i in p)]=psign(p)*v
    return A
def wedge(A,B):
    p,q=A.ndim,B.ndim; R=np.zeros((6,)*(p+q)); T=np.multiply.outer(A,B)
    for S in combinations(range(p+q),p):
        r=[i for i in range(p+q) if i not in S]; sg=psign(list(S)+r); R+=sg*np.transpose(T,np.argsort(list(S)+r))
    return R
def dform(f,A):
    """d on left-invariant forms, de^a=-1/2 f^a_bc e^bc : (dA)=sum_a (de^a) ^ i_a A"""
    k=A.ndim; R=np.zeros((6,)*(k+1))
    if k==0: return R
    for a in range(6):
        if A[a].any(): R+=wedge(-f[a],A[a] if k>1 else np.array(A[a]))
    return R
def tens(D):
    a,al,b,z,c,h,w,l,tau,u,g,p,q=[D[k] for k in 'a al b z c h w l tau u g p q'.split()]
    f=np.zeros((6,6,6))
    def F(x,y,k,v): f[x-1,y-1,k-1]=v; f[x-1,k-1,y-1]=-v
    F(1,4,5,a);F(4,1,5,al);F(4,2,5,b[0]);F(4,3,5,b[1]);F(4,5,6,-b[2])
    H=form(3,{(1,2,5):z[0],(1,3,5):z[1],(1,5,6):-z[2],(3,5,6):-c[0],(2,5,6):c[1],(2,3,5):c[2],(2,3,6):h})
    F2=form(2,{(1,5):w,(2,5):l[0],(3,5):l[1],(5,6):-l[2],(1,6):tau,(3,6):u[0],(2,6):-u[1],(2,3):u[2]})
    F4=form(4,{(2,3,4,6):g,(1,3,4,6):-p[0],(1,2,4,6):p[1],(1,2,3,4):p[2],(1,2,4,5):q[0],(1,3,4,5):q[1]}); return f,H,F2,F4
nsq=lambda A:(A**2).sum()/np.math.factorial(A.ndim) if hasattr(np,'math') else (A**2).sum()/[1,1,2,6,24,120,720][A.ndim]
def ricci(f):
    # orthonormal unimodular: R_ab = -1/2 f^c_{da} f^d_{cb} -1/2 f^c_{da} f^c_{db} + 1/4 f^a_{cd} f^b_{cd}
    return -.5*np.einsum('cda,dcb->ab',f,f)-.5*np.einsum('cda,cdb->ab',f,f)+.25*np.einsum('acd,bcd->ab',f,f)
def residuals(D):
    f,H,F2,F4=tens(D); t4,T=D['t4'],D['T']; r={}
    r['jacobi']=abs(sum(np.einsum('eax,xbc->eabc',f,f).transpose((0,)+p) for p in ((1,2,3,),(2,3,1),(3,1,2)))).max()
    r['unimod']=abs(np.einsum('aab->b',f)).max(); r['dH']=abs(dform(f,H)).max()
    dF2=dform(f,F2); s=np.sign(dF2[3,4,5]); src=form(3,{(4,5,6):s*T}); r['dF2']=abs(dF2-src).max()
    X=dform(f,F4)-wedge(H,F2); s4=np.sign(X[0,1,2,4,5]); r['dF4']=abs(X-form(5,{(1,2,3,5,6):s4*t4})).max(); r['signs']=(s,s4)
    r['4L']=abs(4-(t4-T-nsq(F2)-nsq(F4))); r['dil']=abs(t4-3*T+2*nsq(H)-3*nsq(F2)-nsq(F4))
    E=ricci(f)-.25*np.einsum('acd,bcd->ab',H,H)-.5*np.einsum('ac,bc->ab',F2,F2)-np.einsum('acde,bcde->ab',F4,F4)/12-.5*t4*np.diag([0,0,0,1.,0,0])+.5*T*np.diag([1.,1,1,0,0,0])+.25*(t4-T+nsq(F2)+nsq(F4))*np.eye(6); r['Ein']=abs(E).max()
    # flux equations: <dB,H>+<B^F2,F4>=0 for all B ; <dC1,F2>-<H^C1,F4>=0 ; <dC3,F4>=0
    ip=lambda A,B:(A*B).sum()/[1,1,2,6,24,120,720][A.ndim]; m=0
    for I in combinations(range(1,7),2): B=form(2,{I:1.}); m=max(m,abs(ip(dform(f,B),H)+ip(wedge(B,F2),F4)))
    r['Heq']=m; m=0
    for i in range(1,7): C=form(1,{(i,):1.}); m=max(m,abs(ip(dform(f,C),F2)-ip(wedge(H,C),F4)))
    r['F2eq']=m; m=0
    for I in combinations(range(1,7),3): C=form(3,{I:1.}); m=max(m,abs(ip(dform(f,C),F4)))
    r['F4eq']=m; return r
def act(h,A,up=False):
    """derivative of a form under e_a -> exp(-h) : lower indices get -h, upper (first) index +h"""
    R=np.zeros_like(A)
    for ax in range(A.ndim): R+=(1 if (up and ax==0) else -1)*np.moveaxis(np.tensordot(h,A,(1,ax)),0,ax)
    return R
def fields():
    L=[('d',1,np.sqrt(.5))]; odd=[1,2,3,5,6]
    for i in range(1,7): h=np.zeros((6,6)); h[i-1,i-1]=1; L.append(('h%d%d'%(i,i),h,1.))
    for i,j in combinations(odd,2): h=np.zeros((6,6)); h[i-1,j-1]=h[j-1,i-1]=1; L.append(('h%d%d'%(i,j),h,np.sqrt(.5)))
    for i in odd: L.append(('B4%d'%i,form(2,{(4,i):1.}),np.sqrt(2)))
    L.append(('C4',form(1,{(4,):1.}),np.sqrt(2)))
    for i,j in combinations(odd,2): L.append(('C4%d%d'%(i,j),form(3,{(4,i,j):1.}),np.sqrt(2)))
    return L
def hess33(D):
    """returns gradient and mass matrix in the normalised basis; quadratic form through first-order amplitudes and second-order terms, polarised exactly"""
    f,H,F2,F4=tens(D); t4,T=D['t4'],D['T']; L=fields(); N=len(L); Z2,Z1,Z3=np.zeros((6,6)),np.zeros(6),np.zeros((6,6,6))
    fac=[1,1,2,6,24]; ip=lambda A,B:(A*B).sum()/fac[A.ndim]
    def R0(f,g): return .25*(f*g).sum()+.5*np.einsum('abc,bac->',f,g)       # -R as bilinear form (unimodular)
    def dirn(i,x):
        nme,X,s=L[i]; X=np.asarray(X)*s*x if nme!='d' else X*s*x; o=dict(d=0.,h=Z2,B=Z2,C1=Z1,C3=Z3)
        if nme=='d': o['d']=X
        elif nme[0]=='h': o['h']=X
        elif nme[0]=='B': o['B']=X
        elif nme=='C4': o['C1']=X
        else: o['C3']=X
        return o
    def second(o):
        d,h,B,C1,C3=o['d'],o['h'],o['B'],o['C1'],o['C3']; tr=np.trace(h)
        H1=dform(f,B); F21=dform(f,C1); F41=dform(f,C3)-wedge(H,C1)+wedge(B,F2); F42=wedge(B,F21)+0*F4        # H_t=H+t dB, F2_t=F2+t dC1, F4_t=F4+t F41+t^2 F42
        def jet(A0,A1,A2,lam,up=False):           # amplitude exp(t(lam+act h)) (A0+tA1+t^2A2)
            G=lambda A:lam*A+act(h,A,up); g0=G(A0); return A0,A1+g0,A2+G(A1)+.5*G(g0)
        def sq(J,ip): return 2*ip(J[0],J[1]),2*(2*ip(J[0],J[2])+ip(J[1],J[1]))      # first and second derivative
        g=0.;q=0.
        for J,w,p in ((jet(f,0*f,0*f,d,True),.5,R0),(jet(H,H1,0*H,d),.25,ip),(jet(F2,F21,0*F2,2*d+tr/2),.25,ip),(jet(F4,F41,F42,2*d+tr/2),.25,ip)):
            x,y=sq(J,p); g+=w*x; q+=w*y
        e=3*d-tr/2+h[3,3]; g-=.5*t4*e; q-=.5*t4*e*e
        hp=h[:3,:3]; perp=h[:3,3:]; e=3*d-tr/2+np.trace(hp); g+=.5*T*e; q+=.5*T*(e*e+2*(perp**2).sum()); return g,q
    def comb(i,j,x,y):
        a,b=dirn(i,x),dirn(j,y); return {k:a[k]+b[k] for k in a}
    g=np.zeros(N); M=np.zeros((N,N))
    for i in range(N): g[i],M[i,i]=second(dirn(i,1.))
    for i in range(N):
        for j in range(i): M[i,j]=M[j,i]=(second(comb(i,j,1.,1.))[1]-M[i,i]-M[j,j])/2
    return g,M,[x[0] for x in L]
