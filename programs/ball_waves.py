# NUMERICAL (floating point). Unit ball of 4-dimensional Minkowski space, massless field, partial wave l.
# Reference state: Minkowski vacuum = thermal state (beta = 2 pi) of the conformal flow, N0 = (1-r^2)/2, u = 2 artanh r, chi = N0 phi.
# Flow tested: generated on t = 0 by  H = int N (pi^2 + |D phi|^2)/2 + (1/2) P phi^2,  N = N0 (1 + a (1-r)).
# h_l = Tr (C^-1 (C_s - C))^2 : squared Hilbert-Schmidt norm of the change of the covariance after the flow parameter s.
# The flow extends to the von Neumann algebra only if sum (2l+1) h_l is finite. The edge theorem says: l^2 h_l does not tend to 0
# unless a = 0 and P = 1 at the edge. With a = 0 and P = 1 this is the conformal flow and h_l = 0.
import numpy as np
failed=0
def check(name,good):
    global failed
    failed+=not good; print(('ok      ' if good else 'FAILED  ')+name,flush=True)
def run(l,mode,a=0.,s=0.6,n=420,U=None,m2=0.,P=0.):
    U=U or np.log(l+2.)+9.; du=U/n; u=(np.arange(n)+.5)*du           # Dirichlet at u=0 and u=U
    r=np.tanh(u/2); N0=1/(1+np.cosh(u))                              # (1-r^2)/2 = 1/(1+cosh u)
    ue=np.arange(n+1)*du                                             # edges
    re=np.tanh(ue/2); Ne=1/(1+np.cosh(ue))
    G=np.zeros((n+1,n)); i=np.arange(n)
    G[i,i]+=1/du; G[i+1,i]-=1/du
    L0=G.T@G+np.diag(l*(l+1)*(N0/r)**2)                              # -d^2/du^2 + l(l+1)/sinh^2 u
    w,O=np.linalg.eigh(L0); w=np.sqrt(np.maximum(w,1e-14)); th=1/np.tanh(np.pi*w)
    Cq=(O*(.5/w*th))@O.T; Cp=(O*(.5*w*th))@O.T
    # generator H = 1/2 p^T A p + 1/2 q^T B q
    if mode=='min':
        nu=1+a*(1-r); nue=1+a*(1-re)
        # nu*[p^2 + (psi_u - N0 psi/r)^2 + l(l+1)(N0/r)^2 psi^2]; expand: nu psi_u^2 + psi^2*( (nu N0/r)_u + nu (N0/r)^2 )
        f=lambda x:(1+a*(1-np.tanh(x/2)))/np.sinh(x)                 # nu N0/r = nu/sinh u
        e=1e-4; df=(f(u+e)-f(u-e))/(2*e)
        A=np.diag(nu); B=G.T@(nue[:,None]*G)+np.diag(df+nu/np.sinh(u)**2+nu*l*(l+1)*(N0/r)**2+nu*m2*N0**2+P*N0)
    else:                                                            # conformal flow + mass term (control), m2*N0^2
        A=np.eye(n); B=L0+np.diag(m2*N0**2)
    # flow: q' = A p, p' = -B q ; symmetrise with A^(1/2)
    sa=np.sqrt(np.diag(A)); K=(sa[:,None]*B)*sa; k,V=np.linalg.eigh((K+K.T)/2); k=np.sqrt(np.maximum(k,1e-14))
    c=(V*np.cos(s*k))@V.T; S=(V*(np.sin(s*k)/k))@V.T; D=(V*(-np.sin(s*k)*k))@V.T
    M=np.block([[sa[:,None]*c/sa, sa[:,None]*S*sa],[D/sa[:,None]/sa, c/sa[:,None]*sa]])
    Ci=np.block([[np.linalg.inv(Cq),0*Cq],[0*Cq,np.linalg.inv(Cp)]]); C=np.block([[Cq,0*Cq],[0*Cq,Cp]])
    X=Ci@(M@C@M.T-C); return np.sum(X*X.T)
ls=[4,8,16,32,64,128,256]; out={}
for name,kw in [('minimal, a=0',dict(mode='min')),('minimal, a=0.5',dict(mode='min',a=.5)),('minimal, a=1.5',dict(mode='min',a=1.5)),('minimal, a=-0.5',dict(mode='min',a=-.5)),
                ('a=0.5, P=1',dict(mode='min',a=.5,P=1.)),('a=0, P=1 (conformal)',dict(mode='min',P=1.)),('conformal, mass 1',dict(mode='conf',m2=1.)),('conformal, no change',dict(mode='conf'))]:
    out[name]=[run(l,**kw)*l*l for l in ls]; print('%-22s'%name,'l^2 h_l :',' '.join('%9.2e'%x for x in out[name]),flush=True)
m=out['minimal, a=0']; dif=np.diff(m)
check('minimal tensor: l^2 h_l increases and levels off near 0.49',all(dif>0) and all(np.diff(dif)[1:]<0) and .47<m[-1]<.50)
check('minimal tensor, other lapses: l^2 h_l does not tend to 0',all(out[k][-1]>.06 and out[k][-1]>.95*out[k][-2] for k in ('minimal, a=0.5','minimal, a=1.5','minimal, a=-0.5')))
check('conformal term with a wrong lapse: l^2 h_l does not tend to 0',out['a=0.5, P=1'][-1]>.95*out['a=0.5, P=1'][-2]>1e-2)
check('control: with a = 0 and P = 1 the change is small',max(out['a=0, P=1 (conformal)'])<1e-2)
c=out['conformal, mass 1']; check('control: conformal tensor and a mass: l^2 h_l tends to 0',all(np.diff(c)<0) and c[-1]<.6*c[-2]<.6*.6*c[-3]*1.2)
check('control: no change of the flow gives 0',max(out['conformal, no change'])<1e-15)
g=[run(64,'min',n=n)*64**2 for n in (300,420,600)]; print('grid test, l = 64: ',' '.join('%.4e'%x for x in g)); check('the grid does not matter',max(g)/min(g)<1.01)
print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); raise SystemExit(1 if failed else 0)
