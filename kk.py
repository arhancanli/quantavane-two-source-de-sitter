# double precision exploration: mass operator M' = M0 + M2 + N^i T_i of 2011.06600 eq (6), Fock space of 7 oscillators
import numpy as np, itertools, sys
from math import factorial
from scipy.linalg import expm
P=[(i,j) for i in range(8) for j in range(i+1,8)]; ix={p:k for k,p in enumerate(P)}
def sl8(L):  # action of Lambda (t with (t)_I^J) on covectors w=(w_{IJ}, w^{IJ}): d w_{IJ}=L_I^K w_{KJ}+L_J^K w_{IK}; upper = -transpose
    A=np.zeros((28,28))
    for (i,j),r in ix.items():
        for k in range(8):
            for (a,b,co) in ((k,j,L[i,k]),(i,k,L[j,k])):
                if co and a!=b: A[r,ix[(min(a,b),max(a,b))]]+= co if a<b else -co
    Z=np.zeros((28,28)); return np.block([[A,Z],[Z,-A.T]])
def perm_sign(p):
    s=1;p=list(p)
    for i in range(len(p)):
        for j in range(i+1,len(p)):
            if p[i]>p[j]: s=-s
    return s
def four(q,co=1.0,up=1,lo=1):  # Sigma_{q}: block lower->upper and its dual
    A=np.zeros((28,28));B=np.zeros((28,28)); r=[k for k in range(8) if k not in q]
    for a in itertools.combinations(range(4),2):
        b=[k for k in range(4) if k not in a]
        A[ix[tuple(sorted((q[a[0]],q[a[1]])))],ix[tuple(sorted((q[b[0]],q[b[1]])))]]+=perm_sign(a+tuple(b))*(1 if q[a[0]]<q[a[1]] else -1)*(1 if q[b[0]]<q[b[1]] else -1)
    e=perm_sign(tuple(q)+tuple(r))
    for a in itertools.combinations(range(4),2):
        b=[k for k in range(4) if k not in a]
        B[ix[(r[a[0]],r[a[1]])],ix[(r[b[0]],r[b[1]])]]+=e*perm_sign(a+tuple(b))
    Z=np.zeros((28,28)); return co*np.block([[Z,lo*A],[up*B,Z]])
def Xtensor(c):
    X=np.zeros((56,56,56)); d=lambda a,b:1.0*(a==b)
    def asym(f,*sl): pass
    for (a,b),m in ix.items():
        if b<7:
            for (cc,dd),n in ix.items():
                if dd<7:
                    for (e,f),p in ix.items():
                        if f<7:
                            v=0
                            for (a1,b1,s1) in ((a,b,1),(b,a,-1)):
                                for (c1,d1,s2) in ((cc,dd,1),(dd,cc,-1)):
                                    for (e1,f1,s3) in ((e,f,1),(f,e,-1)): v+=s1*s2*s3*d(e1,a1)*d(b1,c1)*d(f1,d1)/8
                            X[m,n,p]+=-8*v; X[m,28+p,28+n]-=-8*v
                else:
                    for q in range(7):
                        v=(d(q,a)*d(b,cc)-d(q,b)*d(a,cc))/2; k=ix[(q,7)]
                        X[m,n,k]+=-2*v; X[m,28+k,28+n]-=-2*v
        else:
            for (e,f),n in ix.items():
                if f<7:
                    for q in range(7):
                        k=ix[(q,7)]
                        v=(d(a,e)*d(q,f)-d(a,f)*d(q,e))/2
                        X[m,n,k]+=-2*v; X[m,28+k,28+n]-=-2*v
                        X[28+m,n,k]+=2*c*v; X[28+m,28+k,28+n]-=2*c*v
    return X
Om=np.block([[np.zeros((28,28)),np.eye(28)],[-np.eye(28),np.zeros((28,28))]])
# rows 5 and 7 of eqs (22), (23) of 2011.06600 are exchanged here: with the printed order the seven cubic terms of W do not match the seven directions of SO(7)
ci=np.array([[-1,-1,-1,1,1,1,1,-1],[-1,1,1,-1,-1,1,1,-1],[-1,1,1,1,1,-1,-1,-1],[1,-1,1,1,-1,1,-1,-1],[1,1,-1,-1,1,1,-1,-1],[1,1,-1,1,-1,-1,1,-1],[1,-1,1,-1,1,-1,1,-1]],float)
qs=[(1,2,3,8),(1,4,5,8),(1,6,7,8),(2,5,7,8),(4,7,3,8),(6,3,5,8),(8,2,4,6)]
ci=ci[[0,1,2,3,6,5,4]]; qs=[qs[i] for i in (0,1,2,3,6,5,4)]
VAC={'G2':[(-2**(-4/3),3**.5*2**(-4/3))]*7,
'a':[(-.2698,.7329)]*3+[(.4915,.6618)]*4,'b':[(-.4547,.8376)]*3+[(.3348,.6012)]*4,
'c':[(-.4123,.6512)]*3+[(-.0678,1.1466)]+[(-.4123,.6512)]*3,
'd':[(-.5061,.7328),(-.3520,.6240),(-.3520,.6240),(-.2732,.9609),(-.5061,.7328),(-.3520,.6240),(-.3520,.6240)],
'e':[(-.4869,.7937),(-.3382,.6059),(-.3382,.6059),(-.3736,.9082),(-.4869,.7937),(-.3382,.6059),(-.3382,.6059)],
'f':[(-.5065,.7285),(-.3663,.6256),(-.3403,.6259),(-.2671,.9623),(-.5065,.7285),(-.3663,.6256),(-.3403,.6259)]}   # Table I uses the labels of (22), (23): entries 5 and 7 exchanged here to match W of (13)
VAC['so7']=[(0.,5**(-1/6))]*7      # control: SO(7) point, known mass^2 L^2 = -12/5 < -9/4 at level 0; every certificate must fail there
L2T=dict(a=.512522,b=.511579,c=.510363,d=.511595,e=.511536,f=.511594,G2=2**(-10/3)*3**1.5)
def W(z,c=1): return 2*(z[0]*z[1]*z[2]+z[0]*z[5]*z[6]+z[1]*z[4]*z[6]+z[2]*z[4]*z[5]+(z[0]*z[4]+z[1]*z[5]+z[2]*z[6])*z[3]+c)
def dW(z):
    a,b,d,e,f,g,h=z
    return 2*np.array([b*d+g*h+f*e,a*d+f*h+g*e,a*b+f*g+h*e,a*f+b*g+d*h,b*h+d*g+a*e,a*h+d*f+b*e,a*g+b*f+d*e])
def VN1(z,c=1):
    y=z.imag; K=1/np.prod(2*y); w=W(z,c); D=dW(z)*(2j*y)-w*1.0  # (z-zb)D_iW = (z-zb)W_i - W
    return K*((abs(D)**2).sum()-3*abs(w)**2)
def newton(z):
    f=lambda r: VN1(r[:7]+1j*r[7:])
    F=lambda z: dW(z)
    r=np.r_[z.real,z.imag]
    def grad(r,h=1e-20): return None
    # gradient by exact formula through complex finite difference in extended precision
    import mpmath as mp
    return r
def S_of(z,sg):
    A=sum(z[i].real*sg[i]*four([k-1 for k in qs[i]]) for i in range(7)); H=sum(np.log(z[i].imag)*sl8(np.diag(ci[i])) for i in range(7))
    return A,H
def Vpot(X,S):
    Si=np.linalg.inv(S); Y=np.einsum('am,mnp->anp',Si,X); Y=np.einsum('bn,anp,pc->abc',Si,Y,S,optimize=True)
    return (np.sum(Y*Y)+7*np.einsum('abc,acb->',Y,Y))/672,Y
if __name__=='__main__':
    c=1.0; X=Xtensor(c)
    sym=np.einsum('mnp,pq->mnq',X,Om); t=sum(sym.transpose(p) for p in itertools.permutations(range(3)))
    print('linear constraint',abs(t).max(),abs(np.einsum('mnm->n',X)).max())
    q=np.einsum('mnp,kpq->mknq',X,X,optimize=True); q=q-q.transpose(1,0,2,3)+np.einsum('mkp,pnq->mknq',X,X,optimize=True); q2=np.einsum('mnp,kpq->mknq',X,X,optimize=True); q2=q2-q2.transpose(1,0,2,3)-np.einsum('mkp,pnq->mknq',X,X,optimize=True)
    print('quadratic constraint (either sign)',abs(q).max(),abs(q2).max())
    # e_i: check that it is in e7 (compare closure on symplectic form) and [h,e]
    for up,lo in ((1,1),(1,-1)):
        E=[four([k-1 for k in qs[i]],1,up,lo) for i in range(7)]; H=[sl8(np.diag(ci[i])) for i in range(7)]
        print(up,lo,'sympl',max(abs(e@Om+Om@e.T).max() for e in E),'[h,e]/e',[np.round(np.sum((H[i]@E[i]-E[i]@H[i])*E[i])/np.sum(E[i]**2),3) for i in range(7)],'comm',max(abs(E[i]@E[j]-E[j]@E[i]).max() for i in range(7) for j in range(7)),'nil',abs(E[0]@E[0]).max())
    rng=np.random.default_rng(1); z=rng.normal(size=7)+1j*np.exp(rng.normal(size=7)*.3)
    E=[four([k-1 for k in qs[i]]) for i in range(7)]; H=[sl8(np.diag(ci[i])) for i in range(7)]
    for s2 in (.25,-.25,.5,-.5):
        best=[]
        for sg in itertools.product((1,-1),repeat=7):
            S=expm(sum(z[i].real*sg[i]*E[i] for i in range(7)))@expm(s2*sum(np.log(z[i].imag)*H[i] for i in range(7)))
            v,_=Vpot(X,S); best.append((abs(v/VN1(z)*1-round(v/VN1(z)*64)/64),v/VN1(z),sg))
            
        r=np.array([b[1] for b in best]); vals=[(b[1],b[2]) for b in best if min(abs(b[1]-k) for k in (1,.5,.25,2,.125,4,8,1/16))<1e-9]
        print(s2,'matches',vals[:4],'range',r.min(),r.max())
