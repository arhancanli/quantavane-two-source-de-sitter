# second program (floating point): the same two formulas from V = |Z|^2 - 3|A1|^2 with the projector on the 36, at random points; then the full 42 x 42 mass matrix at the su(3,1) de Sitter point
import numpy as np, itertools, time; t0=time.time()
from e6 import E6,A1proj,act,d,ia,ib,inv
e=E6(); Pi=A1proj(e); tri=[(0,1,2),(0,3,4),(1,3,5),(2,4,5)]
def gen(T):
    Tc=tuple(i for i in range(6) if i not in T)
    for sg in (1,-1):
        t=np.zeros((27,27)); h=np.zeros(27)
        for S,al,s0,w in ((T,0,1,1),(Tc,1,sg,-1)):
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                i,j=S[a],S[b]; s=s0
                if i>j: i,j=j,i; s=-s
                m,n=ia[i,j],ib(S[c],al); t[m,n]=t[n,m]=s; h[m]=w; h[n]=-w
        if inv(t)<1e-12: return t,np.diag(h)@t
ts,ks=zip(*[gen(T) for T in tri]); P=lambda r,s:ts[r]@ts[r]@ts[s]@ts[s]; R=lambda r,s,g:(ks[r]+g*ks[s])@P(r,s)
ZA=[ks[0]@P(0,i) for i in (1,2,3)]; ZB=[R(0,1,1)-R(2,3,-1),R(0,2,1)-R(1,3,-1),R(0,3,-1)-R(1,2,1)]
def mv(x,Z):
    E=np.eye(27)
    for a,t in zip(x,ts): E=E@(np.eye(27)+np.sinh(a)*t+(np.cosh(a)-1)*t@t)
    return E@Z@E.T
V=lambda Z:(Z**2).sum()-3*((Z.ravel()@Pi.T)**2).sum()
tr3=((0,1,2),(1,0,2),(2,0,1))
FA=lambda y,c:4*sum(y[i]**2*(c[i+1]**2-1) for i in range(3))-8*sum(y[i]*y[j]*c[i+1]*c[j+1] for i,j in ((0,1),(0,2),(1,2)))
FB=lambda z,c:4*sum(a*a-1 for a in c)*sum(a*a for a in z)+16*sum((c[0]*c[k+1]-c[l+1]*c[m+1])*z[l]*z[m] for k,l,m in tr3)
rng=np.random.default_rng(7); er=[0,0]
for _ in range(40):
    x=rng.normal(size=4)*.6; y=rng.normal(size=3); c=np.cosh(2*x)
    for n,(Zs,F) in enumerate(((ZA,FA),(ZB,FB))): v=V(mv(x,sum(a*b for a,b in zip(y,Zs)))); er[n]=max(er[n],abs(v-F(y,c))/(1+abs(v)))
print('random points, largest relative error: A %.1e  B %.1e'%tuple(er))
G=[np.eye(27)-2*t@t for t in ts]      # exp(pi k_r) = 1 - 2 t_r^2, the generators of Gamma
fix=lambda L:len(L)-np.linalg.matrix_rank(np.concatenate([(g@L@g.T-L).reshape(len(L),729) for g in G],1),1e-9)
print('Gamma leaves both families invariant:',max(abs(g@z@g.T-z).max() for g in G for z in ZA+ZB)<1e-12,'| scalars (of 42) and compact generators (of 36) fixed by Gamma:',fix(e.P),fix(e.K))
a=np.arccosh(2)/2; Z=mv((0,a,a,a),sum(ZB)); v,g,H=e.hess(Z); vV=V(Z); scale=vV/v; H=H*scale; w=np.linalg.eigvalsh(H)/vV*36
print('de Sitter point z=(1,1,1), cosh 2x=(1,2,2,2): V %.6f, gradient in the 42 %.1e, m^2 L^2:'%(vV,abs(g*scale).max()),[(float(q),int((abs(w-q)<1e-3).sum())) for q in sorted(set(np.round(w,3)))])
t=sum(ts[1:])/np.sqrt(36); q=np.einsum('aij,ij->a',e.P,t); print('mass along the curve: m^2 L^2 = %.4f'%(q@H@q/(q@q)/vV*36)); A=((Z.ravel()@Pi.T)@Pi).reshape(27,27); T=np.einsum('aij,ij->a',e.P,Z@A+A@Z); print('overlap of the curve with grad |A1|^2: %.6f'%(abs(q@T)/np.sqrt((q@q)*(T@T))),'%.2f s'%(time.time()-t0))
