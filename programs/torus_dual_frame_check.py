"""Section 14, the example with integers on the six-torus: second program, no code shared with torus_dual_frame_integers.py.  Reads torus_dual_frame_solution.txt (17 digits).
(1) all field equations of Section 2 with its own exterior algebra and Ricci tensor; (2) the periods by quadrature in the coordinates (y1,y2,y3,y4,x,y6) with the coframe of Section 4;
(3) the numbers of O4-planes and D6-branes from volumes; (4) T-duality along w by the Buscher rules on the 6x6 metric, S-duality, shortest loops; (5) the flux at the O-planes in the final frame.
Names in the data file: W_abc = F4_{4abc}; m=sqrt(-t6), and (m1,m2,m6) is the direction in <e1,e2,e6> transverse to the D6-branes; k_ij = component of k_i along e_j; ka = shift of the x-circle; b = -(period of B on P).
Units 2 pi l_s = 1."""
import numpy as np
from itertools import combinations,permutations
D={a:float(b) for a,b in (r.split() for r in open('torus_dual_frame_solution.txt'))}; al,nu,c=D['al'],D['nu'],D['c']; pi=np.pi
def integ(f,x,n=64):                                               # integral of f from 0 to x, Simpson
    if x==0: return 0.
    t=np.linspace(0,x,n+1); w=np.ones(n+1); w[1:-1:2]=4; w[2:-1:2]=2; return x/n/3*sum(a*f(s) for a,s in zip(w,t))
def par(p): return -1 if sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2 else 1
def form(d,q):
    t=np.zeros((6,)*q)
    for k,x in d.items():
        for p in permutations(range(q)): t[tuple(k[i]-1 for i in p)]=par(p)*x
    return t
H=form({tuple(map(int,k[1:])):x for k,x in D.items() if k[0]=='H'},3); F2=form({tuple(map(int,k[1:])):x for k,x in D.items() if k[0]=='F'},2)
d4={}
for k,x in D.items():
    if k[0]=='W': t=[4]+list(map(int,k[1:])); s=sorted(t); d4[tuple(s)]=par([s.index(i) for i in t])*x
F4=form(d4,4); br=np.zeros((6,6,6))     # br[b,c]=[e_b,e_c]
def B_(i,j,v): br[i-1,j-1]+=v; br[j-1,i-1]-=v
e=np.eye(6); B_(1,5,al*e[3]); B_(4,5,nu*e[0]+c*e[1]); n=np.array([D['m1'],D['m2'],0,0,0,D['m6']]); T=D['m']**2; n=n/np.linalg.norm(n); W=np.eye(6)-np.outer(n,n)-np.outer(e[3],e[3])-np.outer(e[4],e[4]); L=D['one']**2
def wedge(a,b):
    p,q=a.ndim,b.ndim; t=np.zeros((6,)*(p+q)); 
    for S in combinations(range(6),p+q):
        v=0.
        for I in combinations(range(p+q),p):
            J=[i for i in range(p+q) if i not in I]; v+=par(list(I)+J)*a[tuple(S[i] for i in I)]*b[tuple(S[j] for j in J)]
        if v:
            for P in permutations(range(p+q)): t[tuple(S[i] for i in P)]=par(P)*v
    return t
def d(a):
    q=a.ndim; t=np.zeros((6,)*(q+1))
    for S in combinations(range(6),q+1):
        v=0.
        for i in range(q+1):
            for j in range(i+1,q+1):
                R=[S[k] for k in range(q+1) if k not in (i,j)]; x=br[S[i],S[j]]; v+=(-1)**(i+j)*sum(x[m]*a[tuple([m]+R)] for m in range(6) if x[m])
        if v:
            for P in permutations(range(q+1)): t[tuple(S[i] for i in P)]=par(P)*v
    return t
from math import factorial as fa
ip=lambda a,b: (a*b).sum()/fa(a.ndim); ii=lambda a: np.tensordot(a,a,axes=(list(range(1,a.ndim)),)*2)/fa(a.ndim-1); X=lambda *i: form({i:1.},len(i))
dF2=d(F2); src4=d(F4)-wedge(H,F2); t4=src4[0,1,2,4,5]; t4=abs(t4); T6=wedge(wedge(X(4),X(5)),n)
R=[]; R.append(('tr1',4*L-(t4-T-ip(F2,F2)-ip(F4,F4)))); R.append(('tr2',t4-3*T+2*ip(H,H)-3*ip(F2,F2)-ip(F4,F4))); R.append(('dH',np.abs(d(H)).max())); R.append(('dF2',min(np.abs(dF2-s*T*T6).max() for s in (1,-1)))); R.append(('BI4',np.abs(src4).sum()/120-t4))
Ri=np.zeros((6,6)); ad=[np.array([br[i,j] for j in range(6)]).T for i in range(6)]
for i in range(6):
    for j in range(6): Ri[i,j]=-.5*(ad[i]*ad[j]).sum()-.5*np.trace(ad[i]@ad[j])+.25*sum((br[a,b]@e[i])*(br[a,b]@e[j]) for a in range(6) for b in range(6))
R.append(('Ein',np.abs(Ri-(.5*ii(H)+.5*ii(F2)+.5*ii(F4)+.5*(t4*np.outer(e[3],e[3])-T*W)-.25*(t4-T+ip(F2,F2)+ip(F4,F4))*np.eye(6))).max()))
R.append(('Heq',max(abs(ip(d(X(*I)),H)+ip(wedge(X(*I),F2),F4)) for I in combinations(range(1,7),2)))); R.append(('F2eq',max(abs(ip(d(X(i)),F2)-ip(wedge(H,X(i)),F4)) for i in range(1,7)))); R.append(('F4eq',max(abs(ip(d(X(*I)),F4)) for I in combinations(range(1,7),3))))
print('t4 %.9f T %.9f; largest residual of each group:'%(t4,T),' '.join('%s %.0e'%(a,abs(b)) for a,b in R))
om=np.sqrt(-al*nu); lam,g,l,l4=(np.exp(D[k]) for k in ('loglam','logg','logl','logl4')); vn=np.hypot(nu,c)
def cof(x):   # rows e^1..e^6 on dy1,dy2,dy3,dy4,dx,dy6
    C,S=np.cos(om*x),np.sin(om*x); E=np.zeros((6,6)); E[0,0]=C;E[0,3]=nu/om*S;E[3,0]=al/om*S;E[3,3]=C;E[1]=c/nu*E[0];E[1,0]-=c/nu;E[1,1]=1;E[2,2]=E[4,4]=E[5,5]=1; return E
per=2*pi/om; w=lam*l*np.array([nu/vn,c/vn,0,0,0,0]); y=lam*l4*e[3]; k=[lam*np.array([0,D['k%d2'%i],D['k%d3'%i],0,0,D['k%d6'%i]]) for i in (1,2,3)]; xx=np.array([0,lam*D['ka2'],lam*D['ka3'],0,per,lam*D['ka6']]); nx=64
def I(f,vs,x): 
    E=cof(x); t=f
    for v in vs: t=np.tensordot(E@v,t,axes=(0,0))
    return float(t)
def P(f,vs): return np.mean([I(f,vs,x) for x in np.arange(nx)*per/nx])
b=D['b']; fH=lam**-2; f2=1/(lam*g); f4=lam**-3/g; pr=((0,1),(0,2),(1,2)); m=lambda u_,v_: f2*P(F2,[u_,v_])
Z=dict(n1=fH*P(H,k),Q=0); Z.update({'h%d%d'%(i+1,j+1):fH*P(H,[xx,k[i],k[j]]) for i,j in pr}); Z.update({'m%d%d'%(i+1,j+1):m(k[i],k[j]) for i,j in pr}); Z.update({'phi%d'%(i+1):m(xx,k[i]) for i in (0,1)})
Z.update({'s%d%d'%(i+1,j+1):f4*P(F4,[w,y,k[i],k[j]])+b*m(k[i],k[j]) for i,j in pr}); Z.update({'psi%d'%(i+1):f4*P(F4,[w,y,xx,k[i]])+b*m(xx,k[i]) for i in (0,1)})
vol=abs(np.linalg.det(np.array([w,y,xx]+k)))/lam**6; Z['Q']=lam**2*t4*vol/(g*l4); a2=np.linalg.norm(np.cross(np.r_[w[:3]],np.r_[k[0][:3]])) ; G3=np.array([w,k[0],k[1]]); vD=np.sqrt(np.linalg.det(G3@G3.T))/lam**3; Z['N3']=lam**2*T*vol/(g*vD)
print('periods - integers, largest |difference| %.1e'%max(abs(Z[q]-D[q]) for q in Z),'|',' '.join('%s=%.7f'%(q,v) for q,v in Z.items()))
co=np.array(np.meshgrid(*[np.arange(-2,3)]*5)).reshape(5,-1).T; co=co[np.abs(co).sum(1)>0]; out=[]; xs=np.arange(48)*per/48
for x in xs:
    E=cof(x); V=np.array([w,y]+k+[xx]); G=(V@E.T)@(E@V.T)/lam**2; B=np.zeros((6,6)); B[0,1]=b; B[1,0]=-b
    for j in range(3): t=fH*integ(lambda s: I(H,[e[4],w,k[j]],s),x); B[0,2+j]=-t; B[2+j,0]=t
    G1=np.zeros((6,6)); r=range(1,6); G1[0,0]=1/G[0,0]; G1[0,1:]=B[0,1:]/G[0,0]; G1[1:,0]=G1[0,1:]; G1[1:,1:]=G[1:,1:]-(np.outer(G[0,1:],G[0,1:])-np.outer(B[0,1:],B[0,1:]))/G[0,0]; g1=g/np.sqrt(G[0,0])
    C0=f2*integ(lambda s: I(F2,[w,e[4]],s),x); tau=np.hypot(C0,1/g1); L=np.sqrt(tau*np.einsum('ia,ab,ib->i',co,G1[:5,:5],co)); sc=G1[2:5,2:5]-G1[2:5,:2]@np.linalg.solve(G1[:2,:2],G1[:2,2:5]); K3=np.sqrt(np.linalg.det(sc))*tau**1.5
    out.append([g1*tau**2,L.min(),np.sqrt(tau*G1[0,0]),np.sqrt(tau)/lam,K3,np.sqrt(np.linalg.det(G1))*tau**3])
out=np.array(out); [print('  final frame %-28s min %.5g max %.5g'%(q,out[:,i].min(),out[:,i].max())) for i,q in enumerate(('coupling','shortest loop (T^5, coeff<=2)','dual circle','Lambda^(-1/2)','V_K orthogonal to w,y4','volume of M'))]
hk=8/out[0,4]; print('H through the central torus at x->0+: half of 16 units / V_K = %.5g ; in units of Lambda^(1/2): squared %.1f = %.2f t4 ; l_s*|H| = %.2g'%(hk,(hk*out[0,3])**2,(hk*out[0,3])**2/t4,hk/(2*pi)))
ok1=max(abs(v) for _,v in R)<1e-11; ok2=max(abs(Z[q]-D[q]) for q in Z)<1e-6; ratio=(hk*out[0,3])**2/t4
print('RESULT field equations below 1e-11: %s | integers to 1e-6: %s | coupling from 0.0190 to 0.0298, every loop above 9.38: %s | 25.83 t4 at the planes: %s | all: %s'%(lambda *q: tuple(map(bool,q))+(all(q),))(ok1,ok2,out[:,0].min()>.0190 and out[:,0].max()<.0298 and out[:,1].min()>9.38,abs(ratio-25.83)<.01))
