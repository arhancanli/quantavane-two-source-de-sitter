"""Section 13, example with integers on the six-torus.  Floating point.  Units 2 pi l_s = 1, lengths in M, lam = sqrt(Lam).
Start: torus_dual_frame_start.txt, five digits of the field components and of the lattice.  Newton iteration on the 18 integers INT and on all field equations at Lam=1:
(1) the solution next to the point of Section 3 and its lattice; (2) T-duality along w (Buscher rules), S-duality, coupling and shortest closed loops for 97 values of x;
(3) the periods that are not on the list; (4) the flux of F4 through w x K next to actual O4-planes, against the smeared one.
Forms are dictionaries, the Ricci tensor is computed from the Levi-Civita connection.  No code is shared with torus_dual_frame_check.py.
Order of INT: n1 | h12 h13 h23 | m12 m13 m23 | phi1 phi2 | s12 s13 s23 | psi1 psi2 | Q | N1 N2 N3 (D6 class on k1,k2,k3)."""
import numpy as np, itertools as it, math
INT=np.array([20,342378,-310686,98474,2,0,0,-2234,160,0,0,2,-310,260,32,0,0,4.])
def sg(t): return -1 if sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t)))%2 else 1
C5=[1,2,3,5,6]; I3=list(it.combinations(C5,3)); I2=list(it.combinations(C5,2)); I4=[tuple(sorted((4,)+t)) for t in I3]; NF=37
def fields(x): return x[0],x[1],x[2],dict(zip(I3,x[3:13])),dict(zip(I2,x[13:23])),dict(zip(I4,x[23:33])),np.array([x[33],x[34],x[35],0,0,x[36]])
def d(f,D1):                                                       # D1[a] = list of (coefficient,(b,c)) for d e^a
    o={}
    for t,v in f.items():
        for p,a in enumerate(t):
            for co,(b,cc) in D1.get(a,()):
                r=t[:p]+(b,cc)+t[p+1:]
                if len(set(r))==len(r): s=tuple(sorted(r)); o[s]=o.get(s,0)+(-1)**p*sg(r)*co*v
    return o
def wedge(f,g):
    o={}
    for a,x in f.items():
        for b,y in g.items():
            if not set(a)&set(b): r=a+b; s=tuple(sorted(r)); o[s]=o.get(s,0)+sg(r)*x*y
    return o
def ip(f,g): return sum(v*g.get(k,0) for k,v in f.items())
def comp(f,t): return sg(t)*f.get(tuple(sorted(t)),0) if len(set(t))==len(t) else 0
def con(f,q):
    M=np.zeros((6,6))
    for i in range(1,7):
        for j in range(i,7): M[i-1,j-1]=M[j-1,i-1]=sum(comp(f,(i,)+r)*comp(f,(j,)+r) for r in it.combinations(range(1,7),q-1))
    return M
def ricci(al,nu,c):
    f=np.zeros((6,6,6))
    for i,j,k,v in ((1,5,4,al),(4,5,1,nu),(4,5,2,c)): f[i-1,j-1,k-1]+=v; f[j-1,i-1,k-1]-=v
    G=.5*(f-np.einsum('jki->ijk',f)+np.einsum('kij->ijk',f))
    return np.einsum('ijki->jk',np.einsum('jkm,iml->ijkl',G,G)-np.einsum('ikm,jml->ijkl',G,G)-np.einsum('ijm,mkl->ijkl',f,G))
SGN=1
def eqs(x):
    al,nu,c,H,F,W,m=fields(x); D={1:[(-nu,(4,5))],2:[(-c,(4,5))],4:[(-al,(1,5))]}; T=m@m; r=list(d(H,D).values()); dF=d(F,D); tg={}
    for i in (1,2,3,6): tg[tuple(sorted((4,5,i)))]=SGN*math.sqrt(T)*m[i-1]*sg((4,5,i))
    r+=[dF.get(k,0)-tg.get(k,0) for k in sorted(set(dF)|set(tg))]; dW=d(W,D); HF=wedge(H,F); s4={k:dW.get(k,0)-HF.get(k,0) for k in sorted(set(dW)|set(HF))}; P=(1,2,3,5,6); t4=abs(s4.get(P,0)); r+=[v for k,v in s4.items() if k!=P]
    F2,F4,H2=ip(F,F),ip(W,W),ip(H,H); r+=[4-t4+T+F2+F4, t4-3*T+2*H2-3*F2-F4]; n=m/math.sqrt(T); P6=np.eye(6)-np.outer(n,n); P6[3,3]-=1; P6[4,4]-=1; P4=np.zeros((6,6)); P4[3,3]=1
    E=ricci(al,nu,c)-.5*con(H,3)-.5*con(F,2)-.5*con(W,4)-.5*(t4*P4-T*P6)+.25*(t4-T+F2+F4)*np.eye(6); r+=list(E[np.triu_indices(6)])
    for I in it.combinations(range(1,7),2): B={I:1.}; r.append(ip(d(B,D),H)+ip(wedge(B,F),W))
    for i in range(1,7): r.append(ip(d({(i,):1.},D),F)-ip(wedge(H,{(i,):1.}),W))
    for I in it.combinations(range(1,7),3): r.append(ip(d({I:1.},D),W))
    return np.array(r),t4,T
def ev(f,vs): return sum(v*np.linalg.det(np.array([[u[i-1] for i in k] for u in vs])) for k,v in f.items())
def frame(x): al,nu,c=x[:3]; a=np.array([nu,c,0,0,0,0]); return math.sqrt(-al*nu),np.linalg.norm(a),a/np.linalg.norm(a)
def lat(p): return [np.array([0,p[i],p[i+1],0,0,p[i+2]]) for i in (5,8,11,14)]        # k1,k2,k3 and the shift of the x-circle, in <e2,e3,e6>
E6=np.eye(6); e4,e5=E6[3],E6[4]; pr=((0,1),(0,2),(1,2))
def periods(x,p):
    al,nu,c,H,F,W,m=fields(x); om,va,ah=frame(x); lam,g,l,l4=np.exp(p[:4]); b=p[4]; *K,ka=lat(p); L5=2*math.pi/(om*lam); X=L5*e5+ka; _,t4,T=eqs(x); w,y=l*ah,l4*e4
    f2=lambda u,v: lam/g*ev(F,[u,v]); f4=lambda u,v: lam/g*ev(W,[w,y,u,v])+b*f2(u,v); vol=abs(np.linalg.det(np.array([w,y,X]+K)))
    return np.array([lam*ev(H,K)]+[lam*ev(H,[X,K[i],K[j]]) for i,j in pr]+[f2(K[i],K[j]) for i,j in pr]+[f2(X,K[0]),f2(X,K[1])]+[f4(K[i],K[j]) for i,j in pr]+[f4(X,K[0]),f4(X,K[1])]+[lam**2*t4*vol/(g*l4)]+[lam**2*L5*l4/g*math.sqrt(T)*(m@k) for k in K])
S={a:float(b) for a,b in (r.split() for r in open('torus_dual_frame_start.txt'))}; q=lambda pre,t: S.get(pre+''.join(map(str,t)),0.)
x=np.array([S['al'],S['nu'],S['c']]+[q('H',t) for t in I3]+[q('F',t) for t in I2]+[sg((4,)+tuple(i for i in t if i!=4))*q('W',tuple(i for i in t if i!=4)) for t in I4]+[S['m1'],S['m2'],0.,S['m6']])
p=np.array([S[k] for k in ('loglam','logg','logl','logl4','b')]+[S['k%d%d'%(i,j)] for i in (1,2,3) for j in (2,3,6)]+[S['ka2'],S['ka3'],S['ka6']])
if np.abs(eqs(x)[0]).max()>1: SGN=-1
print('five-digit start: field equations %.1e, integers off by at most %.1e'%(np.abs(eqs(x)[0]).max(),np.abs(periods(x,p)-INT).max()))
sc=np.concatenate([np.maximum(np.abs(x),1.),np.ones(5),np.repeat([127.,284.,235.],3),np.full(3,20.)]); wt=1/np.maximum(np.abs(INT),1.); R=lambda z: np.concatenate([eqs(z[:NF])[0],(periods(z[:NF],z[NF:])-INT)*wt]); z=np.concatenate([x,p])
for k in range(8):
    r=R(z); J=np.array([(R(z+1e-6*sc[i]*v)-R(z-1e-6*sc[i]*v))/2e-6 for i,v in enumerate(np.eye(len(z)))]).T; dz,_,rk,_=np.linalg.lstsq(J,-r,rcond=1e-10); z=z+min(1,.3/np.abs(dz).max())*dz*sc
    if k<4: print('  Newton step %d: residual %.1e, step %.1e, rank %d of %d unknowns'%(k,np.abs(r).max(),np.abs(dz).max(),rk,len(z)))
x,p=z[:NF],z[NF:]; r,t4,T=eqs(x); e1,e2=np.abs(r).max(),np.abs(periods(x,p)-INT).max(); print('from the integers: field equations %.1e, integers %.1e, t4 %.7f, -t6 %.7f'%(e1,e2,t4,T))
al,nu,c,H,F,W,m=fields(x); om,va,ah=frame(x); lam,g,l,l4=np.exp(p[:4]); b=p[4]; *K,ka=lat(p); L5=2*math.pi/(om*lam)
print('type IIA (units 2 pi l_s): g_s %.4f, l %.5f, l4 %.1f, L5 %.4g, g_s/(n1 l) %.4f'%(g,l,l4,L5,g/INT[0]/l))
def WY(th): C,s=math.cos(th),math.sin(th); return l*(C*ah-om/va*s*e4), l4*(C*e4+va/om*s*ah)
def shortest(G):                                                   # shortest non-zero lattice vector, Gram matrix G (size reduction, then Fincke-Pohst)
    B=np.eye(len(G))
    for _ in range(60):
        ch=False; B=B[np.argsort([v@G@v for v in B])]
        for i in range(len(B)):
            for j in range(len(B)):
                if i!=j:
                    u=B[i]-round((B[i]@G@B[j])/(B[j]@G@B[j]))*B[j]
                    if u@G@u<(B[i]@G@B[i])*(1-1e-12): B[i]=u; ch=True
        if not ch: break
    Q=B@G@B.T; U=np.linalg.cholesky(Q).T; n=len(B); best=[min(np.diag(Q))]
    def rec(i,c_,acc):
        if i<0:
            if any(c_) and acc<best[0]: best[0]=acc
            return
        s=sum(U[i,j]*c_[j] for j in range(i+1,n))/U[i,i]; w=math.sqrt(max(best[0]*(1+1e-9)-acc,0))/U[i,i]
        for t in range(math.ceil(-s-w),math.floor(-s+w)+1): c_[i]=t; rec(i-1,c_,acc+(U[i,i]*(t+s))**2)
        c_[i]=0
    rec(n-1,[0]*n,0.); return math.sqrt(best[0])
out=[]
for th in np.linspace(0,2*math.pi,97):
    w,y=WY(th); V=np.array([w,y]+K); G=V@V.T; Bw=np.array([0,b]+[lam*l*math.sin(th)/(om*lam)*ev(H,[e5,ah,k]) for k in K]); g1=g/math.sqrt(G[0,0]); C0=l*math.sin(th)/(om*g)*ev(F,[e5,ah])
    Gd=np.zeros((5,5)); Gd[0,0]=1/G[0,0]; Gd[0,1:]=Gd[1:,0]=Bw[1:]/G[0,0]; Gd[1:,1:]=G[1:,1:]-np.outer(G[0,1:],G[0,1:])/G[0,0]+np.outer(Bw[1:],Bw[1:])/G[0,0]
    tau=math.hypot(C0,1/g1); out.append([g1,g1*abs(C0),g1*tau**2,shortest(Gd*tau),math.sqrt(tau/G[0,0]),math.sqrt(tau)*L5,math.sqrt(tau)/lam])
o=np.array(out); [print('  %-40s %.5g to %.5g'%(n,o[:,i].min(),o[:,i].max())) for i,n in enumerate(("coupling g' after T-duality","g' |C0'|","coupling g'' after S-duality","shortest closed loop on the fibre T^5","dual circle","L5","Lam^(-1/2)"))]
ths=np.arange(64)*2*math.pi/64; X=L5*e5+ka; av=lambda f: np.mean([f(*WY(t)) for t in ths])
left=[lam/g*av(lambda w,y:ev(W,[y,X,K[i],K[j]])) for i,j in pr]+[lam/g*av(lambda w,y:ev(W,[y]+K))]; print('F4 on (y4,x,ki,kj) and on (y4,K), means over x: largest %.0e (amplitudes up to %.1e); F2 on (x,k3) %.3f in the mean'%(max(map(abs,left)),lam/g*abs(ev(W,[l4*e4,X,K[0],K[1]])),lam/g*ev(F,[X,K[2]])))
print("leg of F1' on k3: %.1e per circle, largest |C0'| %.1e"%(lam/g*abs(ev(F,[l*ah,K[2]])),np.max(o[:,1]/o[:,0])))
vol4=math.sqrt(np.linalg.det(np.array([l*ah]+K)@np.array([l*ah]+K).T)); rho=ev(wedge(H,F),[e5,l*ah]+K)*lam/g/om; sm=lam/g*om/va*l*abs(ev(W,[e4]+K)); lead=INT[14]/(2*math.pi); rho=-abs(rho) if abs(abs(lead-abs(rho))-sm)<abs(abs(lead+abs(rho))-sm) else abs(rho)
u=np.linspace(0,math.pi,4001); wn=np.sqrt(np.cos(u)**2+(om/va)**2*np.sin(u)**2); f=(g*(8+rho*np.sin(u))/(vol4*wn))**2/lam**2/t4; avg=(f[:-1]+f[1:]).mean()/2
print('flux of F4 through w x K between the planes: smeared %.3f sin; with 16 O4-planes 8 %+.3f sin (theta from 0 to pi)'%(lead+rho,rho)); print('|F4|^2/(t4 Lam): smeared %.3f; with O4-planes at least %.2f at the planes, %.2f everywhere, %.2f in the mean'%(ip(W,W)/t4,f[0],f.min(),avg))
print('RESULT field equations below 1e-11: %s | 18 even integers to 1e-6: %s | g\'\' from 0.0190 to 0.0298, every loop above 9.38: %s | 25.83 t4 at the planes, above 7.1 t4 everywhere: %s | all: %s'%(lambda *q: q+(all(q),))(e1<1e-11,e2<1e-6,o[:,2].min()>.0190 and o[:,2].max()<.0298 and o[:,3].min()>9.38,abs(f[0]-25.83)<.01 and f.min()>7.1))
