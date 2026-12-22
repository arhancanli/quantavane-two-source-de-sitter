"""Program D: the four-dimensional potential V of a left-invariant configuration, written separately from programs A, B, C.
Its gradient by central differences in ALL directions: 36 frame deformations, dilaton, 15 B-field components, all RR potentials.
A solution has V=Lam and zero gradient. Also: Jacobi identity, dH, the RR Bianchi identities, the Killing form; a control with one number changed by 1%."""
import numpy as np, itertools as it
from points import M57,S66
n=6; A6=lambda q:list(it.combinations(range(n),q))
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def wedge(a,b):
    r={}
    for x,u in a.items():
        for y,v in b.items():
            if set(x)&set(y): continue
            z=x+y; k=tuple(sorted(z)); r[k]=r.get(k,0)+sgn(z)*u*v
    return r
def add(*T):
    r={}
    for c,a in T:
        for k,v in a.items(): r[k]=r.get(k,0)+c*v
    return r
def d(a,f):                                   # de^a = -1/2 f^a_bc e^b e^c
    r={}
    for x,u in a.items():
        for i,a_ in enumerate(x):
            de={(b,c):-f[a_,b,c] for b in range(n) for c in range(b+1,n) if f[a_,b,c]}
            r=add((1,r),((-1)**i*u,wedge(wedge({x[:i]:1.},de),{x[i+1:]:1.})))
    return r
def pull(a,M):                                # e^b = M^b_a e'^a
    r={}
    for x,u in a.items():
        t={():u}
        for b in x: t=wedge(t,{(j,):M[b,j] for j in range(n) if M[b,j]})
        r=add((1,r),(1,t))
    return r
sq=lambda a:sum(v*v for v in a.values())
def V(f,H,F,src,S=np.eye(6),phi=0.,B={},C=[]):  # src: (parallel directions, t)
    if B: 
        H1=add((1,H),(1,d(B,f))); F1=dict(F); 
        for q in F: F1[q]=add((1,F[q]),*[(1,wedge(B,F[q-2]))] if q-2 in F else [], *[(.5,wedge(wedge(B,B),F[q-4]))] if q-4 in F else [])
        H,F=H1,F1
    if C:
        F=dict(F)
        for c in C:
            q=len(next(iter(c)))
            if q+1 in F: F[q+1]=add((1,F[q+1]),(1,d(c,f)))
            if q+3 in F: F[q+3]=add((1,F[q+3]),(-1,wedge(H,c)))
    M=np.linalg.inv(S); fp=np.einsum('ad,dbc,bi,cj->aij',S,f,M,M); vol=abs(np.linalg.det(S))
    R=-.5*np.einsum('abc,bac->',fp,fp)-.25*(fp**2).sum()
    E=np.exp(-2*phi)*vol*(-R+.5*sq(pull(H,M)))+.5*vol*sum(sq(pull(a,M)) for a in F.values())
    for par,t in src: G=S.T@S; E-=np.exp(-phi)*t*np.sqrt(np.linalg.det(G[np.ix_(par,par)]))
    return E*(np.exp(-2*phi)*vol)**-2/2       # = Lambda at the solution
def run(name,f,H,F,src):
    jac=np.einsum('eab,dec->dabc',f,f); jac=jac+jac.transpose(0,2,3,1)+jac.transpose(0,3,1,2)
    print(name,'Lambda',V(f,H,F,src),'Jacobi %.1e'%abs(jac).max(),'unimodular %.1e'%abs(np.einsum('aab->b',f)).max(),'dH %.1e'%max([abs(x) for x in d(H,f).values()]+[0]))
    for q in F:
        r=add((1,d(F[q],f)),(-1,wedge(H,F.get(q-2,{})))); print('  dF%d - H F%d ='%(q,q-2),{tuple(i+1 for i in k):round(v,8) for k,v in r.items() if abs(v)>1e-8})
    h=1e-5; g=[]
    for i in range(6):
        for j in range(6):
            S=np.zeros((6,6)); S[i,j]=h; g.append((('S',i+1,j+1),(V(f,H,F,src,np.eye(6)+S)-V(f,H,F,src,np.eye(6)-S))/2/h))
    g.append(('phi',(V(f,H,F,src,phi=h)-V(f,H,F,src,phi=-h))/2/h))
    for k in A6(2): g.append((('B',k),(V(f,H,F,src,B={k:h})-V(f,H,F,src,B={k:-h}))/2/h))
    for q in range(0,6):
        if q+1 in F or q+3 in F:
            for k in A6(q): g.append((('C',k),(V(f,H,F,src,C=[{k:h}])-V(f,H,F,src,C=[{k:-h}]))/2/h))
    g.sort(key=lambda x:-abs(x[1])); print('  directions',len(g),'largest gradient %.1e in %s'%(abs(g[0][1]),g[0][0]))
    kill=np.array([[np.trace(f[:,a,:]@f[:,b,:]) for b in range(6)] for a in range(6)]); print('  Killing eigenvalues',np.round(np.linalg.eigvalsh(kill),4))
def alg(br):                                  # [e_b,e_c]=f^a_bc e_a
    f=np.zeros((6,6,6))
    for (b,c,a),v in br.items(): f[a-1,b-1,c-1]+=v; f[a-1,c-1,b-1]-=v
    return f
fm=lambda s:{tuple(int(c)-1 for c in k):v for k,v in s.items()}
P,Q,R,b,k,ph,h1,h2,a,c,t5,t7=map(float,M57)
f=alg({(1,4,3):P,(4,3,1):R,(3,1,4):Q,(5,6,2):b,(2,5,6):k,(6,2,5):k})
run('O5/O7',f,fm({'124':h1,'356':h2}),{1:fm({'4':ph}),3:fm({'156':a,'234':c}),5:{}},[([0,1],t5),([1,3,4,5],t7)])
al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f6,s1,s2=map(float,S66)
f=alg({(2,3,1):al,(4,5,1):be,(2,4,6):p1,(3,5,6):p2,(6,2,4):al*k1,(6,3,5):al*k2,(4,6,2):be*k2,(5,6,3):be*k1,(1,2,3):p1*k1,(1,3,2):-p2*k2,(1,4,5):p1*k2,(1,5,4):-p2*k1})
bb=fm({'25':u,'34':v,'16':w}); H=add((1,d(bb,f)),(-s1,fm({'456':1.})),(-s2,fm({'236':1.})))
F2=add((F0,bb)); F4=add((F0/2,wedge(bb,bb)),(1,fm({'2345':Y,'1256':W1,'1346':W2})))
run('O6/O6',f,H,{0:{():F0},2:F2,4:F4,6:fm({'123456':f6})},[([0,1,2],F0*s1),([0,3,4],F0*s2)])
# control: spoil one number
fbad=alg({(1,4,3):P*1.01,(4,3,1):R,(3,1,4):Q,(5,6,2):b,(2,5,6):k,(6,2,5):k})
run('control, P changed by 1%',fbad,fm({'124':h1,'356':h2}),{1:fm({'4':ph}),3:fm({'156':a,'234':c}),5:{}},[([0,1],t5),([1,3,4,5],t7)])
print('RESULT done; the control (one number changed by 1%) must show a gradient above 0.01')
