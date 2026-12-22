"""Four-dimensional potential V of the O4/D6 solution, written from scratch (shares no code with the other programs); floating point.
Gradient by central differences in all metric (36), dilaton, B (15) and RR directions; Jacobi, unimodularity, Bianchi identities, parities; control."""
import numpy as np, itertools as it, sys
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
    g.sort(key=lambda x:-abs(x[1])); print('  directions',len(g),'largest gradient',g[:3])
    kill=np.array([[np.trace(f[:,a,:]@f[:,b,:]) for b in range(6)] for a in range(6)]); print('  Killing form, eigenvalues',np.round(np.linalg.eigvalsh(kill),4)+0.)
    return abs(g[0][1])
def alg(br):                                  # [e_b,e_c]=f^a_bc e_a
    f=np.zeros((6,6,6))
    for (b,c,a),v in br.items(): f[a-1,b-1,c-1]+=v; f[a-1,c-1,b-1]-=v
    return f
fm=lambda s:{tuple(int(c)-1 for c in k):v for k,v in s.items()}

al,nu,c,k,q,w=16.806086159491,-2.779260622162,4.396367579008,-1.027337516156,-1.259084418664,.062366757896
f=alg({(1,5,4):al,(4,5,1):nu}); g=alg({(4,5,2):c}); f=f+g
H=fm({'125':-1.667500980496,'135':-9.126632230674,'156':-2.911582891360,'235':10.283749116566,'256':5.139322075341,'136':-c*k,'236':nu*k})
F2=fm({'15':-2.283808286405,'25':3.208383203617,'35':-.003152113277,'16':7.612297329747,'26':10.648043720541,'36':-1.376077160587,'13':-c*q,'23':nu*q})
F4=fm({'1345':nu*w,'2345':c*w,'1245':1.713740381342,'1246':-.414829026187,'1234':.063636091521,'1346':.624297352457,'2346':-14.970906100255})
t4,t6=489.009098348830,-25.656155980087
F={0:{():0.},2:F2,4:F4,6:{(0,1,2,3,4,5):0.}}
g1=run('O4 along 4, D6 along 123',f,H,F,[([3],t4),([0,1,2],t6)])
# parity under the O4 involution (e4 even, rest odd): f even, H odd, F2: (-1)^(9-4+j), q=8-4-2j: F4 j=0 -> odd ; F2 j=1 -> even
leg=lambda k:sum(1 for i in k if i!=3)
print('parity H odd',all(leg(k)%2==1 for k in H),'F4 odd',all(leg(k)%2==1 for k in F4),'F2 even',all(leg(k)%2==0 for k in F2))
H2=dict(H); H2[(0,1,4)]*=1.01
g2=run('control: one flux changed by 1%',f,H2,F,[([3],t4),([0,1,2],t6)])
print('RESULT V=1 and gradient below 1e-5 at the solution: %s; control shows a gradient above 0.01: %s'%(g1<1e-5 and abs(V(f,H,F,[([3],t4),([0,1,2],t6)])-1)<1e-8,g2>1e-2))
