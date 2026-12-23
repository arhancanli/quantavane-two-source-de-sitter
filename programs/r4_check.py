# relation 2w1 = w2+w3: two more invariant components gp = A_{1+}^{1- 2+ 3+}, gm = A_{1-}^{1+ 2- 3-}. Exact check of the component formulas (small Gaussian integers).
import numpy as np, itertools, sys, time
t0=time.time(); ok=[]; q2=lambda z: z.real**2+z.imag**2; perms3=[(p,round(np.linalg.det(np.eye(3)[list(p)]))) for p in itertools.permutations(range(3))]
def rep(name,bad,control=False): ok.append((bad>0) if control else (bad==0)); print(('control, must differ: ' if control else 'exact identity: ')+name,'-> max deviation',bad)
sgn=lambda p:(-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def put(A,i,t,v):
    for p,s in perms3: A[(i,)+tuple(t[k] for k in p)]=s*v
def build(rng,sig0):
    al=(rng.integers(-3,4,(8,4))+1j*rng.integers(-3,4,(8,4))).astype(complex)
    for n in range(4): al[[2*n,2*n+1],n]=0
    if sig0: al[1::2]=-al[0::2]
    else:
        for n in range(4): al[(2*n+2)%8,n]-=al[:,n].sum()
    gp,gm=[complex(*rng.integers(1,4,2)) for _ in range(2)]; A=np.zeros((8,)*4,complex)
    for i in range(8):
        for n in range(4):
            if n!=i//2: put(A,i,(i,2*n,2*n+1),al[i,n])
    put(A,0,(1,2,4),gp); put(A,1,(0,3,5),gm); return al,gp,gm,A
def ops(A):
    Ab=A.conj(); E=np.einsum('ikab,ljab->ijkl',A,Ab,optimize=True); W=-(E-E.transpose(1,0,2,3)-E.transpose(0,1,3,2)+E.transpose(1,0,3,2)); I3=np.einsum('rijk,rmnp->ijkmnp',Ab,A,optimize=True)
    def Wl(P,Q): return sum((-1)**(c+d)*W[tuple(P[x] for x in range(3) if x!=c)+tuple(Q[x] for x in range(3) if x!=d)] for c in range(3) for d in range(3) if P[c]==Q[d])
    def IIl(P,Q): return sum((-1)**(c+d)*(A[(P[c],)+tuple(Q[x] for x in range(3) if x!=d)]*Ab[(Q[d],)+tuple(P[x] for x in range(3) if x!=c)]).sum() for c in range(3) for d in range(3))
    return W,I3,Wl,lambda P,Q: 2*(I3[P+Q]-IIl(P,Q))
for seed in (1,2,3):
    rng=np.random.default_rng(seed); al,gp,gm,A=build(rng,False); sg=al[0::2]+al[1::2]; W,I3,Wl,Xl=ops(A); a,b=q2(gp),q2(gm); g=(a,b)
    B=np.einsum('iabc,labc->il',A,A.conj(),optimize=True); f=6*(al.real**2+al.imag**2).sum(1); f[0]+=6*a; f[1]+=6*b; rep('B = 6 sum|al|^2 (+6|gamma|^2 for 1+-), diagonal; trace zero',abs(B-np.diag(f)).max()+abs(np.einsum('iikl->kl',A)).max())
    d1=d2=d3=d4=0
    for i in range(8):
        m=i//2; s=i%2
        for n in range(4):
            for k in range(4):
                if m in (n,k): continue
                P,Q=(i,2*n,2*n+1),(i,2*k,2*k+1); w=-.5*Wl(P,Q); X=Xl(P,Q)
                if n!=k: d1=max(d1,abs(w-sg[n,k]*sg[k,n].conjugate()),abs(X+2*(sg[n,k]*al[i,n].conjugate()+al[i,k]*sg[k,n].conjugate())))
                else:
                    r=[x for x in range(4) if x not in (m,n)]; w0=2*sum((al[i,x]*sg[n,x].conjugate()).real for x in r)-2*q2(al[i,n])-q2(al[2*n,m])-q2(al[2*n+1,m])+2*(al[2*n]*al[2*n+1].conj()).sum().real
                    ew=(-(a+b) if n==0 else 0)-(g[s] if (n==0 and m in (1,2)) or (m==0 and n in (1,2)) else 0); ex=-2*g[s] if n==0 and m in (1,2) else 0
                    d2=max(d2,abs(w-w0-ew)); d3=max(d3,abs(X-4*(al[2*n,m]*al[2*n+1,m].conjugate()).real-ex))
    rep('weight e(i), off-diagonal (i,n+-)->(i,k+-): unchanged by gamma',d1); rep('diagonal of -[W]/2 with gamma',d2); rep('diagonal of 2(I-II) with gamma',d3)
    AA=np.einsum('jkab,kcde->jabcde',A,A,optimize=True); bad=[0,0]
    for i in range(8):
        m=i//2; ib=i^1; s=1 if i%2==0 else -1
        for n in range(4):
            if n==m: continue
            r,l=[x for x in range(4) if x not in (m,n)]; F=(ib,2*n,2*n+1); G=[x for x in range(8) if x not in F]; lhs=sum(sgn(F+tuple(G[x] for x in q))*AA[(i,)+tuple(G[x] for x in q)] for q in itertools.permutations(range(5)))
            for c,kap in enumerate((-1,1)): bad[c]=max(bad[c],abs(lhs+12*s*(2*al[i,r]*al[i,l]+al[i,r]*sg[r,l]+al[i,l]*sg[l,r]+(kap*gp*gm if (m==0 and n==3) else 0))))
    print('  (A.13) deviations for kappa=-1, +1:',bad); ok.append(min(bad)==0 and max(bad)>0)
    # sigma = 0
    al,gp,gm,A=build(rng,True); z=al[0::2]; W,I3,Wl,Xl=ops(A); a,b=q2(gp),q2(gm); f_=(1,2,4); R=lambda x,y:(x*y.conjugate()).real
    e2,e3,e4=(0,2,3),(0,4,5),(0,6,7)
    rep('e2->f: -[W]/2 = gp(z12*-z32*) - gm*(z13-z23)',abs(-.5*Wl(e2,f_)-(gp*(z[0,1]-z[2,1]).conjugate()-gm.conjugate()*(z[0,2]-z[1,2]))))
    rep('e2->f: 2(I-II) = 2[gp(2 z12*-z32*) + gm* z23]',abs(Xl(e2,f_)-2*(gp*(2*z[0,1]-z[2,1]).conjugate()+gm.conjugate()*z[1,2])))
    rep('e4->f: -[W]/2 = 0, 2(I-II) = 2 gp (2z14-z24-z34)*',abs(Wl(e4,f_))+abs(Xl(e4,f_)-2*gp*(2*z[0,3]-z[1,3]-z[2,3]).conjugate()))
    dd=0; xx=lambda m,q: -q2(z[m,q])-q2(z[q,m]); G=lambda m,q: sum(R(z[m,n],z[q,n]) for n in range(4) if n not in (m,q)); sl=lambda s:0 if s>0 else 1; dx=0
    for m,q,r in itertools.combinations(range(4),3):
        for s,t,u in itertools.product((1,-1),repeat=3):
            P=(2*m+sl(s),2*q+sl(t),2*r+sl(u)); w=xx(m,q)+xx(m,r)+xx(q,r)+2*(s*t*G(m,q)+s*u*G(m,r)+t*u*G(q,r)); ew=0
            if m==0:
                if q in (1,2) and s==t: ew-=g_(a,b,s) if False else (a if s>0 else b)
                if r in (1,2) and s==u: ew-=(a if s>0 else b)
            x=4*(s*t*R(z[m,r],z[q,r])+s*u*R(z[m,q],z[r,q])+t*u*R(z[q,m],z[r,m])); ex=0
            if (m,q,r)==(0,1,2):
                if s==t==u: ex=-2*(a if s>0 else b)
                if t==u==-s: ex=+2*(a if s<0 else b)
            dd=max(dd,abs(-.5*Wl(P,P)-w-ew)); dx=max(dx,abs(Xl(P,P)-x-ex))
    rep('three pairs: -[W]/2 with gamma',dd); rep('three pairs: 2(I-II) with gamma',dx)
print('RESULT','ALL PASSED' if all(ok) else 'FAILED','%.2f s'%(time.time()-t0))
