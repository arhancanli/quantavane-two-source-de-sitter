# Component formulas for torus-invariant fermion shifts WITHOUT assuming massless neutral vectors. Small Gaussian integers: complex128 arithmetic is exact here.
# al[i,n] = A_i^{i n+ n-}, i = 2m (m+), 2m+1 (m-); sigma_mn = al[m+,n]+al[m-,n]; p_mn = al[m+,n]-al[m-,n].
import numpy as np, itertools, sys, time
t0=time.time(); ok=[]
def rep(name,bad,control=False): ok.append((bad>0) if control else (bad==0)); print(('control, must differ: ' if control else 'exact identity: ')+name,'-> max deviation',bad)
q2=lambda z: z.real**2+z.imag**2
e=lambda s,*a: np.einsum(s,*a,optimize=True); perms3=[(p,round(np.linalg.det(np.eye(3)[list(p)]))) for p in itertools.permutations(range(3))]
def build(rng,traceless=True):
    al=(rng.integers(-3,4,(8,4))+1j*rng.integers(-3,4,(8,4))).astype(complex)
    for n in range(4): al[[2*n,2*n+1],n]=0
    if traceless:                                  # sum_i al[i,n] = 0
        for n in range(4): i=(2*n+2)%8; al[i,n]-=al[:,n].sum()
    mu=rng.integers(1,5,4).astype(float); A=np.zeros((8,)*4,complex)
    for i in range(8):
        for n in range(4):
            if n==i//2: continue
            t=(i,2*n,2*n+1)
            for p,s in perms3: A[(i,)+tuple(t[k] for k in p)]=s*al[i,n]
    M=np.zeros((8,8),complex)
    for m in range(4): M[2*m,2*m+1]=M[2*m+1,2*m]=mu[m]
    return al,mu,A,M
def form(I):
    q=np.zeros((8,8,8))
    for p,s in perms3: q[tuple(I[k] for k in p)]=s
    return q
sgn=lambda p:(-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
for seed in (1,2,3):
    rng=np.random.default_rng(seed); al,mu,A,M=build(rng); Ab=A.conj(); sg=al[0::2]+al[1::2]; p=al[0::2]-al[1::2]; N=(abs(sg)**2).sum(1); h=2*mu**2
    if seed==1: rep('trace A_i^{ikl} = 0 <=> column sums of sigma vanish',abs(e('iikl->kl',A)).max()+abs(sg.sum(0)).max())
    B=e('iabc,labc->il',A,Ab); E=e('ikab,ljab->ijkl',A,Ab); W=-(E-E.transpose(1,0,2,3)-E.transpose(0,1,3,2)+E.transpose(1,0,3,2)); I3t=e('rijk,rmnp->ijkmnp',Ab,A)
    rep('B_i^i = 6 sum_n |al_in|^2, B diagonal',abs(B-np.diag(6*((al.real**2+al.imag**2)).sum(1))).max())
    # neutral 4x4 block of -W/2 on Lambda^2
    bad=0
    for m in range(4):
        for n in range(4):
            v=-.5*W[2*m,2*m+1,2*n,2*n+1]; f=2*sum(al[2*m,r]*al[2*m+1,r].conjugate() for r in range(4)).real if m==n else sg[m,n]*sg[n,m].conjugate(); bad=max(bad,abs(v-f))
    rep('neutral block: -W/2 = 2Re sum al_{m+}al*_{m-} (diagonal), sigma_mn sigma*_nm (off)',bad)
    def Wl(P,Q):       # [W] on Lambda^3 between ordered triples
        s=0
        for c in range(3):
            for d_ in range(3):
                if P[c]==Q[d_]: a=[P[x] for x in range(3) if x!=c]; b=[Q[x] for x in range(3) if x!=d_]; s+=(-1)**(c+d_)*W[a[0],a[1],b[0],b[1]]
        return s
    def IIl(P,Q):      # sum of nine signed terms
        s=0
        for c in range(3):
            for d_ in range(3):
                a=[P[x] for x in range(3) if x!=c]; b=[Q[x] for x in range(3) if x!=d_]; s+=(-1)**(c+d_)*(A[P[c],b[0],b[1],:]*Ab[Q[d_],a[0],a[1],:]).sum()
        return s
    b1=b2=b3=b4=0
    for i in range(8):
        m=i//2
        for n in range(4):
            for k in range(4):
                if m in (n,k): continue
                P,Q=(i,2*n,2*n+1),(i,2*k,2*k+1); X=2*(I3t[P+Q]-IIl(P,Q)); w=-.5*Wl(P,Q)
                if n!=k:
                    b1=max(b1,abs(w-sg[n,k]*sg[k,n].conjugate())); b2=max(b2,abs(X+2*(sg[n,k]*al[i,n].conjugate()+al[i,k]*sg[k,n].conjugate())))
                else:
                    b3=max(b3,abs(X-4*(al[2*n,m]*al[2*n+1,m].conjugate()).real)); r=[x for x in range(4) if x not in (m,n)]
                    f=2*sum((al[i,x]*sg[n,x].conjugate()).real for x in r)-2*q2(al[i,n])-q2(al[2*n,m])-q2(al[2*n+1,m])+2*(al[2*n]*al[2*n+1].conj()).sum().real; b4=max(b4,abs(w-f))
    rep('Lambda^3 weight e(i), off-diagonal: -[W]/2 = sigma_nk sigma*_kn',b1); rep('Lambda^3 off-diagonal: 2(I-II) = -2(sigma_nk al*_in + al_ik sigma*_kn)',b2); rep('Lambda^3 diagonal: 2(I-II) = 4Re al_{n+,m}al*_{n-,m}',b3); rep('Lambda^3 diagonal of -[W]/2',b4)
    # (A.13): eps_{mnpabcde} A_j^{kab}A_k^{cde} versus the component formula; j=i, (m,n,p)=(ibar,n+,n-)
    bad=badc=0; eta=sgn((1,0))*1.0
    AA=e('jkab,kcde->jabcde',A,A)
    for i in range(8):
        m=i//2; ib=i^1; s=1 if i%2==0 else -1
        for n in range(4):
            if n==m: continue
            r,l=[x for x in range(4) if x not in (m,n)]; F=(ib,2*n,2*n+1); G=[x for x in range(8) if x not in F]; lhs=0
            for q in itertools.permutations(range(5)):
                abc=tuple(G[x] for x in q); lhs+=sgn(F+abc)*AA[(i,)+abc]
            f=lambda sig: sig*s*(2*al[i,r]*al[i,l]+al[i,r]*sg[r,l]+al[i,l]*sg[l,r])*12
            bad=max(bad,min(abs(lhs-f(-1)),abs(lhs-f(-1)))); badc=max(badc,abs(lhs-f(1)))
    rep('(A.13): eps A A = -12 s (2 al_ir al_il + al_ir sigma_rl + al_il sigma_lr)',bad); rep('same with the opposite sign',badc,True)
print('RESULT','ALL PASSED' if all(ok) else 'FAILED','%.2f s'%(time.time()-t0))
