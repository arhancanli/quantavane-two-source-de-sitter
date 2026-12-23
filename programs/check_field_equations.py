#!/usr/bin/env python3
"""The scalar and tensor master equations of Takahashi and Soda, arXiv:1008.1385, (6.8)-(6.19) and (4.5), tested in the full field
equations of Einstein-Gauss-Bonnet gravity.  A formal solution of the master equation (random Taylor data) is turned into a metric
perturbation in D = 5 or 6 dimensions, and G_ab + Lambda g_ab + alpha' H_ab is linearised at one point with dual numbers.
On that side no formula for Lovelock black holes is used.  All arithmetic is exact modulo the prime 268435399.  Needs numpy.
Not tested here: cubic and higher Lovelock terms, the vector equation.
"""
import numpy as np, random, sys
p=268435399; I=lambda x: pow(int(x)%p,p-2,p); N=7
def E(s,A,B):
    e=lambda a,b: np.einsum(s,a,b)%p
    return (e(A[0],B[0]),(e(A[0],B[1])+e(A[1],B[0]))%p)
def add(*T): return tuple(sum(t[i] for t in T)%p for i in (0,1))
def sc(c,A): return (A[0]*(c%p)%p,A[1]*(c%p)%p)
def matinv(M):
    n=len(M); A=[[int(x) for x in r]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        k=next(k for k in range(i,n) if A[k][i]%p); A[i],A[k]=A[k],A[i]; v=I(A[i][i]); A[i]=[x*v%p for x in A[i]]
        for j in range(n):
            if j!=i and A[j][i]: c=A[j][i]; A[j]=[(x-c*y)%p for x,y in zip(A[j],A[i])]
    return np.array([r[n:] for r in A],dtype=np.int64)
def EGB(g,dg,ddg,Lam,al):          # each a pair (background, first order); dg[a,b,c]=d_c g_ab ; ddg[a,b,c,d]=d_c d_d g_ab
    g0i=matinv(g[0]); gi=(g0i,(-(g0i@g[1]%p)@g0i)%p); h=I(2)
    tr=lambda A,s: tuple(np.transpose(x,s) for x in A)
    G=sc(h,add(tr(dg,(0,2,1)),dg,sc(-1,tr(dg,(2,0,1)))))                         # G[e,b,c]= 1/2(d_b g_ec + d_c g_eb - d_e g_bc)
    # index order: dg[e,c,b] -> transpose (0,2,1) gives entry [e,b,c]=dg[e,c,b]; dg[e,b,c]; dg[b,c,e] -> transpose(2,0,1)
    D1=tuple(np.einsum('adbc->abcd',x) for x in ddg); D2=tuple(np.einsum('bcad->abcd',x) for x in ddg)
    D3=tuple(np.einsum('bdac->abcd',x) for x in ddg); D4=tuple(np.einsum('acbd->abcd',x) for x in ddg)
    Gu=E('fe,ebc->fbc',gi,G)
    Q1=E('fbc,fad->abcd',Gu,G); Q2=E('fbd,fac->abcd',Gu,G)
    Rm=add(sc(h,add(D1,D2,sc(-1,D3),sc(-1,D4))),Q1,sc(-1,Q2))
    Ric=E('cd,cadb->ab',gi,Rm); R=E('ab,ab->',gi,Ric)
    RicU=E('ac,cb->ab',gi,Ric); RicUU=E('ac,cb->ab',RicU,gi)
    X=E('ea,abcd->ebcd',gi,Rm); X=E('fb,ebcd->efcd',gi,X); X=E('gc,efcd->efgd',gi,X); X=E('hd,efgd->efgh',gi,X)   # all up
    Y=E('ai,ibcd->abcd',g,X)                                                    # a down, bcd up
    # Y_a^{cde}, contract over three indices in two steps to stay below 2^63
    K2=tuple(np.zeros_like(g[0]) for _ in range(2)); D=len(g[0]); K=[0,0]
    for c in range(D):
        z=E('ade,bde->ab',(Rm[0][:,c],Rm[1][:,c]),(Y[0][:,c],Y[1][:,c])); K[0]=(K[0]+z[0])%p; K[1]=(K[1]+z[1])%p
    K=tuple(K)
    sq=lambda A,B: E('ab,ab->',A,B)
    LGB=add(E(',->',R,R),sc(-4,sq(RicUU,Ric)),E('ab,ab->',gi,K))
    H=add(sc(2,add(E(',ab->ab',R,Ric),sc(-2,E('ac,cb->ab',Ric,RicU)),sc(-2,E('acbd,cd->ab',Rm,RicUU)),K)),sc(-h,E(',ab->ab',LGB,g)))
    return add(Ric,sc(-h,E(',ab->ab',R,g)),sc(Lam,g),sc(al,H))
# --- series in rho=r-r0
def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(N)]
def inv(a):
    b=[I(a[0])]
    for k in range(1,N): b.append(-sum(a[i]*b[k-i] for i in range(1,k+1))*b[0]%p)
    return b
def ad(*s): return [sum(x)%p for x in zip(*s)]
def s_(c,a): return [c*x%p for x in a]
def d(a): return [(k+1)*a[k+1]%p for k in range(N-1)]+[0]
con=lambda c:[c%p]+[0]*(N-1)
def background(n,kap,rnd,al):
    r0=rnd(); r=[r0,1]+[0]*(N-2); lam=rnd(); psi0=rnd(); W=lambda x: ad(con(-lam),x,s_(al,mul(x,x)))
    mu=pow(r0,n+1,p)*(W(con(psi0))[0])%p; rp=con(1)
    for _ in range(n+1): rp=mul(rp,r)
    rhs=s_(mu,inv(rp)); psi=con(psi0); w1=I(1+2*al*psi0)
    for k in range(1,N): e=(W(psi)[k]-rhs[k])%p; psi[k]=(psi[k]-e*w1)%p
    rn=con(1)
    for _ in range(n-1): rn=mul(rn,r)
    T=mul(rn,ad(con(1),s_(2*al,psi))); f=ad(con(kap),s_(-1,mul(mul(r,r),psi)))
    return r,mu,lam,T,f
def jet(D,uni,rt=None):
    """product of univariate jets uni={coord:(f,f',f'')} and optional joint (t,r) jet rt=(X,Xt,Xr,Xtt,Xtr,Xrr)."""
    v=1; J={c:u for c,u in uni.items()}
    val=1
    for u in J.values(): val=val*u[0]%p
    def part(orders):
        x=1
        for c,u in J.items(): x=x*u[orders.get(c,0)]%p
        if rt is not None:
            a,b=orders.get(0,0),orders.get(1,0); x=x*{(0,0):rt[0],(1,0):rt[1],(0,1):rt[2],(2,0):rt[3],(1,1):rt[4],(0,2):rt[5]}[(a,b)]%p
        elif orders.get(0,0) or (orders.get(1,0) and 1 not in J): return 0
        for c in orders:
            if c not in J and not (rt is not None and c<2): return 0
        return x
    g=part({}); d1=[part({c:1}) for c in range(D)]
    d2=[[part({c:2}) if c==e else part({c:1,e:1}) for e in range(D)] for c in range(D)]
    return g,d1,d2
def assemble(D,entries):           # entries: (a,b,order,jet)
    g=[np.zeros((D,D),dtype=np.int64) for _ in (0,1)]; dg=[np.zeros((D,)*3,dtype=np.int64) for _ in (0,1)]; dd=[np.zeros((D,)*4,dtype=np.int64) for _ in (0,1)]
    for a,b,o,(v,d1,d2) in entries:
        for x,y in {(a,b),(b,a)}:
            g[o][x,y]=(g[o][x,y]+v)%p; dg[o][x,y]=(dg[o][x,y]+np.array(d1,dtype=np.int64))%p; dd[o][x,y]=(dd[o][x,y]+np.array(d2,dtype=np.int64))%p
    return tuple(g),tuple(dg),tuple(dd)
J2=lambda a:(a[0],a[1],2*a[2]%p)
def scalar(n,kap,seed,br=0,einstein=False):
    R=random.Random(seed); rnd=lambda:R.randrange(2,p-2); alp=0 if einstein else rnd(); al=(n-1)*(n-2)*alp%p
    r,mu,lam,T,f=background(n,kap,rnd,al); ga=rnd(); D=n+2
    T1=d(T); T2=d(T1); fi=inv(f); f1=d(f); ri=inv(r)
    A=ad(s_(-2*n,f),con(2*ga),s_(n,mul(r,f1)))
    assert A[:3]==ad(con(2*(ga-n*kap)),s_(n*(n+1)*mu,inv(T)))[:3]           # A = 2m + n(n+1)mu/T
    L=lambda a: mul(d(a),inv(a)); AT=mul(A,T)
    P=ad(s_(2,L(A)),s_(-2,ri),s_(-1,L(f)),s_(-1,L(T1)))
    Q=mul(mul(f,s_(I(n),mul(inv(T),mul(ri,ri)))),ad(mul(ad(s_(2,L(AT)),s_(-1,L(T1))),ad(s_(ga,mul(r,T)),s_(n,mul(mul(r,r),mul(f,T1))))),s_(-n,d(mul(mul(r,r),mul(f,T1))))))
    # (6.19) from (6.15): Q = 2g f(rNT)'/(nNT r^2) - f(fT')'/T + 2f^2T'^2/T^2 + 2f^2N'T'/(NT)
    dlN=ad(L(A),s_(-1,ri),s_(-I(2),L(T1))); lt=L(T); ff=mul(f,f)
    Q2=ad(s_(2*ga*I(n),mul(mul(f,ri),ad(ri,dlN,lt))),s_(-1,mul(mul(f,inv(T)),d(mul(f,T1)))),s_(2,mul(ff,mul(lt,lt))),s_(2,mul(ff,mul(dlN,lt))))
    same=(Q[:3]==Q2[:3])
    if br: Q=ad(Q,con(1))
    c=[[rnd() for _ in range(N)],[rnd() for _ in range(N)]]
    for i in range(5):
        u=c[i]; rh=ad(mul(ff,d(d(u))),s_(-1,mul(mul(ff,P),d(u))),s_(-1,mul(Q,u))); c.append(s_(I((i+2)*(i+1)),rh))
    X=lambda F:[F(u) for u in c]
    Kc=X(lambda u: s_(-2,mul(inv(A),ad(s_(n,mul(mul(r,f),d(u))),mul(ad(con(ga),s_(n,mul(mul(r,f),lt))),u)))))
    Hc=[ad(s_(-ga*I(n),mul(fi,u)),mul(r,d(k)),s_(-I(2*n),mul(mul(A,fi),k))) for u,k in zip(c,Kc)]
    Hb=[ad(h,mul(mul(r,mul(T2,inv(T1))),k)) for h,k in zip(Hc,Kc)]
    H1=[s_(i+1,mul(mul(r,fi),ad(c[i+1],Kc[i+1]))) for i in range(3)]
    rt=lambda G,w: (lambda Z:(Z[0][0],Z[1][0],Z[0][1],2*Z[2][0]%p,Z[1][1],2*Z[0][2]%p))([mul(w,z) for z in G[:3]])
    # sphere/flat/hyperbolic: s''=-kap s, s'^2+kap s^2=1
    while 1:
        if kap==0: s0,s1=rnd(),1
        else:                                                                # rational point: s=2x/(1+k x^2), s'=(1-k x^2)/(1+k x^2)
            x=rnd(); q=I(1+kap*x*x); s0=2*x*q%p; s1=(1-kap*x*x)*q%p
        break
    sj=(s0*s0%p,2*s0*s1%p,2*(s1*s1-kap*s0*s0)%p); S0,S1=rnd(),rnd(); S=(S0,S1,(-(n-1)*s1*I(s0)*S1-ga*S0)%p)
    ent=[(0,0,0,jet(D,{1:J2(s_(-1,f))})),(1,1,0,jet(D,{1:J2(fi)}))]; r2=mul(r,r)
    ent+=[(0,0,1,jet(D,{2:S},rt(Hb,f))),(0,1,1,jet(D,{2:S},rt(H1,con(1)))),(1,1,1,jet(D,{2:S},rt(Hc,fi)))]
    w={}; 
    for i in range(n):                                                       # dtheta^2 + s^2(dchi1^2+sin^2 chi1(...))
        ent.append((2+i,2+i,0,jet(D,{1:J2(r2),**w})))
        ww=dict(w); base=ww.pop(2,(1,0,0))
        prod=(base[0]*S[0]%p,(base[1]*S[0]+base[0]*S[1])%p,(base[2]*S[0]+2*base[1]*S[1]+base[0]*S[2])%p)
        ent.append((2+i,2+i,1,jet(D,{2:prod,**ww},rt(Kc,r2))))
        if i==0: w={2:sj}
        else:
            x=rnd(); q=I(1+x*x); a,b=2*x*q%p,(1-x*x)*q%p; w[2+i]=(a*a%p,2*a*b%p,2*(b*b-a*a)%p)
    e=EGB(*assemble(D,ent),n*(n+1)*I(2)*lam%p,alp)
    return same,not e[0].any(),not e[1].any()
def tensor(n,kap,seed,br=0):
    R=random.Random(seed); rnd=lambda:R.randrange(2,p-2); alp=rnd(); al=(n-1)*(n-2)*alp%p; D=n+2
    r,mu,lam,T,f=background(n,kap,rnd,al); T1=d(T); lT=mul(d(T1),inv(T1)); k=rnd(); ga=k if kap==0 else 6   # K=0: gamma=k (k plays k^2)
    a=[rnd() for _ in range(3)]+[0]*(N-3); b=[rnd() for _ in range(3)]+[0]*(N-3); ff=mul(f,f)
    rh=(ff[0]*2*a[2]+(ff[0]*lT[0]+2*ff[0]*I(r[0])+f[0]*d(f)[0])*a[1]-(2*kap+ga+br)*f[0]*I((n-2)*r[0])*lT[0]*a[0])%p
    r2=mul(r,r); Z=[mul(r2,a),mul(r2,b),s_(I(2),con(rh*r2[0]))]; rt=(Z[0][0],Z[1][0],Z[0][1],2*Z[2][0]%p,Z[1][1],2*Z[0][2]%p)
    ent=[(0,0,0,jet(D,{1:J2(s_(-1,f))})),(1,1,0,jet(D,{1:J2(inv(f))}))]; q4=I(4)
    if kap==0:
        for i in range(n): ent.append((2+i,2+i,0,jet(D,{1:J2(r2)})))
        c0,c1=rnd(),rnd(); ent.append((2,3,1,jet(D,{4:(c0,c1,-k*c0%p)},rt)))
    else:                                                                    # unit S^3 = (s1^2+s2^2+s3^2)/4, h=(s1^2-s2^2)/4, Euler angles th,ph,ps = 2,3,4
        x=rnd(); q=I(1+x*x); st,ct=2*x*q%p,(1-x*x)*q%p; x=rnd(); q=I(1+x*x); S,C=2*x*q%p,(1-x*x)*q%p
        for i in (2,3,4): ent.append((i,i,0,jet(D,{1:J2(s_(q4,r2))})))
        ent.append((3,4,0,jet(D,{1:J2(s_(q4,r2)),2:(ct,-st%p,-ct%p)}))); rt=tuple(q4*z%p for z in rt)
        cj=(C,-2*S%p,-4*C%p); sj=(S,2*C%p,-4*S%p); s2=(st*st%p,2*st*ct%p,2*(ct*ct-st*st)%p); m=lambda t:tuple(-z%p for z in t)
        ent+=[(2,2,1,jet(D,{4:cj},rt)),(3,3,1,jet(D,{4:m(cj),2:s2},rt)),(2,3,1,jet(D,{4:sj,2:(st,ct,-st%p)},rt))]
    e=EGB(*assemble(D,ent),n*(n+1)*I(2)*lam%p,alp)
    return not e[0].any(),not e[1].any()
if __name__ == '__main__':
    good = bad = tot = 0
    for n in (3, 4):
        for kap in (1, 0, -1):
            for seed in (1, 2):
                x = scalar(n, kap, seed); tot += 1; good += all(x)
            y = scalar(n, kap, 3, 1); bad += y[2]                               # potential changed by one: background still fine
            assert y[1]
    print('scalar equation, D = 5 and 6, K = 1, 0, -1, any eigenvalue: all components vanish in', good, 'of', tot, 'cases')
    e = scalar(3, 1, 5, 0, True); print('scalar equation, Einstein gravity, D = 5:', all(e))
    tg = tt = 0
    for n, kap in ((3, 0), (4, 0), (3, 1)):
        for seed in (1, 2): x = tensor(n, kap, seed); tt += 1; tg += all(x)
        y = tensor(n, kap, 3, 1); bad += y[1]; assert y[0]
    print('tensor equation, (D, K) = (5,0), (6,0), (5,1): all components vanish in', tg, 'of', tt, 'cases')
    print('controls (potential or eigenvalue changed by one), accepted:', bad, 'of 9')
    assert good == tot and tg == tt and all(e) and bad == 0
    print('RESULT ALL CHECKS PASSED')
