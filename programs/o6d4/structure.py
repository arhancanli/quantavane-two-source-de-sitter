"""Theorem 22, exact fractions at random points off the solution set, ranks 0 to 3 of Q.  t is defined by the first trace equation; all other equations are violated.  Checked:
(1) the brackets given by Q satisfy the Jacobi identity and are unimodular; the Bianchi identities in matrix form;  (2) the two sums of the Ricci tensor used in the proof, and the formula for tr Q;
(3) the flux equation of F4 in matrix form;  (4) for M with M^T Q + Q M = 0: delta is a derivation, tr(delta Ric) = 0, and the identity (c) with all terms from violated equations."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from matrix_form import *
random.seed(22); h2=Fr(1,2); R6=range(1,7); sq=lambda X:EA.ip(X,X); res=[]; count={}
def null(A,n):
    A=[r[:] for r in A]; piv=[]; rk=0
    for c in range(n):
        p=next((r for r in range(rk,len(A)) if A[r][c]!=0),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; A[rk]=[v/A[rk][c] for v in A[rk]]; piv.append(c)
        for r in range(len(A)):
            if r!=rk and A[r][c]!=0: f_=A[r][c]; A[r]=[x-f_*y for x,y in zip(A[r],A[rk])]
        rk+=1
    out=[]
    for c in range(n):
        if c not in piv: v=[Fr(0)]*n; v[c]=Fr(1); [v.__setitem__(p,-A[i][c]) for i,p in enumerate(piv)]; out.append(v)
    return out
def ok(name,x): count[name]=count.get(name,0)+1; res.append(bool(x)); x or print('FAILED',name)
for rk in (0,1,1,2,2,3,3):
    V=mat(); q=[rnd() if i<rk else Fr(0) for i in r3]; Q=mm(tp(V),mm([[q[i]*(i==j) for j in r3] for i in r3],V)); B=[[rnd() if j>i else abs(rnd()) if i==j else Fr(0) for j in r3] for i in r3]; P=mm(tp(B),B); D=B[0][0]*B[1][1]*B[2][2]; dP=D*D; Pi=inv3(P)
    phi,chi,f6,F0,T,L=mat(),mat(),rnd(),rnd(),rnd(),rnd(); a,b=rnd(),rnd(); s=1+a*a+b*b; d=[2*a/s,2*b/s,(a*a+b*b-1)/s]
    _,_,Fs,_,_=fields(B,Q,phi,chi,f6,F0,Fr(1)); F2q=[sq(EA.form(Fs[i])) for i in (0,2,4,6)]; t=4*L+T+sum(F2q); f,H,Fs,Hm,h=fields(B,Q,phi,chi,f6,F0,t); src=sources(t,T,d); H=EA.form(H); Fs={i:EA.form(F) for i,F in Fs.items()}
    A=EA.Alg(6,f); out=EA.residuals(6,4,f,L,H,Fs,src,h2); E,Ric=einstein(f,H,Fs,src,h2); chi0=lc((1,chi),(1/F0,cof(phi))); G=lc((1/dP,mm(chi,P))); Gt=lc((1,G),(f6/(F0*dP),phi)); e,ek,Z,Y=basis(inv3(B)); f0sq,n2,n4,n6=F2q; hp=sq(H)-h*h; dil=f0sq-6*L-T-sq(H)-n4-2*n6
    ok('Jacobi, unimodular, dH=0',all(v==0 for K,v in out.items() if K[0] in ('J','tr','dH')))
    ok('F2 Bianchi',all(v==(t if K==('BI',4,5,6) else 0) for K,v in out.items() if K[0]=='BI' and len(K)==4))
    X=mm(Q,chi0); y=[sum(eps(l,p,r)*X[p][r] for p in r3 for r in r3) for l in r3]; ok('F4 Bianchi',[out.get(('BI',1,2,3,5,6),0),-out.get(('BI',1,2,3,4,6),0),out.get(('BI',1,2,3,4,5),0)]==[v/D for v in y])
    ok('sum of Ric over g1',sum(Ric[i,i] for i in (4,5,6))==-tr(P)-2*tr(Q))
    rhs=lambda i:Ric[i,i]-E[i,i]; ok('right side on g0',all(rhs(i)==L+T/2+h2*sq(EA.contr(i,H))+h2*sum(sq(EA.contr(i,F)) for j,F in Fs.items() if j) for i in (1,2,3)))
    ok('right side on g1',sum(rhs(i) for i in (4,5,6))==-12*L-2*T-hp-n2-2*n4-3*n6-Fr(3,2)*dil)
    om=EA.form(lin(P,e,ek)); ok('formula for tr Q',-2*tr(Q)==2*L+T+sq(EA.add(Fs[2],om,-1))+(F0+h)**2+n4+n6+sum(E[i,i] for i in (4,5,6))-h2*dil)
    S4=lc((1,mm(Gt,Q)),(1,tp(mm(Gt,Q))),(-tr(Gt),Q)); eqC=lambda C:EA.ip(A.d(C),Fs[4])-EA.ip(EA.wedge(H,C),Fs[6])
    ok('F4 equation',all(eqC(EA.wedge(Z[n],ek[k]))==S4[k][n] for n in r3 for k in r3) and eqC(EA.wedge(EA.wedge(ek[0],ek[1]),ek[2]))==-tr(Gt)+t*f6/(F0*dP))
    N=null([[(Q[k][j]*(l==i)+Q[i][k]*(l==j)) for k in r3 for l in r3] for i in r3 for j in r3],9); M=[[Fr(0)]*3 for _ in r3]
    for v in N: c=rnd(); M=lc((1,M),(c,[v[0:3],v[3:6],v[6:9]]))
    mu=tr(M); K0=mm(B,mm(lc((mu,I),(-1,tp(M))),inv3(B))); dl=[[Fr(0)]*6 for _ in range(6)]
    for i in r3:
        for j in r3: dl[i][j]=K0[i][j]; dl[i+3][j+3]=M[i][j]
    br=lambda u,v:[sum(A.F.get((a_,b_,c_),0)*u[b_-1]*v[c_-1] for b_ in R6 for c_ in R6) for a_ in R6]; ap=lambda v:[sum(dl[i][j]*v[j] for j in range(6)) for i in range(6)]; un=lambda i:[Fr(int(i==j)) for j in R6]
    ok('derivation',all([x+y_ for x,y_ in zip(br(ap(un(i)),un(j)),br(un(i),ap(un(j))))]==ap(br(un(i),un(j))) for i in R6 for j in R6)); ok('tr(delta Ric)=0',sum(dl[i-1][j-1]*Ric[i,j] for i in R6 for j in R6)==0)
    def act(X_):
        o={}
        for i in R6:
            for j in R6:
                if dl[i-1][j-1]!=0: o=EA.add(o,EA.wedge({(j,):dl[i-1][j-1]},EA.contr(i,X_)))
        return o
    beta={K:v/F0 for K,v in EA.add(act(Fs[2]),Fs[2],-mu).items()}; X4=EA.add(Fs[4],EA.wedge(Fs[2],Fs[2]),-1/(2*F0)); DX=EA.add(act(X4),X4,-2*mu); com=lc((1,mm(chi0,M)),(-1,mm(M,chi0))); ok('action on F4',all(v==0 for v in EA.add(DX,EA.form(lin(com,Z,Y)),-1).values()))
    left=sum(Gt[i][j]*com[i][j] for i in r3 for j in r3); heq=EA.ip(A.d(beta),H)+sum(EA.ip(EA.wedge(beta,Fs[i]),Fs[i+2]) for i in (0,2,4)); right=4*L*mu+T*(dot(d,vec(M,d))-mu)
    ok('identity (c)',left==right+mu*dil-2*sum(dl[i-1][j-1]*E[i,j] for i in R6 for j in R6)-heq); print('rank',rk,'freedom of M',len(N),'tr M',mu,'left side of (c)',str(left)[:40])
print(' | '.join('%s %d'%i for i in count.items())); print('RESULT Theorem 22, %d exact checks at random points of rank 0 to 3, all true: %s'%(len(res),all(res)))
