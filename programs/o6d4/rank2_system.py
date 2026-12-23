"""Lemma 26: the algebra, the fields and the system of rank2.eq, as polynomial identities over Q in the letters, for the three choices of the signs of k and g.
1. The brackets satisfy the Jacobi identity and (m6alg) with Q=diag(0,-k p n2,-g p n3).   2. The base relations are combinations of the residuals of program A.
3. Every line of rank2.eq is a combination of the base relations, multiplied by letters.   Control: lines with one changed coefficient are not."""
import os,re,sys
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(HERE)); from equations_a import residuals,Alg
NM=['p','m','n','k','g','u','v','x1','x2','x3','be','O','L','T','h']; CTX=fmpq_mpoly_ctx.get(tuple(NM),Ordering.degrevlex); X=dict(zip(NM,CTX.gens())); one=X['p']*0+1
def rank(pp):
    ms={}; rows=[[(ms.setdefault(z,len(ms)),c) for z,c in q.terms()] for q in pp]; M=fmpq_mat(len(pp),max(1,len(ms)))
    for i,r in enumerate(rows):
        for j,c in r: M[i,j]=c
    return M.rank()
def inspan(t,gens): return t==0 or rank(gens+[t])==rank(gens)
LINES=[l.split(None,1) for l in open(HERE+'/rank2.eq') if l.strip() and l[0]!='#']; res=[]
for sk,sg in ((1,1),(1,-1),(-1,1)):
    p,m,n,k,g,u_,v,x1,x2,x3,be,O,L,T,h=(X[z] for z in NM); ks,gs=sk*k,sg*g; u=u_; a,b,c,K,G,y=p*p,m*m,n*n,k*k,g*g,be*be
    f={(2,4,5):m,(3,4,6):n,(1,5,6):p,(2,5,6):u,(6,1,5):ks*m,(4,1,5):ks*u,(4,2,5):-ks*p,(5,1,6):-gs*n,(4,3,6):-gs*p,(3,1,2):ks*n,(2,1,3):-gs*m}; A=Alg(6,f)
    br=lambda P,Q_: {i:sum((A.F.get((i,j,l),0)*P[j]*Q_[l] for j in P for l in Q_),0*p) for i in range(1,7)}; E={1:br({5:one},{6:one}),2:br({6:one},{4:one}),3:br({4:one},{5:one})}; Q={1:0*p,2:-ks*p*m,3:-gs*p*n}
    eps=lambda i,j,l: (i-j)*(j-l)*(l-i)//2; alg=all(z==0 for z in A.jacobi()+A.trace())
    for s in (1,2,3):
        for l in (1,2,3):
            r=br(E[s],{3+l:one}); alg&=all(r[3+q]==eps(s,q,l)*Q[l] for q in (1,2,3)) and all(r[q]==0 for q in (1,2,3))
            r=br(E[s],E[l]); alg&=all(r[i]==-sum(eps(s,l,q)*Q[q]*E[q][i] for q in (1,2,3)) for i in range(1,7))
    R=a*x1+b*x2-c*x3+u*be; S=a*x1-b*x2+c*x3; om=a*x1+b*x2+c*x3+u*be; t=h+om; Vv=h-K*R; W=4*L-T-O*O; Xx=be*n*x3-O
    F2={(1,4):p*x1,(2,4):be,(2,6):m*x2,(3,5):-n*x3}; H=A.d(F2); H[(4,5,6)]=H.get((4,5,6),0)+t; H={q:z for q,z in H.items() if z!=0}; shape=H=={(4,5,6):h,(1,2,5):-ks*R,(1,3,6):-gs*S,(1,3,4):gs*be*m,(2,3,6):-gs*be*p}
    r=residuals(6,4,f,L*one,H,{0:{():one},2:F2,4:{(2,3,4,5):O},6:{}},[(6,{(1,1):1,(2,2):1,(3,3):1},'O6',t),(4,{(5,5):1},'D4',-T)],fmpq(1,2)); r[('BI',4,5,6)]=r.get(('BI',4,5,6),0)+t; q=('BI',1,2,3,4,6); r[q]=r.get(q,0)+T
    e=lambda *q: r.get(q,0*p); D=[e('E',i,i) for i in range(1,7)]+[r['L1'],r['L2']]
    U1=x1-(Vv-G*S); U2=x2-(Vv+G*S); U3=n*(x3-(h+K*R-G*S))+be*O; U4=be*(1+G*(a+b))-u*Vv+n*x3*O; U5=u*(1+K)-be*Vv; U6=T-gs*n*Xx; U7=O*Xx-T+4*L
    TR=1-h*h-(6*L+T+O*O+K*R*R+G*S*S+y*G*(a+b)); TD=t-(1+4*L+T+O*O+y+a*x1**2+b*x2**2+c*x3**2); J=ks*gs*m*n; X2,X3=ks*p*m,gs*p*n
    Z2=K*(a+b+c+u*u+R*R)-2*L-2*X2-2*J; Z3=G*((a+b)*(1+y)+c+S*S)-4*L+T-2*X3-2*J; Q1=a*(1-x1**2+K+G*(1+y))-8*L-2*X2-2*X3; Q2=b*(1-x2**2+K+G*(1+y))-8*L-2*X2-2*J; Q3=c*(1-x3**2+K+G)-6*L-O*O-2*X3-2*J
    base=[inspan(p*U1,[e('eH',1,4)]),inspan(m*U2,[e('eH',2,6)]),inspan(U3,[e('eH',3,5)]),inspan(U4,[e('eH',2,4)]),inspan(p*U5,[e('E',1,2),be*e('eH',1,4)]),inspan(U6,[e('BI',1,2,3,4,6)]),
          inspan(U7,D+[be*U4,u*U5]),inspan(TR,D),inspan(TD,D)]+[inspan(z,D) for z in (Z2,Z3,Q1,Q2,Q3)]
    # from here on u = v beta (beta is not zero by Lemma 27); U5 = beta (v (1+K) - V)
    sb=lambda q: q.compose(*[v*be if z=='u' else X[z] for z in NM],ctx=CTX); gens=[sb(q) for q in (TR,TD,Z2,Z3,Q1,Q2,Q3,U1,U2,U7,a*x1*U1,b*x2*U2,n*x3*U3,be*U4,u*U5,O*U6,gs*n*U7,(W-be*O*n*x3)*U7)]+[v*(1+K)-sb(Vv)]; R,S,t=sb(R),sb(S),sb(t)
    env=dict(k=k,g=g,p=p,m=m,n=n,v=v,x1=x1,x2=x2,x3=x3,L=L,T=T,sk=sk,sg=sg,y=y,e=1-h,t=t,R=R,S=S,W=W,o=-sg*O); ev=lambda s: one*eval(s.replace('^','**'),{},env)
    good=[(nm,inspan(ev(s),gens)) for nm,s in LINES]; ctl=[]
    for nm,s in LINES:                                                   # control: the first coefficient 2, 4, 6, 8, 12 or 18 of the line is increased by one
        w=re.sub(r'(?<![\^\w])(\d+)\*',lambda z:'%d*'%(int(z.group(1))+1),s,count=1)
        if w!=s: ctl.append(inspan(ev(w),gens))
    print('signs %+d %+d: algebra %s, form of H %s, base relations %s, lines proved %d of %d%s, changed lines rejected %d of %d'%(sk,sg,alg,shape,all(base),sum(z for _,z in good),len(good),' '.join(['']+[q for q,z in good if not z]),sum(not z for z in ctl),len(ctl)),flush=True)
    res.append(alg and shape and all(base) and all(z for _,z in good) and len(ctl)>8 and not any(ctl))
print('RESULT algebra, base relations and all %d lines proved over Q for the three sign cases, changed lines rejected: %s'%(len(LINES),all(res)))
