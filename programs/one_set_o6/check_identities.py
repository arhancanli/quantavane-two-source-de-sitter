"""Exact check (fractions, random points) of the formulas of the section on O6-planes without symmetry, starting from the ten-dimensional equations. Python standard library only.
usage: python check_identities.py [REGION ...] [--seed N] [--points K]     REGION: P, M, N (default: all three)
At a random point of the region (metric, brackets, F2, t, Lambda, rho; F4 is the solution of its own equation) the program computes the six-dimensional Lie algebra, its Ricci tensor,
the exterior derivative and all norms in the basis e_1,e_2,e_3,E^1,E^2,E^3, which is not orthonormal, and compares: the contracted equations for each axis with the sum of the closed
forms; the weighted sum of the three with the formula in the letters x, m, h, y; the trace relations; the formulas for C_rho, for the H-part and for E1; and the formulas in the two corner
lemmas. The equations are not solved: the identities hold for every metric and every F2.
Exit code 0 if everything agrees. Last line: RESULT ok N bad 0."""
import sys,random,itertools,argparse
from fractions import Fraction as Fr
ap=argparse.ArgumentParser(); ap.add_argument('region',nargs='*',default=[]); ap.add_argument('--seed',type=int,default=1); ap.add_argument('--points',type=int,default=1); A_=ap.parse_args()
COUNT={}
def ok(name,v): c=COUNT.setdefault(name,[0,0]); c[0 if v else 1]+=1
R3=range(3); N6=range(6); CYC=((0,1,2),(1,2,0),(2,0,1))
def lc(i,j,k): return (i-j)*(j-k)*(k-i)//2
def inv(M):
    n=len(M); A=[list(map(Fr,r))+[Fr(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; v=A[c][c]; A[c]=[a/v for a in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    return [r[n:] for r in A]
def det3(M): return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3]) for i in R3)
# ---------- forms: dictionaries {sorted tuple of indices: coefficient}
def srt(t):
    if len(set(t))<len(t): return 0,None
    s=1; t=list(t)
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    return s,tuple(t)
def lin(*L):
    o={}
    for c,F in L:
        for k,v in F.items(): o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if v}
def wedge(A,B):
    o={}
    for a,u in A.items():
        for b,v in B.items():
            s,k=srt(a+b)
            if s: o[k]=o.get(k,0)+s*u*v
    return {k:v for k,v in o.items() if v}
def point(reg,rnd):
    rq=lambda a=9,b=5:Fr(rnd.randint(1,a),rnd.randint(1,b))*rnd.choice([1,-1]); rp=lambda a=9,b=5:Fr(rnd.randint(1,a),rnd.randint(1,b)); ep=-1 if reg=='N' else 1
    while 1:
        x=[rp(9,9) for _ in R3]
        if reg=='M': x[0]=-(1+x[1]+x[2]+rp(9,9))
        S=sum(x)
        if reg!='N' or S<1: break
    c=[1/a for a in x]; p=[a+ep for a in c]; u=[rp() for _ in R3]; q=[rq() for _ in R3]; e=S/(1+ep*S)
    P=[[p[i]*u[i]**2 if i==j else ep*u[i]*u[j] for j in R3] for i in R3]; D=det3(P); U2=(u[0]*u[1]*u[2])**2
    ok('P positive; det P = |Pi| c1 c2 c3 (1+eps S)',D>0 and all(P[i][i]>0 for i in R3) and P[0][0]*P[1][1]>P[0][1]**2 and D==U2*c[0]*c[1]*c[2]*(1+ep*S))
    b=[[rq() for _ in R3] for _ in R3]; t=rp(); La=rq(); rho=rp(); Q=[[q[i] if i==j else Fr(0) for j in R3] for i in R3]
    # ------ the Lie algebra, indices 0,1,2 = e_i and 3,4,5 = E^k
    C={}
    def put(a,b_,v):
        for m,val in v.items():
            if val: C[a,b_,m]=C.get((a,b_,m),0)+val; C[b_,a,m]=C.get((b_,a,m),0)-val
    for i,j,k in CYC: put(i,j,{3+k:Fr(1)})
    for k in R3:
        for l in R3: put(3+k,l,{m:sum(lc(k,m,z)*Q[z][l] for z in R3) for m in R3})
    for k,l,_ in CYC: put(3+k,3+l,{3+n:-sum(lc(k,l,z)*Q[z][n] for z in R3) for n in R3})
    f=lambda a,b_,m:C.get((a,b_,m),0)
    ok('Jacobi identity, unimodular',all(sum(f(a,b_,n)*f(n,d,m)+f(b_,d,n)*f(n,a,m)+f(d,a,n)*f(n,b_,m) for n in N6)==0 for a,b_,d in itertools.combinations(N6,3) for m in N6) and all(sum(f(a,m,m) for m in N6)==0 for a in N6))
    g=[[Fr(i==j) if i<3 and j<3 else (P[i-3][j-3] if i>2 and j>2 else Fr(0)) for j in N6] for i in N6]; gi=inv(g)
    br=[[[f(a,b_,m) for m in N6] for b_ in N6] for a in N6]; low=[[[sum(g[m][n]*br[a][b_][n] for n in N6) for m in N6] for b_ in N6] for a in N6]
    up=[[[sum(gi[a][y]*gi[b_][z]*low[y][z][m] for y in N6 for z in N6 if gi[a][y] and gi[b_][z]) for m in N6] for b_ in N6] for a in N6]; Ric=[[Fr(0)]*6 for _ in N6]
    for a in N6:
        for b_ in N6:
            s1=sum(gi[m][n]*br[a][m][k]*low[b_][n][k] for m in N6 for n in N6 if gi[m][n] for k in N6); s2=sum(br[a][m][n]*br[b_][n][m] for m in N6 for n in N6); s3=sum(up[m][n][a]*low[m][n][b_] for m in N6 for n in N6); Ric[a][b_]=-Fr(1,2)*s1-Fr(1,2)*s2+Fr(1,4)*s3
    de=[{(m,n):-f(m,n,a) for m in N6 for n in range(m+1,6) if f(m,n,a)} for a in N6]
    def d(F): return lin(*[((-1)**i*v,wedge(wedge({k[:i]:1},de[a]),{k[i+1:]:1})) for k,v in F.items() for i,a in enumerate(k)])
    def full(F): return {tuple(k[i] for i in pm):srt(pm)[0]*v for k,v in F.items() for pm in itertools.permutations(range(len(k)))}
    def raised(F):
        o=full(F)
        for pos in range(len(next(iter(F)))):
            n={}
            for k,v in o.items():
                for a in N6:
                    if gi[a][k[pos]]: kk=k[:pos]+(a,)+k[pos+1:]; n[kk]=n.get(kk,0)+v*gi[a][k[pos]]
            o=n
        return o
    ip=lambda F,G:sum(v*G.get(k,0) for k,v in F.items())
    def contr(F):      # <i^a F,i^b F>, indices up
        U=raised(F); fac=1
        for i in range(1,len(next(iter(F)))): fac*=i
        M=[[Fr(0)]*6 for _ in N6]
        for k,v in full(F).items():
            for a in N6:
                z=U.get((a,)+k[1:],0)
                if z: M[a][k[0]]+=z*v/fac
        return [[sum(M[a][m]*gi[m][b_] for m in N6) for b_ in N6] for a in N6]
    two=lambda M:{(i,3+k):M[i][k] for i in R3 for k in R3 if M[i][k]}
    # ------ the fluxes, F0 = 1: H = d F2 - t vol_perp, F4 = F2^F2/2 + closed part, with the closed part fixed by the F4 equation
    F2=two(b); H=lin((1,d(F2)),(-t,{(0,1,2):Fr(1)})); base=lin((Fr(1,2),wedge(F2,F2))); Cs=[{(i,j,3+k):Fr(1)} for i in R3 for j in range(i+1,3) for k in R3]+[{(3,4,5):Fr(1)}]
    dC=[d(a) for a in Cs]; dU=[raised(a) if a else {} for a in dC]; bU=raised(base); n=len(Cs); G=[[ip(a,z) for z in dU]+[-ip(a,bU)] for a in dC]; piv=[]; r=0
    for col in range(n):
        z=next((i for i in range(r,n) if G[i][col]!=0),None)
        if z is None: continue
        G[r],G[z]=G[z],G[r]; v=G[r][col]; G[r]=[a/v for a in G[r]]
        for i in range(n):
            if i!=r and G[i][col]!=0: w_=G[i][col]; G[i]=[a-w_*y for a,y in zip(G[i],G[r])]
        piv.append(col); r+=1
    sol=[Fr(0)]*n
    for i,col in enumerate(piv): sol[col]=G[i][n]
    F4=lin((1,base),*[(s,a) for s,a in zip(sol,dC)]); ok('Bianchi identities of H and F4, F4 equation',d(H)=={} and lin((1,d(F4)),(-1,wedge(H,F2)))=={} and all(G[i][n]==0 for i in range(r,n)))
    HU,F2U,F4U=raised(H),raised(F2),raised(F4); h=H.get((0,1,2),Fr(0)); beta=ip(F2,F2U); f2=ip(F4,F4U); H2=ip(H,HU); trb=sum(b[i][i] for i in R3)
    RU=[[sum(gi[a][m]*Ric[m][n]*gi[n][b_] for m in N6 for n in N6 if gi[a][m] and gi[n][b_]) for b_ in N6] for a in N6]; c3,c2,c4=contr(H),contr(F2),contr(F4)
    E=[[RU[a][b_]-(c3[a][b_]+c2[a][b_]+c4[a][b_])/2-La*gi[a][b_] for b_ in N6] for a in N6]          # Einstein equations along g_0
    def Heq(be): z=wedge(be,F2); return ip(d(be),HU)+ip(be,F2U)+(ip(z,F4U) if z else 0)
    # ------ letters of the paper
    Pi_=inv(P); NN=[[sum(b[a][m]*Pi_[m][k] for m in R3) for k in R3] for a in R3]; Hm=[[trb*Q[j][n]-b[j][n]*q[n]-q[j]*b[n][j] for n in R3] for j in R3]
    dual={(1,2):0,(0,2):1,(0,1):2}; sg={(1,2):1,(0,2):-1,(0,1):1}; chi=[[Fr(0)]*3 for _ in R3]
    for k,v in F4.items(): a=k[:2]; b_=(k[2]-3,k[3]-3); chi[dual[a]][dual[b_]]=v*sg[a]*sg[b_]
    Y=[[-sum(chi[a][s]*P[s][k] for s in R3)/D for k in R3] for a in R3]; W=[[Y[a][k]/q[a] for k in R3] for a in R3]; w=[Fr(sum(lc(k,n,l)*W[k][n] for k in R3 for n in R3),2) for l in R3]
    ok('F4 equation: chi P/det P = -Q[w]',all(W[a][k]==-W[k][a] for a in R3 for k in R3)); Z=lambda i,j:sum(lc(i,a,m)*lc(j,s,z)*P[a][s]*P[m][z] for a in R3 for m in R3 for s in R3 for z in R3)*Fr(1,2)
    th=[q[j]**2+q[k]**2-6*q[j]*q[k] for i,j,k in CYC]; T=sum(P[i][i]*q[i] for i in R3); K=(sum(th[i]*Z(i,i) for i in R3)+T*T)/(2*D); trP=sum(P[i][i] for i in R3)
    ok('sum of Ric over g_0 = trP/2-K, over g_1 = -trP-2trQ',sum(P[a][k]*RU[3+a][3+k] for a in R3 for k in R3)==trP/2-K and sum(RU[a][a] for a in R3)==-trP-2*sum(q))
    ok('H equation contracted with F2',Heq(F2)==H2+t*h+beta+2*f2 and h==trb-t); dif=two([[b[i][k]-P[i][k] for k in R3] for i in R3]); ok('|F2-omega|^2',ip(dif,raised(dif))==beta-2*trb+trP)
    # ------ the identity for one axis
    con=[]; YH=[[sum(Hm[a][s]*P[s][k] for s in R3)/D for k in R3] for a in R3]
    for i,j,k in CYC:
        odd=lambda M:[[M[a][y] if (a==i)!=(y==i) else Fr(0) for y in R3] for a in R3]; dP,db=odd(P),odd(b); con.append(sum(E[3+a][3+y]*dP[a][y] for a in R3 for y in R3)+Heq(two(db)))
        De=Z(i,i); mv=(P[i][i]*De-D)/D      # mu/(P_ii-mu)
        def rows(Yv): return P[i][i]*(P[k][k]*Yv[i][j]**2+P[j][j]*Yv[i][k]**2-2*P[j][k]*Yv[i][j]*Yv[i][k])+sum(De*Yv[a][i]**2+(P[i][k]*Yv[a][j]-P[i][j]*Yv[a][k])**2 for a in (j,k))
        RB=P[j][j]*NN[i][j]**2+P[k][k]*NN[i][k]**2+2*P[j][k]*NN[i][j]*NN[i][k]+P[i][i]*(NN[j][i]**2+NN[k][i]**2); RK=2*K*mv-(th[j]*P[i][k]**2+th[k]*P[i][j]**2)/D; RL=2*La*mv; RH=rows(YH); RF=rows(Y)
        RF2=q[i]**2*P[i][i]*(P[k][k]*w[k]**2+P[j][j]*w[j]**2+2*P[j][k]*w[j]*w[k])+De*(q[j]**2*w[k]**2+q[k]**2*w[j]**2)+w[i]**2*(q[j]**2*P[i][j]**2+q[k]**2*P[i][k]**2); Ti=2*w[i]*(q[j]*b[i][j]*b[k][i]-q[k]*b[i][k]*b[j][i])
        ok('axis identity',con[-1]==RB+RK+RL+RH+RF+Ti and RF==RF2); ok('without T it fails where T is not 0 (control)',Ti==0 or con[-1]!=RB+RK+RL+RH+RF); ok('parts not negative',min(RB,RK,RH,RF,mv)>=0)
        P2=[[P[j][j],P[j][k]],[P[j][k],P[k][k]]]; nu_=[(P[k][k]*P[i][j]-P[j][k]*P[i][k])/De,(P[j][j]*P[i][k]-P[j][k]*P[i][j])/De]; mu=nu_[0]*P[i][j]+nu_[1]*P[i][k]; rr=(q[k]*nu_[0]**2+q[j]*nu_[1]**2)*De/mu; ta=P[j][j]*q[j]+P[k][k]*q[k]; dl=De*q[j]*q[k]
        RN=((q[j]-q[k])**2*mu+P[i][i]*((q[k]-q[i])**2*nu_[0]**2+(q[i]-q[j])**2*nu_[1]**2))/(P[i][i]-mu)**2
        ok('curvature part as squares',RK==RN+2*De*mu/D**2*((P[i][i]*q[i]+ta-2*rr)**2/2+2*(ta*rr-rr*rr-dl)) and ta*rr-rr*rr-dl>=0)
    # ------ the weighted sum in the letters x, m, h, y
    r_=[1+ep*a for a in x]; bh=[[b[a][k]/u[k] for k in R3] for a in R3]; m=[[NN[a][k]*u[k]/x[k] for k in R3] for a in R3]; hh=[ep*bh[k][k]/p[k] for k in R3]
    y=[[q[a]*w[k]*u[a]*u[k]/x[k] for k in R3] for a in R3]
    def nu(k,i): j=3-i-k; return ((1+ep*(x[i]+x[k]))*m[k][i]+ep*x[j]*m[k][j])/r_[k]
    def Sk(k,a): i,j=(k+1)%3,(k+2)%3; return x[i]*(1+ep*(x[i]+x[k]))*a[i]**2+x[j]*(1+ep*(x[j]+x[k]))*a[j]**2+2*ep*x[i]*x[j]*a[i]*a[j]
    AA=sum(((x[i]+x[k])*r_[i]*m[k][i]**2+(x[j]+x[k])*r_[j]*m[k][j]**2+2*ep*x[i]*x[j]*m[k][i]*m[k][j])/x[k] for i,j,k in CYC); FF=sum(Sk(a,y[a])/x[a] for a in R3)
    BB=sum(x[j]*(r_[i]*r_[j]/x[i]**2+1+(1+ep*(x[i]+x[j]))/(x[i]*x[k]))*y[i][j]**2+x[k]*(r_[i]*r_[k]/x[i]**2+1+(1+ep*(x[i]+x[k]))/(x[i]*x[j]))*y[i][k]**2+2*ep*r_[i]*x[j]*x[k]/x[i]**2*y[i][j]*y[i][k] for i,j,k in CYC)
    E1=2*sum(r_[k]*y[i][k]*(nu(j,k)*nu(k,i)+hh[j]*nu(k,i)+hh[k]*(m[j][k]-m[j][i]))-r_[j]*y[i][j]*(nu(k,j)*nu(j,i)+hh[k]*nu(j,i)+hh[j]*(m[k][j]-m[k][i])) for i,j,k in CYC)
    E1b=2*sum(w[i]*(q[j]*(p[i]*b[i][j]*b[k][i]-ep*b[i][i]*b[k][j])-q[k]*(p[i]*b[i][k]*b[j][i]-ep*b[i][i]*b[j][k])) for i,j,k in CYC); ok('E1: the two formulas',E1==E1b)
    ok('b = nu+h, norms of F2 and F4',all(bh[k][i]==nu(k,i)+hh[k] for k in R3 for i in R3 if i!=k) and FF==f2 and sum(p[k]*hh[k]**2+Sk(k,m[k])/r_[k] for k in R3)==beta)
    al=2*e-rho; Cr=al*T*T
    for i,j,k in CYC: Cr+=al*p[j]*p[k]*(1+ep*(x[j]+x[k])-(x[j]+x[k])/al)/(r_[j]*r_[k])*u[j]**2*u[k]**2*th[i]
    Cr/=D; hu=[[Hm[a][l]*u[l] for l in R3] for a in R3]; HF=Fr(0)
    for a in R3:
        l,n=(a+1)%3,(a+2)%3; TT={(a,a):2*e*p[a],(a,l):ep*(2*e+c[a]+c[l]),(a,n):ep*(2*e+c[a]+c[n]),(l,l):p[l]*(2*e+c[a]+c[l]),(n,n):p[n]*(2*e+c[a]+c[n]),(l,n):ep*(2*e+sum(c))}; HF+=sum((1 if s==z else 2)*v*hu[a][s]*hu[a][z] for (s,z),v in TT.items())
    HF/=D; L_=sum(c[i]*con[i] for i in R3); Rh=Cr+2*rho*K+AA+BB-2*ep*f2+E1+4*La*e+HF
    ok('weighted sum = formula in the last letters',L_==Rh); ok('it fails without E1, or with the other sign of |F4|^2 (controls)',L_!=Rh-E1 and L_!=Rh+4*ep*f2)
def corners(rnd,n):
    q=lambda:Fr(rnd.randint(1,99),rnd.randint(1,99))*Fr(10)**rnd.choice([-3,-1,0,0,1,3])
    for _ in range(n):
        z=[q() for _ in range(4)]; x=[a/sum(z) for a in z[1:]]; S=sum(x); T=1-S; e2=x[0]*x[1]+x[1]*x[2]+x[2]*x[0]; e3=x[0]*x[1]*x[2]; r=[1-a for a in x]; RR=r[0]*r[1]*r[2]
        for c in (Fr(4,3),Fr(14,9)):
            a=T/(c*S); k=[(1-(S-x[i])-(S-x[i])*a)/(RR/r[i]) for i in R3]; st=sum(k)-2; Pi=(1-k[0])*(1-k[1])*(1-k[2]); g=2/c*(1-e2/S)-1
            ok('corner lemma, region N',st*RR==2*e3-T*g and 4*Pi*RR**2-(st*RR)**2==4*(2*a*e2*e3+a*a*(e2**2+S*e3)+a**3*(S*e2-e3))+T*g*(4*e3-T*g) and (st<=0 or 4*Pi>=st*st) and (g>=0 or (c>Fr(4,3) and e2/S>Fr(2,9) and g>=-Fr(1,7))))
        x=sorted([q() for _ in R3],reverse=True); S=sum(x); s=S-x[0]; g=11*s/(s+Fr(9,4)); D=3+s+g; al=S/(1+S)*(1+1/D); r=[1+a for a in x]; RR=r[0]*r[1]*r[2]; k=[(1+(S-x[i])-(S-x[i])/al)/(RR/r[i]) for i in R3]; su=2*(k[1]+k[2])-k[0]
        ok('corner lemma, region P',(D+1)*su*RR==s*(5+s)+g*(s-1)+4*x[1]*x[2]-g*x[0]+D/S*(s*s+3*s-4*x[1]*x[2]) and (D+1)*k[1]*RR==r[1]*(1+x[0]+x[2]+D*(1-(x[0]+x[2])/S)) and (1-k[0])*r[1]*r[2]==s+x[1]*x[2]-s*(1-D/S)/(D+1) and (su>=0 or 16*k[1]*k[2]*(1-k[0])>=su*su))
if __name__=='__main__':
    rnd=random.Random(A_.seed)
    for reg in A_.region or ('P','M','N'):
        for _ in range(A_.points): point(reg,rnd)
    corners(rnd,20); print('check: (agree, differ)')
    for k,v in COUNT.items(): print('  ',k,v)
    good,bad=(sum(v[i] for v in COUNT.values()) for i in (0,1)); print('RESULT ok',good,'bad',bad); sys.exit(0 if bad==0 else 1)
