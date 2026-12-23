"""The O6/D6 solution (Section 3 of the paper): O6-planes along e1 e2 e3 with t > 0, D6-branes along e3 e4 e5 with charge -T < 0.  Lam = 1.
1. exact: the nine printed equations, all residuals of program A and all residuals of program B span the same space of polynomials over Q; control with the wrong sign of T.
2. Krawczyk test in 400-bit ball arithmetic at r = -1/2, started from the 100 digits in point6.json.
usage: cert6.py            (also a module for tach.py and curvecert.py)"""
import sys,flint,json
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering,arb,arb_mat,ctx as fctx
import equations_a as EA, equations_b as EB
U=['r','s','A','C','F','p1','p3','h','k','m']; Rg=fmpq_mpoly_ctx.get(U,Ordering.lex); r,s,A,C,F,p1,p3,h,k,m=Rg.gens(); one=Rg.constant(1); half=one*fmpq(1,2)
br={(5,6,1):A,(6,4,2):A,(4,5,3):C,(1,5,6):-s*C,(1,6,5):r*A,(2,4,6):s*C,(2,6,4):-r*A,(3,4,5):-s*A,(3,5,4):s*A,(1,2,3):-r*C,(2,3,1):-s*A,(3,1,2):-s*A}
f={(a,b,c):v for (b,c,a),v in br.items()}                       # f^a_{bc}
F2={(1,4):-p1,(2,5):-p1,(3,6):-p3}; H={(4,5,6):h,(1,2,6):k,(2,3,4):m,(1,3,5):-m}
t=2*A*p1+C*p3-F*h; T=2*r*A*p1-r*C*p3-F*k
PR={'S1':C*C*(1+r*r)-2-2*m*m-p3*p3,'S2':A*A*(1+r)*(1+r)-s*s*C*C-4-m*m-p1*p1,'S3':s*s*C*C+2*s*A*C*(1-r)+m*m-2,'S4':h*h+k*k+2*m*m-F*F+6,
 'S5':t-T-4-F*F-2*p1*p1-p3*p3,'S6':4*s*A*C*(1+r)+(2*A*A+C*C)*(1-r*r)-k*k+h*h-t-T,'S7':A*(h+r*k)+F*p1,'S8':C*(h-r*k)+2*s*C*m+F*p3,'S9':m*F-s*C*p3}
def residuals(E,Tsign=1):
    P1={(i,i):one for i in (1,2,3)}; P2={(i,i):one for i in (3,4,5)}
    o=E.residuals(6,4,f,one,H,{0:{():F},2:F2,4:{},6:{}},[(6,P1,'s',t),(6,P2,'s',-Tsign*T)],half); out={}
    for key,v in o.items():
        if isinstance(v,int): v=one*v
        if key==('BI',4,5,6): v=v-t
        if key==('BI',1,2,6): v=v-T
        if not v.is_zero(): out[key]=v
    return out
def rank(Ps):
    mons=sorted({tuple(map(int,e)) for p in Ps for e,_ in p.terms()}); ix={e:i for i,e in enumerate(mons)}; M=fmpq_mat(len(Ps),len(mons))
    for i,p in enumerate(Ps):
        for e,c in p.terms(): M[i,ix[tuple(map(int,e))]]=c
    return M.rank()
def ev(p,X):
    S=arb(0)
    for e,c in p.terms():
        q=arb(c)
        for i,n in enumerate(e):
            for _ in range(int(n)): q=q*X[i]
        S=S+q
    return S
DP={n:[p.derivative(i) for i in range(10)] for n,p in PR.items()}; names=list(PR)
def kraw(X0,rb,rad=None,polish=True):
    """X0: list of 10 arb midpoints; rb: arb ball for r; free unknowns 1..9. returns ok, box, centre"""
    X=[arb(x.mid()) for x in X0]; X[0]=arb(rb.mid())
    J=lambda Y:arb_mat(9,9,[ev(DP[n][i],Y) for n in names for i in range(1,10)]); mid=lambda M:arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
    if polish:
        for _ in range(40):
            dx=mid(J(X)).solve(arb_mat(9,1,[ev(PR[n],X) for n in names])); 
            for i in range(9): X[i+1]=arb((X[i+1]-dx[i,0]).mid())
            if max(abs(float(dx[i,0].mid())) for i in range(9))<2.0**(-fctx.prec*.8): break
    Yi=mid(mid(J(X)).inv()); Xr=[rb]+X[1:]; f0=Yi*arb_mat(9,1,[ev(PR[n],Xr) for n in names])
    w=[rad if rad is not None else 2*(abs(f0[i,0]).upper())+arb(2)**-60 for i in range(9)]
    for it in range(4):
        box=[rb]+[X[i+1]+arb(0,1)*w[i] for i in range(9)]
        E=arb_mat(9,9,[1 if i==j else 0 for i in range(9) for j in range(9)])-Yi*J(box); K=-f0+E*arb_mat(9,1,[arb(0,1)*w[i] for i in range(9)])
        if all(abs(K[i,0])<w[i] for i in range(9)): return True,box,X,[X[i+1]+K[i,0] for i in range(9)]
        if rad is not None: break
        w=[2*abs(K[i,0]).upper()+w[i]/2 for i in range(9)]
    return False,None,X,None
def point(): return [arb(x) for x in json.load(open('point6.json'))]
def tT(X): return ev(t,X),ev(T,X)
if __name__=='__main__':
    RA=residuals(EA); RB=residuals(EB); a,b=list(RA.values()),list(RB.values()); p=list(PR.values())
    span=(rank(a),rank(b),rank(p),rank(a+p),rank(b+p),rank(a+b+p)); print('nonzero residuals A',len(a),'B',len(b),'| ranks A, B, printed, A+printed, B+printed, all:',span)
    wrong=rank(list(residuals(EA,-1).values())+p); print('control, wrong sign of the D6 charge in the Einstein equation: joined rank',wrong)
    fctx.prec=400; ok,box,X,K=kraw(point(),arb(fmpq(-1,2)),rad=arb(2)**-100); tt,TT=tT(box); pos=bool(tt>0 and TT>0)
    for n,x in zip(U,X): print('  %-2s = %s'%(n,x.str(40,radius=False)))
    print('  t  = %s\n  T  = %s'%(tt.str(25,radius=False),TT.str(25,radius=False)))
    print('RESULT span dimension 9 for A, B and the nine printed equations: %s | control differs: %s | certified zero at r=-1/2, radius 2^-100: %s | t>0 and T>0: %s'%(set(span)=={9},wrong>9,ok,pos))
