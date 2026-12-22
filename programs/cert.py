"""Certified de Sitter solutions with two source sets.  usage: cert.py m57|s66
1. exact: with the parametrisation below, the residuals of program A and of program B span the same space of polynomials over Q.
2. Newton in high precision, then the Krawczyk test in ball arithmetic on a basis of that space (s66: one unknown fixed to a rational number)."""
import sys,flint
from flint import fmpq,fmpq_mat,arb,arb_mat,ctx as fctx
from classes import *
cl=sys.argv[1]
if cl=='m57':   # O5 along e1 e2, O7 along e2 e4 e5 e6;  z=e2, x=e4, y=(e5,e6)
    U=['P','Q','R','b','k','h1','h2','phi','a','c','T5','T7']
    def sub(g):
        P,Q,R,b,k,h1,h2,phi,a,c,T5,T7=(g[u] for u in U); one=g['one_']
        S={'f_314':P,'f_413':-Q,'f_134':-R,'f_256':b,'f_625':k,'f_526':-k,'H_124':h1,'H_356':h2,'F1_4':phi,'F3_156':a,'F3_234':c,'t0':T5,'t1':T7}
        return S
    x0=[-1.54620754, 1.287301011, -4.50295689, -4.240549306, 0.471637011, -1.606646698, -4.406306632, 5.782827261, -3.887258136, 3.660730092, 58.508572372, 7.444239377]
    fixed={}
else:           # O6 along e1 e2 e3 and e1 e4 e5
    U=['al','be','k1','k2','p1','p2','F','u','v','w','Y','W1','W2','f6','s1','s2']
    def sub(g):
        al,be,k1,k2,p1,p2,F,u,v,w,Y,W1,W2,f6,s1,s2=(g[x] for x in U)
        S={'f_123':al,'f_145':be,'f_426':-al*k1,'f_536':-al*k2,'f_624':p1,'f_635':p2,'f_246':be*k2,'f_356':be*k1,
           'f_312':p1*k1,'f_213':-p2*k2,'f_514':p1*k2,'f_415':-p2*k1,
           'F0_':F,'F2_25':F*u,'F2_34':F*v,'F2_16':F*w,'F6_123456':f6}
        return S
CLS=CL[cl]; V=content(CLS[0]); allnames=[v[0]+'_'+''.join(map(str,v[1])) for v in V]+['t0','t1','Lam']
def build(prog):
    def full(g):
        g=dict(g); g['one_']=1; S=sub(g); 
        if cl=='s66':   # b=F2/F0, H=db - s1 e456 - s2 e236 (d by program-A exterior algebra), F4=F0 b^b/2+chi
            f={tuple(map(int,k[2:])):x for k,x in S.items() if k[:2]=='f_'}; A=EA.Alg(6,f)
            b=EA.form({(2,5):g['u'],(3,4):g['v'],(1,6):g['w']}); H=EA.add(EA.add(A.d(b),{(4,5,6):g['s1']},-1),{(2,3,6):g['s2']},-1)
            for k,x in H.items(): S['H_'+''.join(map(str,k))]=x
            bb=EA.wedge(b,b); chi={(2,3,4,5):g['Y'],(1,2,5,6):g['W1'],(1,3,4,6):g['W2']}
            for k in chi: S['F4_'+''.join(map(str,k))]=g['F']*bb.get(k,0)*fmpq(1,2)+chi[k]
            S['t0']=g['F']*g['s1']; S['t1']=g['F']*g['s2']
        S['Lam']=g['F'].context().constant(1) if 'F' in g else g['P'].context().constant(1)
        for nm in allnames: S.setdefault(nm,0)
        return S
    return system(CLS[0],CLS[1],prog,sub=full,extra=U)[3]
def span(Ps):
    mons=sorted({tuple(map(int,e)) for p in Ps for e,_ in p.terms()}); ix={e:i for i,e in enumerate(mons)}
    M=fmpq_mat(len(Ps),len(mons))
    for r,p in enumerate(Ps):
        for e,c in p.terms(): M[r,ix[tuple(map(int,e))]]=c
    return M,mons
PA=list(build('A').values()); PB=list(build('B').values())
MA,_=span(PA); MB,_=span(PB); MM,_=span(PA+PB); ra,rb,rr=MA.rank(),MB.rank(),MM.rank()
print(cl,'nonzero residuals A',len(PA),'B',len(PB),'| rank A',ra,'rank B',rb,'rank of both together',rr,'| unknowns',len(U))
# basis: greedy choice of independent residuals of program A
basis=[]
for p in sorted(PA,key=lambda p:len(list(p.terms()))):
    M,_=span(basis+[p]); 
    if M.rank()==len(basis)+1: basis.append(p)
    if len(basis)==ra: break
gen=basis[0].context().gens(); nm=[str(x) for x in gen]; iu=[nm.index(u) for u in U]
fctx.prec=300
def ev(p,X):
    s=arb(0)
    for e,c in p.terms():
        t=arb(c)
        for i,j in enumerate(iu):
            for _ in range(int(e[j])): t=t*X[i]
        s=s+t
    return s
if cl=='s66':
    x0=[-2.068266433, 5.128891505, -1.246782137, -0.22949939, -0.467270755, 0.152829724, 6.325770507, -0.024293311, 1.029, -0.671935208, -0.222660675, -0.091677885, 7.465080414, -0.566708109, 12.898752465, 5.201524877]
    fixed={U.index('v'):None}   # one-parameter family: v=F2_34/F0 is fixed to 1.029
X=[arb(repr(float(a))) for a in x0]
for i in fixed: X[i]=arb(fmpq(round(x0[i]*1000),1000))
free=[i for i in range(len(U)) if i not in fixed]; n=len(free)
print('float residual at start',max(abs(float(ev(p,X).mid())) for p in basis),'equations',len(basis),'free unknowns',n)
D=[[p.derivative(iu[i]) for i in free] for p in basis]
def JX(X): return arb_mat(len(basis),n,[ev(q,X) for row in D for q in row])
def mid(M): return arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
if len(basis)==n:
    for it in range(12):
        J=mid(JX(X)); r=arb_mat(n,1,[ev(p,X) for p in basis]); dx=J.solve(r)
        for a,i in enumerate(free): X[i]=arb((X[i]-dx[a,0]).mid())
    m=max(abs(float(ev(p,X).mid())) for p in basis); Yi=mid(mid(JX(X)).inv())
    rad=arb(2)**-80; box=[x if i in fixed else x+arb(0,rad.upper() if hasattr(rad,'upper') else rad) for i,x in enumerate(X)]
    f0=arb_mat(n,1,[ev(p,X) for p in basis]); E=arb_mat(n,n,[1 if i==j else 0 for i in range(n) for j in range(n)])-Yi*JX(box)
    dlt=arb_mat(n,1,[box[i]-X[i] for i in free]); K=-(Yi*f0)+E*dlt
    good=all(abs(K[a,0])<rad for a in range(n))
    pos=[box[U.index(n_)] for n_ in ('T5','T7')] if cl=='m57' else [box[U.index('F')]*box[U.index(n_)] for n_ in ('s1','s2')]
    print('Newton residual %.1e'%m,'Krawczyk test passed:',good,'radius 2^-80')
    for i,u_ in enumerate(U): print('  %s = %s%s'%(u_,X[i].str(18,radius=False),' (fixed)' if i in fixed else ''))
    print('RESULT %s certified zero: %s, both O-plane charges positive in the box: %s'%(cl,good,all(z>0 for z in pos)))
