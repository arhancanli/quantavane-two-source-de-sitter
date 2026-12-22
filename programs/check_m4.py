"""Class m4 (one O4 along E=e1, one D6 set, t6=-T<=0): exact identities behind the proposition on O4-planes with D6-branes.  usage: check_m4.py A|B
Frame: E=1, e=2, f=3 span ker(A)^perp, K=4,5,6 central. n=<n1,n2>: n1=cp e+sp f, y=-sp e+cp f, n2=st y+ct w0 (w0 unit in K); D6 along the complement of n in <e,f,K>."""
import sys,itertools
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
import equations_a as EA,equations_b as EB
M=EA if sys.argv[1]=='A' else EB; q=fmpq; okc=bad=0
def T(n,c):
    global okc,bad
    okc+=bool(c); bad+=(not c)
    if not c: print('  FAILED',n)
def rk(Ps):
    mons=sorted({tuple(map(int,e)) for p in Ps for e,_ in p.terms()}); ix={e:i for i,e in enumerate(mons)}; A=fmpq_mat(len(Ps),max(1,len(mons)))
    for r,p in enumerate(Ps):
        for e,c in p.terms(): A[r,ix[tuple(map(int,e))]]=c
    return A.rank()
inspan=lambda p,Ps: p==0 or rk([x for x in Ps if x!=0]+[p])==rk([x for x in Ps if x!=0])
nms='al m11 m21 m12 ce1 ce2 ce3 cf1 cf2 cf3 h xe1 xe2 xe3 xf1 xf2 xf3 et1 et2 et3 u1 u2 u3 re1 re2 re3 rf1 rf2 rf3 w O0 se1 se2 se3 sf1 sf2 sf3 sp1 sp2 sp3 t4 T Lam'.split()
cx=fmpq_mpoly_ctx.get(nms,Ordering.degrevlex); g0=dict(zip(nms,cx.gens())); one=cx.constant(1); H2=one*q(1,2)
cp,sp,st,ct=q(3,5),q(4,5),q(5,13),q(12,13); w0=[q(2,3),q(2,3),q(1,3)]
def run(zero):
    g={k:(0*one if k in zero else v) for k,v in g0.items()}; v3=lambda a:[g[a+'%d'%i] for i in (1,2,3)]
    ce,cf,xe,xf,et,u,re_,rf,se,sf,s_=[v3(a) for a in ('ce','cf','xe','xf','et','u','re','rf','se','sf','sp')]
    star=[(5,6),(6,4),(4,5)]
    f={(1,2,3):g['al'],(2,1,2):g['m11'],(3,1,2):g['m21'],(2,1,3):g['m12'],(3,1,3):-g['m11']}   # [E,e]=m11 e+m21 f+ce, [E,f]=m12 e-m11 f+cf
    for i in range(3): f[(4+i,1,2)]=ce[i]; f[(4+i,1,3)]=cf[i]
    H={(4,5,6):g['h']}; w={(2,3):g['w']}; Om={(1,4,5,6):g['O0']}
    for i in range(3):
        a,b=star[i]; H[(2,a,b)]=xe[i]; H[(3,a,b)]=xf[i]; H[(2,3,4+i)]=et[i]; w[(a,b)]=u[i]; w[(2,4+i)]=re_[i]; w[(3,4+i)]=rf[i]
        Om[(1,2,a,b)]=se[i]; Om[(1,3,a,b)]=sf[i]; Om[(1,2,3,4+i)]=s_[i]
    so=lambda D:{EA.srt(k)[1]:EA.srt(k)[0]*v for k,v in D.items() if v!=0}
    f={k:v for k,v in f.items() if v!=0}
    n1=[cp,sp,0,0,0]; n2=[-st*sp,st*cp]+[ct*x for x in w0]
    Pb={(i+2,j+2):one*((1 if i==j else 0)-n1[i]*n1[j]-n2[i]*n2[j]) for i in range(5) for j in range(i,5)}
    P=M.residuals(6,4,f,g['Lam'],so(H),{0:{},2:so(w),4:so(Om),6:{}},[(4,{(1,1):one},'',g['t4']),(6,Pb,'',-g['T'])],H2)
    return g,P,dict(ce=ce,cf=cf,xe=xe,xf=xf,et=et,u=u,re=re_,rf=rf,se=se,sf=sf,sp=s_)
S=lambda *vs: sum((x*x for v in vs for x in v),0*one)
g,P,v=run([]); L=[P['L1'],P['L2']]; Lam,TT=g['Lam'],g['T']; EK=P[('E',4,4)]+P[('E',5,5)]+P[('E',6,6)]; Eef=P[('E',2,2)]+P[('E',3,3)]
Sm=(4*g['m11']**2+(g['m12']+g['m21'])**2)*H2; Om2=S([g['O0']],v['se'],v['sf'],v['sp']); C=S(v['ce'],v['cf']); Hq=S([g['h']],v['xe'],v['xf'],v['et']); w2=S([g['w']],v['u'],v['re'],v['rf'])
T('Jacobi',all(x==0 for k,x in P.items() if k[0]=='J' and type(x) is not int)); T('unimodular',all(x==0 for k,x in P.items() if k[0]=='tr' and type(x) is not int))
T('t4',inspan(g['t4']-6*Lam-Hq-Om2,L)); T('omega^2',inspan(w2-2*Lam-Hq+TT,L))
T('EE',inspan(g['al']**2-2*Lam-Om2-TT-2*Sm-C,L+[P[('E',1,1)]]))
T('K trace',inspan(C+8*Lam+TT*(1+st*st)+2*S(v['sp'])+S(v['se'],v['sf'],v['re'],v['rf'])+2*g['w']**2-2*g['h']**2-S(v['xe'],v['xf']),L+[EK]))
T2=C+2*Sm+TT-6*Lam; T('T2',any(inspan(s*g['al']*(g['m21']-g['m12'])-T2,L+[EK,Eef,P[('E',1,1)]]) for s in (1,-1)))
# h=0, M nilpotent: M f=n e, M e=0, xi_e=0, ce, xi_f, sigma' along k1, sigma_f orthogonal to k1
z=['h','m11','m21','xe1','xe2','xe3','ce2','ce3','xf2','xf3','sp2','sp3','sf1']; g,P,v=run(z); L=[P['L1'],P['L2']]; Lam,TT=g['Lam'],g['T']; EK=P[('E',4,4)]+P[('E',5,5)]+P[('E',6,6)]
c1=g['ce1']; ga=ct*cp
T('d',inspan(c1**2-10*Lam+TT*ga*ga-S(v['sp'],v['sf'],v['rf'])-g['w']**2,L+[EK,P[('E',2,2)],P[('E',1,1)]]))
rp=S(v['re'][1:],v['rf'][1:]); T('N',inspan(g['et1']**2-g['u1']**2-c1**2-g['cf1']**2-2*Lam-TT*(1-ct*ct*w0[0]**2)-g['se1']**2-rp-g['w']**2,L+[EK,P[('E',4,4)]]))
e=P[('eH',1,4)]; prods=[g['u1']*g['O0'],g['re2']*g['se3'],g['re3']*g['se2'],g['rf2']*g['sf3'],g['rf3']*g['sf2'],g['w']*g['sp1']]
T('H eq',any(e in (g['al']*g['et1']+x,-g['al']*g['et1']+x) for x in (sum((a*p for a,p in zip(sg,prods)),0*one) for sg in itertools.product((1,-1),repeat=6))))
# the equations that put the fields in this form
g,P,v=run(['m11','m21','h']); L=list(P.values())
for i in (1,2,3): T('dH: n xi_e=0',inspan(g['m12']*g['xe%d'%i],L))
g,P,v=run(['m11','m21','h','xe1','xe2','xe3']); L=list(P.values()); X=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
for x in X(v['ce'],v['xf']): T('ce x xi_f=0',inspan(x,L))
for x in X(v['ce'],v['sp']): T("ce x sigma'=0",inspan(x,L))
y=X(v['cf'],v['sp']); T("n sigma_f = -+ cf x sigma'",all(inspan(g['m12']*v['sf'][i]+y[i],L) for i in range(3)) or all(inspan(g['m12']*v['sf'][i]-y[i],L) for i in range(3)))
src=dict(P); vv=X(v['ce'],v['u']); b=[P.get(('BI',1,2,4+i),0*one) for i in range(3)]; T('ce x u = -+ T gamma w0',any(all(b[i]*s1==vv[i] for i in range(3)) for s1 in (1,-1)))
print('RESULT program',sys.argv[1],'ok',okc,'bad',bad)
