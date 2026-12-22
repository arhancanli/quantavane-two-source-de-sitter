"""Residuals of the solutions (a) O4/D6, (b) O5/D5, (c) O5/D7 in torus_second_equations.py, Newton iteration at 300 bits, all sign choices of the T-duality rules."""
from flint import arb,arb_mat,ctx
from torus_second_equations import equations,perm,nrm,R6
ctx.prec=300
N='al nu c k q w H125 H135 H156 H235 H256 F15 F25 F35 F16 F26 F36 F1245 F1246 F1234 F1346 F2346 t4 T'.split()
def A_(x):
    v=dict(zip(N,x)); g=v.get
    f={(4,1,5):g('al'),(1,4,5):g('nu'),(2,4,5):g('c')}
    H={(1,2,5):g('H125'),(1,3,5):g('H135'),(1,5,6):g('H156'),(2,3,5):g('H235'),(2,5,6):g('H256'),(1,3,6):-g('c')*g('k'),(2,3,6):g('nu')*g('k')}
    F2={(1,5):g('F15'),(2,5):g('F25'),(3,5):g('F35'),(1,6):g('F16'),(2,6):g('F26'),(3,6):g('F36'),(1,3):-g('c')*g('q'),(2,3):g('nu')*g('q')}
    F4={(1,3,4,5):g('nu')*g('w'),(2,3,4,5):g('c')*g('w'),(1,2,4,5):g('F1245'),(1,2,4,6):g('F1246'),(1,2,3,4):g('F1234'),(1,3,4,6):g('F1346'),(2,3,4,6):g('F2346')}
    return f,H,{2:F2,4:F4},[((4,),g('t4')*5),((1,2,3),-g('T')*7)]
def dual(dat,z,s=(1,1,1)):
    """Buscher rules along the central, unfibred direction z (f^z=0, i_z d=0).
    e^z=dz: H=H'+e^z^K -> new e^z=dz+A, dA=s0*K, f'^z_bc=-(dA)_bc ; F'= s1*i_z F + s2*e^z ^ F|no z"""
    f,H,F,src=dat; assert all(z not in k for k in f)
    g=dict(f)
    for k,v in H.items():
        if z in k:
            r=tuple(i for i in k if i!=z); sg=perm((z,)+r)[0]; g[(z,)+r]=v*(s[0]*sg)
    H1={k:v for k,v in H.items() if z not in k}; F1={}
    for q,A in F.items():
        for k,v in A.items():
            if z in k:
                r=tuple(i for i in k if i!=z); F1.setdefault(q-1,{})[r]=v*(s[1]*perm((z,)+r)[0])
            else: F1.setdefault(q+1,{})[perm((z,)+k)[1]]=v*(s[2]*perm((z,)+k)[0])
    src1=[]
    for S,T in src:
        t=T/(len(S)+4); S1=tuple(i for i in S if i!=z) if z in S else tuple(sorted(S+(z,))); src1.append((S1,t*(len(S1)+4)))
    return g,H1,F1,src1
def load(name='torus_point.txt'):
    d=dict((l.split('=')[0].strip(),l.split('=')[1].strip()) for l in open(name) if '=' in l)
    return [arb(d[n]) for n in N]
def sizes(E): return max(abs(float(e.mid())) for e in E.values())
def J_(ev,x,keys):
    cols=[]
    for j in range(len(x)):
        u=x[:]; u[j]=x[j]+1; v=x[:]; v[j]=x[j]-1; a=ev(u); b=ev(v); cols.append([(a[k]-b[k])/2 for k in keys])
    return arb_mat([[cols[j][i] for j in range(len(x))] for i in range(len(keys))])
def refine(x):
    def ev(y):
        E,R4,_=equations(*A_(y),'A'); E['norm',()]=R4-4; return E   # units: Lambda=1
    keys=sorted(ev(x)); 
    # entries have degree up to 4, so central differences are only approximate: chord iteration
    for it in range(40):
        E=ev(x); h=arb(2)**-40; cols=[]
        if it%10==0:
            for j in range(24):
                u=x[:]; u[j]=x[j]+h; v=x[:]; v[j]=x[j]-h; a=ev(u); b=ev(v); cols.append([((a[k]-b[k])/(2*h)).mid() for k in keys])
            J=arb_mat([[cols[j][i] for j in range(24)] for i in range(len(keys))]); Jt=J.transpose()
            G=Jt*J; inv=arb_mat([[y.mid() for y in r] for r in G.inv().tolist()])
        dx=inv*(Jt*arb_mat(len(keys),1,[E[k].mid() for k in keys])); x=[(x[j]-dx[j,0]).mid() for j in range(24)]
        if max(abs(float(dx[j,0])) for j in range(24))<1e-75: break
    return x,keys
if __name__=='__main__':
    x0=load(); E,R4,R=equations(*A_(x0),'A'); print('(a) with the 20 digits of torus_point.txt: max residual %.1e over %d components'%(sizes(E),len(E)))
    x,keys=refine(x0); dev=max(abs(float((a-b).mid())) for a,b in zip(x,load('torus_point60.txt'))); print('largest difference from torus_point60.txt %.1e'%dev)
    print('largest change by Newton %.1e'%max(abs(float((a-b).mid())) for a,b in zip(x,x0)))
    dat=A_(x); E,R4,R=equations(*dat,'A'); ra=sizes(E); good=[ra<1e-60 and dev<1e-55]; print('(a) refined: max residual %.1e'%ra,'R4',R4.str(20,radius=False),'R6',R.str(20,radius=False),'names',sorted({k[0] for k in E}))
    for z,lab in((3,'(b)'),(6,'(c)')):
        res=[]
        for s in [(a,b,c) for a in(1,-1) for b in(1,-1) for c in(1,-1)]:
            try: E,R4,R=equations(*dual(dat,z,s),'B'); res.append((s,'%.1e'%sizes(E)))
            except ValueError as e: res.append((s,'x'))
        g=dual(dat,z); good.append(any(r!='x' and float(r)<1e-60 for s,r in res))
        print(lab,'sources',[(S,(T/(len(S)+4)).str(8,radius=False)) for S,T in g[3]],'max residual for each sign choice',[r for r in res]); print('    f',{k:v.str(5,radius=False) for k,v in g[0].items()}); print('    H',sorted(g[1]),'F',{q:sorted(a) for q,a in g[2].items()})
        for s,r in res:
            if r!='x' and float(r)<1e-40: E,R4,R=equations(*dual(dat,z,s),'B'); print('    ok sign',s,'components',len(E),'R4',R4.str(15,radius=False),'R6',R.str(15,radius=False))
    print('F0..',{q:nrm(a).str(6,radius=False) for q,a in dat[2].items()},'H2',nrm(dat[1]).str(8,radius=False))
    print('RESULT all residuals of (a), (b), (c) below 1e-60 after Newton iteration:',all(good))
