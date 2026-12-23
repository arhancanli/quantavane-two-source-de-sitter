"""Controls with points INSIDE the start regions: do the two programs keep solutions?  python3 controls.py [number of points for C2 and C3, default 60]
Every constraint c = 0 gets a slack variable, c - sl = 0; the interval of sl says how far this constraint is relaxed.  All residuals are computed exactly (rational arithmetic) at the double-precision point and enclosed, so the point is a
true solution of the relaxed system.  Both programs then follow the boxes that contain the point, from the whole start region down to the smallest size; no such box may be discarded and no bound may cut the point.
C1: points that solve 16 of the 18 relations (relaxed_points.txt; found by least squares): the seventeenth relation, K1, and one other relation fail.  Only the lines whose proof uses one of these two are relaxed.  With the unrelaxed system the point must be lost, and
    a search in a small box around it must give EMPTY for the unrelaxed system and must not give EMPTY for the relaxed one.
C2: points with all definitions true, most of them near the open end lam -> 0, n -> 1 (lam down to 1e-200); every line is relaxed by its residual.  C3: arbitrary points of the start regions, values from about 1e-200 to 1e200.
first_flawed is first.cpp with a product that does not round outward at underflow; it should lose points in C2, C3."""
import os,re,sys,math,random,subprocess; from fractions import Fraction as Fr
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from search import build
os.chdir(HERE); EXE={q:build(q) for q in ('first','second','first_flawed')}; TMP=HERE+'/build/'; NC=int(sys.argv[1]) if len(sys.argv)>1 else 60
random.seed(77); nx=math.nextafter; INF=math.inf; lost={}; res={}
def readc(fn):
    L=open(fn).read().split('\n'); nv,nc=map(int,L[0].split()); V=L[1].split(); i=2; C=[]
    for _ in range(nc):
        nm,M=L[i].split(); i+=1; ms=[]
        for __ in range(int(M)): t=list(map(int,L[i].split())); i+=1; ms.append((t[0],[(t[2+2*l],t[3+2*l]) for l in range(t[1])]))
        C.append((nm,ms))
    return V,C
def relaxed(V,C,fn):
    with open(TMP+fn,'w') as f:
        f.write('%d %d\n%s\n'%(len(V)+len(C),len(C),' '.join(V+['sl%d'%i for i in range(len(C))])))
        for i,(nm,ms) in enumerate(C):
            f.write('%s %d\n'%(nm,len(ms)+1)); [f.write('%d %d %s\n'%(c,len(m),' '.join('%d %d'%q for q in m))) for c,m in ms]; f.write('-1 1 %d 1\n'%(len(V)+i))
def region(fn): return {l.split()[0]:tuple(map(float,l.split()[1:3]))+(l.split()[3],) for l in open(fn).read().strip().split('\n')}
def enc(q):
    try: v=float(q)
    except OverflowError: v=INF if q>0 else -INF
    return nx(v,-INF),nx(v,INF)
def resid(C,p): 
    P=[Fr(x) for x in p]; out=[]
    for nm,ms in C:
        t=Fr(0)
        for c,m in ms:
            u=Fr(c)
            for j,e in m: u*=P[j]**e
            t+=u
        out.append(t)
    return out
hx=lambda x:('inf' if x>0 else '-inf') if math.isinf(x) else float(x).hex()
def vals(L,S,dx=None):
    n,a,b,gl,h,k,x,y,z,p,F,c,q,w,T=L; dx=x-z if dx is None else dx; s=a*a+b*b; sg=h-n*k; r=b*c-gl*w; u=n*x*z; N=x*x+y*y+z*z; m=a*x*c+y*r+b*z*q; W=w*w*(1+a*a); t1=n*(b*x-a*y); Th1=t1*t1; Th2=(n*a*z)**2; Th=Th1+Th2; P=n*n*p*p*(1+s)+F*F*k*k; Pi=n*n*p*p+F*F*(1-h*h); C=p*F*gl
    Q3=W+r*r+(1+a*a)*c*c; Q1=Q3+(1+s)*q*q; H=h+n*k; nu=1+n*n*(1+s); rho=1-n if S else 1.; R=1/rho; e=N**-.5; el=e*e/n; lam=el*R*R; ep=R*el; V=n*(dx*dx+y*y); A=40-2*V-2*T-Th-Q1; g=sg*R; d=(1-sg*sg+n*n)/n; ie=rho/e; Pd=Pi-c*c-q*q-w*w
    v=dict(n=n,rho=1-n,lam=lam,T=T,Th1=Th1,Th2=Th2,V=V,Q3=Q3,W=W,qq=q*q,s=s,A=A,g=g,X=x*e,Y=y*e,Z=z*e,d=d,Pp=P*ep,Np=n*n*p*p*(1+s)*ep,K2=F*F*k*k*ep,B=F*F*k*ep,Ph=n*F*F*ep,k=k,mp=m*ep,Cq=n*C*ep,Xq=n*nu*p*p*ep,H=H,h=h,kap=(nu-H*H)/n,g2=(1-sg)/n,eta2=(1-h*h)/n,nu=nu,Q1=Q1,a=a,b=b,c1=c*ie,r1=r*ie,q1=q*ie,w2=w*w,Pis=Pi*el,cc=c*c,rr=r*r,a2=a*a,b2=b*b,bw=b*b*w*w,u2=2*x*z*e*e,
     t1=t1,ay=n*a*y,Vx=n*dx*dx,Vy=n*y*y,Pd=Pd,ex=x*x*(1-sg*sg+n*n)-2*u,ez=z*z*(1-sg*sg+n*n)-2*u,u=u,I2=s*P+b*b*w*w,I3=P,u4=2*u-2-T,eta=(1-h)/n,km=1-k,I5=(1-h*h)*(1+s)-k*k,e8=8-T,aP=a*a*P,bP=b*b*P,y1=(1-g)/n,pc=(p*p+C)*ep,gm=1-g,sl=lam**.5,ays=lam**.5*n*a*y,Pds=el*Pd)
    v['iX']=1/v['Xq'] if v['Xq']>0 else INF; v['R2']=ep*(8-Th+Q1)+n*(v['g2']+1)*v['y1']-2*n*v['g2']*v['mp']; v['pf']=2*v['pc']+v['Np']-ep*(10+W); return v
SY={'S':('system_S.txt','region_S.txt'),'V':('system_U.txt','region_V.txt'),'Q':('system_U.txt','region_Q.txt')}
def inside(v,R,V): return all(math.isfinite(v[q]) and R[q][0]<=v[q]<=R[q][1] for q in V if q in R) and all(math.isfinite(v[q]) for q in V)
def block(nm,V,C,R,v,relax=None):
    """slack of constraint i: enclosure of its residual; for a relaxed one the hull with 0"""
    p=[v[q] for q in V]; rs=resid(C,p); o=['POINT '+nm]
    for q in V: lo,hi=R[q][:2] if q in R else (-INF,INF); o.append('%s %s %s %s'%(q,hx(lo),hx(hi),hx(v[q])))
    for i,t in enumerate(rs):
        lo,hi=enc(t)
        if relax and i in relax: lo,hi=min(lo,0.),max(hi,0.)
        o.append('sl%d %s %s nan'%(i,hx(lo),hx(hi)))
    return '\n'.join(o)+'\n',rs
def path(sy,pts,lab,progs,system=None):
    open(TMP+'points.txt','w').write(pts); out=[]
    for pr in progs:
        o=subprocess.run([EXE[pr],'-point',system or TMP+'rel_%s.txt'%sy,SY[sy][1],TMP+'points.txt'],capture_output=True,text=True).stdout.strip().split('\n'); print('%-38s region %s %-13s %s'%(lab,sy,pr,o[-1]),flush=True); out.append(o[-1].endswith('ALL KEPT') and ' nan 0 ' in o[-1])
    return out
for sy,(cf,rf) in SY.items(): V,C=readc(cf); relaxed(V,C,'rel_%s.txt'%sy)
# C2, C3
ALLP=('first','second','first_flawed'); keep=[]; flawed=[]
for sy,(cf,rf) in SY.items():
    V,C=readc(cf); R=region(rf)
    bl=[];tr=0
    while len(bl)<NC and tr<400000:
        tr+=1; N=10**(random.uniform(1.5,6) if random.random()<.5 else random.uniform(6,200)); z=(N/2)**.5; dx=random.gauss(0,2 if sy=='V' else .8); y=random.gauss(0,2 if sy=='V' else .8); x=z+dx; n=1-10**random.uniform(-12,-.3) if random.random()<.8 else random.uniform(.05,.95); a=abs(random.gauss(0,1))/z; b=random.gauss(0,1)/z
        if random.random()<.3: a=abs(random.gauss(0,.4)) if N<400 else a
        Lt=(n,a,b,random.gauss(0,1),random.uniform(-1,1),random.uniform(-1.5,1.5),x,y,z,random.gauss(0,4),random.gauss(0,5),random.gauss(0,.8)*(3 if sy=='Q' else 1),abs(random.gauss(0,.8)),random.gauss(0,1.2)*(1.6 if sy=='Q' else 1),random.uniform(0,8))
        v=vals(Lt,sy=='S',dx)
        if inside(v,R,V): bl.append(block('%s_%d'%(sy,len(bl)),V,C,R,v)[0])
    o=path(sy,''.join(bl),'C2 definitions true, %d points'%len(bl),ALLP); keep+=o[:2]; flawed.append(o[2])
    # C3
    bl=[]
    for j in range(NC):
        v={}
        for q in V:
            lo,hi=R[q][:2] if q in R else (-INF,INF); t=random.random(); ext=(j%3)*100
            mag=10**random.uniform(-ext-3,1 if ext==0 else random.choice((1,1,ext))); 
            if math.isfinite(hi) and t<.5: r_=random.uniform(max(lo,-hi if lo<0 else lo),hi)
            else: r_=mag if lo>=0 else mag*random.choice((-1,1)); r_=r_+(lo if lo>0 else 0)
            v[q]=min(max(r_,lo),hi) if math.isfinite(r_) else 1.
        bl.append(block('%s_%d'%(sy,j),V,C,R,v)[0])
    o=path(sy,''.join(bl),'C3 arbitrary, %d points'%len(bl),ALLP); keep+=o[:2]; flawed.append(o[2])
# C1
pr_={}
for l in open('constraints.txt'):
    if l[0] in 'SU': sy,nm=l.split()[:2]; pr_[(sy,nm)]={a_ or b_ for a_,b_ in re.findall(r'r_(\w+)|\b(NA)\b',l[l.rindex('['):])}
def uses(S,nm):                                 # relations in the proof of a line; the proofs with j use r_J and r_II, NA is a sum of four relations
    t=set(pr_[('U',nm)] if not S and ('U',nm) in pr_ else pr_[('S',nm)])
    return t|({'E11','E22','E12','Q3'} if 'NA' in t else set())|({'J','II'} if nm in ('IIJ','IIJd') else set())
c1=dict(points=0,kept=0,cut=0,box=0,empty=0); used=[]
for l in open('relaxed_points.txt'):
    if l[0]=='#': continue
    nm,*L=l.split(); L=[float(i) for i in L]
    if L[1]<0: L=[-t if i_ in (1,3,7,9,11) else t for i_,t in enumerate(L)]      # sign change (a,g,y,p,c) of the group in relations.py; it keeps n, x, z
    v_=vals(L,False); sy='S' if v_['V']<=5 and v_['Q3']<=6 else 'Q' if v_['V']<=5 else 'V'; cf,rf=SY[sy]; V,C=readc(cf); R=region(rf); v=vals(L,sy=='S'); out=[(q,'%.3g'%v[q]) for q in V if q in R and not R[q][0]<=v[q]<=R[q][1]]
    if out: print('C1 %-3s point outside the start region:'%nm,out[:4]); continue
    rel={j for j,(q,_) in enumerate(C) if uses(sy=='S',q)&{nm,'K1'}}; txt,rs=block('C1_'+nm,V,C,R,v,rel); big=max(abs(float(t)) for j,t in enumerate(rs) if j not in rel)
    print('C1 %-3s relaxed in %d lines; n=%.4f T=%.4f V=%.3f Q3=%.3f; largest residual of the other lines %.0e'%(nm,len(rel),v['n'],v['T'],v['V'],v['Q3'],big)); c1['points']+=1; used+=[nm]*(nm not in used)
    assert big<1e-9; c1['kept']+=sum(path(sy,txt,'   path, relaxed',('first','second')))
    c1['cut']+=sum(not i for i in path(sy,'\n'.join(i for i in txt.split('\n') if not re.match(r'sl\d',i)),'   path, not relaxed',('first','second'),cf)); sl=[i.split()[:3] for i in txt.split('\n') if re.match(r'sl\d',i)]
    with open(TMP+'box_a.txt','w') as f, open(TMP+'box_b.txt','w') as f2:
        for q in V:
            lo,hi,wt=R.get(q,(-INF,INF,'0'))
            if wt!='0': rd=1e-3*(1+abs(v[q])); lo,hi=max(lo,v[q]-rd),min(hi,v[q]+rd)
            for ff in (f,f2): ff.write('%s %s %s %s\n'%(q,hx(lo),hx(hi),wt))
        for i in sl: f.write(' '.join(i)+' 0\n')
    for pr in ('first','second'):
        for lab,sysf,box in (('relaxed',TMP+'rel_%s.txt'%sy,'box_a.txt'),('not relaxed',cf,'box_b.txt')):
            o=subprocess.run([EXE[pr],sysf,TMP+box,'3'],capture_output=True,text=True).stdout.strip(); em=o.endswith('-> EMPTY'); c1['box' if lab=='relaxed' else 'empty']+=(em!=(lab=='relaxed')); print('   small box, %-12s %-8s %s'%(lab,pr,'EMPTY' if em else 'not EMPTY'),flush=True)
k=2*c1['points']; good=c1['points']==12 and c1['kept']==c1['cut']==c1['box']==c1['empty']==k
print('C1: %(points)d points; paths kept when relaxed %(kept)d, cut when not relaxed %(cut)d, small boxes not EMPTY when relaxed %(box)d, EMPTY when not relaxed %(empty)d'%c1,'| relations:',' '.join(used))
print('RESULT C1, 12 points, both programs keep the relaxed solutions and discard the others: %s | C2, C3: no point lost: %s | the flawed product loses points: %s'%(good,all(keep),not all(flawed)))
