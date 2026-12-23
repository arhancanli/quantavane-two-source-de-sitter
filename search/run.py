"""Interval search over cells (range of the parameter k, chart, range of j = 1/l).  Compiled C++, 4 processes, one line per finished cell, written at once.
python3 run.py HOURS CELLSECONDS        environment GROUP = neg, pos1, pos2, zero; SHARD = i/n
python3 run.py list                     prints the number of cells of every group and shard and stops
Lines: CELL EMPTY (nothing is left in this cell), SPLIT (time limit reached, the cell is cut into two), CLOSED (all parts of a starting cell are empty), UNDECIDED (small boxes are left, they are printed)."""
import os,sys,time,heapq,threading,subprocess,re
T0=time.time(); D=os.path.dirname(os.path.abspath(__file__)); LIST=len(sys.argv)>1 and sys.argv[1]=='list'
HOURS=4.6 if LIST or len(sys.argv)<2 else float(sys.argv[1]); LIM=float(sys.argv[2]) if len(sys.argv)>2 else 1500.; END=T0+3600*HOURS
lock=threading.Lock()
def say(*a):
    with lock: print(('%6.0f '%(time.time()-T0)+' '.join(map(str,a)))[:1800],flush=True)
def sh(c,env=None): return subprocess.run(c,cwd=D,capture_output=True,text=True,env=dict(os.environ,**(env or {})))
def ladder(a,b,q):
    v=[b]
    while v[-1]/q>a*1.0001: v.append(float('%.5g'%(v[-1]/q)))
    return list(zip(v[1:]+[a],v))
# a starting cell: (priority, program and chart, k0, k1, mask, environment).  k is |k|; for ./nil the range is that of the scale t
FULL='0x1ffffff'; CH=[(s,z) for s in (1,2) for z in (1,2)]
def cells(g):
    if g=='neg':  return [(-b,['./scal','-1',str(s),str(z)],a,b,FULL,{}) for a,b in ladder(.003,.157,1.05) for s,z in CH]
    if g=='pos2': return [(-b,['./scal','1',str(s),str(z)],a,b,FULL,{}) for a,b in ladder(.004,.1115,1.05) for s,z in CH]
    if g=='pos1': return [(-1,['./hc','2'],a,b,'0x1fffff',{}) for a,b in ladder(.107,.1115,1.02)]+[(-b,['./hc',str(c)],a,b,'0x1fffff',{}) for a,b in ladder(.01,.1,1.05) for c in (1,2)]
    if g=='zero': return [(0,['./scal','1',s,'2'],0.,.01,FULL,{'CUT':'0.1','JR':'%r:%r'%j}) for s in '12' for j in ((0.,.25),(.25,.5),(.5,.75),(.75,1.))]+[(1,c,0.,t,FULL,dict(e,JR='%r:%r'%j)) for c,t,e in ((['./nil','1','2','2'],.1,{'H2':'1','H0':'0.3'}),(['./nil','1','2','2'],.1,{'CUT':'0.3'}),(['./nil','1','1','2'],.1415,{'CUT':'0.21','PS':'1'}),(['./nil','1','1','2'],.1415,{'CUT':'0.21','PS':'2'})) for j in ((0.,.25),(.25,.5),(.5,.75),(.75,1.))]
def shard(g,i,n): return [x for q,x in enumerate(sorted(cells(g),key=lambda x:(x[0],x[1],x[2],sorted(x[5].items())))) if q%n==i]
if LIST:
    for g,n in (('neg',12),('pos1',3),('pos2',3),('zero',2)): print(g,len(cells(g)),[len(shard(g,i,n)) for i in range(n)])
    sys.exit(0)
G=os.environ.get('GROUP','neg'); I,NS=map(int,os.environ.get('SHARD','0/1').split('/'))
# compile
CXX='clang++'; UP=['-O2','-std=c++17','-frounding-math','-ffp-model=strict','-ffp-contract=off','-fno-fast-math']+(['-mfma'] if os.uname().machine=='x86_64' else []); NE=['-O2','-std=c++17','-ffp-contract=off','-fno-fast-math']
for p,f in (('hc',NE),('hc0',NE),('fp',NE)) if G=='pos1' else (('scal',UP),('nil',UP)):
    r=sh([CXX]+f+['-o',p,p+'.cpp'])
    if r.returncode: say('COMPILE ERROR',p,r.stderr[-1200:]); sys.exit(1)
say('compiler',sh([CXX,'--version']).stdout.split('\n')[0],os.uname().machine,'cores',os.cpu_count(),'group',G,'shard',I,'of',NS)
# controls: a search counts only if every one of them passes
ok=True
def ctl(c,test,env=None):
    global ok; r=sh(c,env); g=bool(test(r.stdout)); ok&=g; say('CONTROL','ok' if g else 'FAILED',' '.join(c),env or '','|',r.stdout.strip().replace('\n',' / ')[:260])
def kp(o,want):
    m=re.search(r'tested (\d+) kept (\d+)',o); return m and int(m[1])>0 and (m[1]==m[2] if want else m[2]=='0')
def inside(o,want):
    m=re.search(r'inside the start box (\d+), kept (\d+)',o); return m and int(m[1])>0 and (m[1]==m[2] if want else m[2]=='0')
if G=='pos1':
    ctl(['./fp'],lambda o:'fused no' in o); ctl(['./hc','P','true_neg.txt','1e-6','0x7ffff'],lambda o:'33 true solutions with L < 0, kept 33' in o)
    ctl(['./hc','1','0.1','0.8','5','0x8c3ff'],lambda o:inside(o,True),{'QFILE':'sub_pos.txt'}); ctl(['./hc','1','0.1','0.8','5','0xfffff'],lambda o:inside(o,False),{'QFILE':'sub_pos.txt'}); ctl(['./hc0','2','0.3','0.33','400','0x1fffff'],lambda o:'boxes 335749 ' in o and '-> EMPTY' in o)
else:
    ctl(['./scal','A'],lambda o:'violations 0' in o)
    ctl(['./scal','K','true_neg.txt','0x1cfffff','1e-6'],lambda o:kp(o,True))                 # 33 solutions of all equations with Lambda < 0; left out: two bits that need Lambda >= 0
    ctl(['./scal','K','b_eq.txt','0x1c00001','1e-6'],lambda o:kp(o,True)); ctl(['./scal','K','b_eq_shift.txt','0x1c00001','1e-6'],lambda o:kp(o,False))   # points that satisfy the new relations only, and the same points shifted
    ctl(['./scal','K','subn1.txt','0x33ffff','1e-6','S'],lambda o:kp(o,True)); ctl(['./scal','K','subn1.txt','0x37ffff','1e-6','S'],lambda o:kp(o,False)); ctl(['./scal','K','subn2.txt','0x3ff1ff','1e-6'],lambda o:kp(o,True))
    ctl(['./scal','K','sub_pos.txt','0x304fff','1e-6','S'],lambda o:kp(o,True)); ctl(['./scal','K','sub_pos.txt','0x31ffff','1e-6','S'],lambda o:kp(o,False))
    for e in (None,{'H2':'1'},{'PS':'1'},{'PS':'1','H2':'1'}): ctl(['./nil','K','subn1.txt','0x33ffff','1e-6'],lambda o:kp(o,True),e); ctl(['./nil','K','subn1.txt','0x37ffff','1e-6'],lambda o:kp(o,False),e)
if not ok: say('A CONTROL FAILED, stop'); sys.exit(1)
P=[]; seq=[0]; run=[0]; root={}; left=[]
def put(pr,d,c,a,b,m,e,r): seq[0]+=1; heapq.heappush(P,(pr,seq[0],d,c,a,b,m,e,r))
for n,x in enumerate(shard(G,I,NS)): root[n]=[1,False,x]; put(x[0],0,x[1],x[2],x[3],x[4],x[5],n)
say('CELLS',len(P))
def name(c,a,b,e): return ' '.join(c)+' %r:%r'%(a,b)+(' '+' '.join('%s=%s'%z for z in sorted(e.items())) if e else '')
def work():
    while True:
        with lock:
            it=None
            if P: it=heapq.heappop(P); run[0]+=1
            elif run[0]==0: return
        if it is None: time.sleep(1); continue
        pr,_,d,c,a,b,m,e,r=it; rest=END-time.time()
        if rest<60:
            with lock: left.append(it); run[0]-=1
            if not P: return
            continue
        L=sh(c+[repr(a),repr(b),str(min(LIM,rest-20)),m],e).stdout.strip().split('\n'); q=[x for x in L if 'RESULT ' in x or 'TIME ' in x]; x=q[-1] if q else ''; nm=name(c,a,b,e); st=(re.search(r'boxes \d+ depth \d+ open \d+',x) or [''])[0]+' '+(re.search(r'[\d.]+ s$',x) or [''])[0]
        if 'RESULT ' in x and x.count('-> EMPTY')==1:
            with lock: root[r][0]-=1; cl=root[r][0]==0 and not root[r][1]
            say('CELL EMPTY',nm,'|',st)
            if cl: y=root[r][2]; say('CLOSED',name(y[1],y[2],y[3],y[5]))
        elif 'TIME ' in x:
            jr=e.get('JR','0.0:1.0'); j0,j1=map(float,jr.split(':')); byj=c[0]!='./hc' and d%3!=2      # the time hardly depends on the width in k: cut j twice, then k once
            say('SPLIT in',('j' if byj else 'k'),nm,'|',st)
            with lock:
                root[r][0]+=1
                if byj:
                    h=(j0+j1)/2
                    for w in ((j0,h),(h,j1)): put(pr,d+1,c,a,b,m,dict(e,JR='%r:%r'%w),r)
                else:
                    h=float('%.7g'%((a*b)**.5)) if a>0 else b/2
                    for u,v in ((a,h),(h,b)): put(pr,d+1,c,u,v,m,e,r)
        else:
            root[r][1]=True; say('UNDECIDED',nm,'|',x[:200]); [say('   ',y[:900]) for y in L if 'box' in y.lower()][:3]
        with lock: run[0]-=1
Th=[threading.Thread(target=work) for _ in range(4)]; [t.start() for t in Th]; [t.join() for t in Th]
for it in sorted(left+P,key=lambda z:z[:2]): say('LEFT',name(it[3],it[4],it[5],it[7]))
say('CLOSED starting cells',sum(v[0]==0 and not v[1] for v in root.values()),'of',len(root),'with undecided boxes',sum(v[1] for v in root.values())); say('END')
