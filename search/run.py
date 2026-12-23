"""Interval search over cells (range of the parameter k, chart, range of j = 1/l).  Compiled C++, 4 processes, one line per finished cell, written at once.
python3 run.py HOURS CELLSECONDS        environment GROUP = zpos, zneg, redo or mid; SHARD = i/n
python3 run.py controls                 builds the programs, runs the controls and stops
python3 run.py list                     prints the number of cells of every group and shard and stops
Lines: CELL EMPTY (nothing is left in this cell), SPLIT (time limit reached, the cell is cut into two), CLOSED (all parts of a starting cell are empty), UNDECIDED (small boxes are left, they are printed)."""
import os,sys,time,heapq,threading,subprocess,re
T0=time.time(); D=os.path.dirname(os.path.abspath(__file__)); LIST=len(sys.argv)>1 and sys.argv[1]=='list'; ONLY=len(sys.argv)>1 and sys.argv[1]=='controls'
HOURS=4.6 if LIST or ONLY or len(sys.argv)<2 else float(sys.argv[1]); LIM=float(sys.argv[2]) if len(sys.argv)>2 else 1500.; END=T0+3600*HOURS
lock=threading.Lock()
def say(*a):
    with lock: print(('%6.0f '%(time.time()-T0)+' '.join(map(str,a)))[:1800],flush=True)
def sh(c,env=None): return subprocess.run(c,cwd=D,capture_output=True,text=True,env=dict(os.environ,**(env or {})))
def ladder(a,b,q):
    v=[b]
    while v[-1]/q>a*1.0001: v.append(float('%.5g'%(v[-1]/q)))
    return list(zip(v[1:]+[a],v))
# a starting cell: (priority, program and chart, k0, k1, mask, environment).  k is |k|; for ./nil the range is that of the scale t
FULL='0x1fffffff'; HA=((0.,.25),(.25,.5)); HB=((.5,.75),(.75,1.)); QU=HA+HB; HH=((0.,.3),(.3,.65),(.65,1.))
def cells(g):
    """zpos: the corner 0 <= k <= 0.01.  zneg: the same for k <= 0 (parts 39 and 43 with the relations of bit 28).  redo: only the cell that part 43 left undecided.  mid: 0.1115 <= k <= 1, all four charts."""
    L=[]; sg='1' if g in('zpos','mid') else '-1'; add=lambda pr,c,b,e,js:L.extend((pr,c,0.,b,FULL,dict(e,JR='%r:%r'%q)) for q in js)
    if g=='redo': add(1,['./nil','-1','2','2'],.1,{'H2':'1','H0':'0.3'},HH[1:]); return L
    if g=='mid': return [(-b,['./scal','1',str(a_),str(z)],a,b,FULL,{}) for a,b in ladder(.1115,1.,1.05) for a_ in (1,2) for z in (1,2)]
    for z in '12':
        for s_ in '12': add(0,['./scal',sg,s_,z],.01,{'CUT':'0.1'},QU)                                    # outside: boxes with Sigma <= 0.01 are left out
        for b in '12': add(1,['./nil',sg,'2',z],.1,{'BM':b},HB)                                           # inside, s >= l, j >= 1/2: b >= t^2 and b <= t^2
        add(1,['./nil',sg,'2',z],.1,{'CUT':'0.3'} if z=='2' else {},HA)                                   # inside, s >= l, j <= 1/2
        for p in '12': add(2,['./nil',sg,'1',z],.1415,dict({'PS':p},**({'CUT':'0.21'} if z=='2' else {})),QU)     # inside, s <= l: s/l <= t^2 and s/l >= t^2
    add(1,['./nil',sg,'2','2'],.1,{'H2':'1','H0':'0.3'},HH)                                               # corner l, P s -> infinity.  With H2 = 1 the letter of JR is j/h, which runs over ALL of [0,1]
    for p in '12': add(2,['./nil',sg,'1','2'],.1415,{'H2':'1','H0':'0.4245','PS':p},HH)                   # corner l, P l -> infinity
    return L
def shard(g,i,n): return [x for q,x in enumerate(sorted(cells(g),key=lambda x:(x[0],x[1],x[2],sorted(x[5].items())))) if q%n==i]
if LIST:
    for g,n in (('zpos',8),('zneg',8),('redo',1),('mid',8)): print(g,len(cells(g)),[len(shard(g,i,n)) for i in range(n)])
    sys.exit(0)
G=os.environ.get('GROUP','zpos'); I,NS=map(int,os.environ.get('SHARD','0/1').split('/'))
# compile: every program twice from the same source, optimised (used for the search) and not optimised (only for the controls)
CXX='clang++'; FP=['-std=c++17','-frounding-math','-ffp-model=strict','-ffp-contract=off','-fno-fast-math']+(['-mfma'] if os.uname().machine=='x86_64' else [])
for p in ('scal','nil'):
    for f,o in ((['-O2'],p),(['-O0'],p+'_O0')):
        r=sh([CXX]+f+FP+['-o',o,p+'.cpp'])
        if r.returncode: say('COMPILE ERROR',o,r.stderr[-1200:]); sys.exit(1)
say('compiler',sh([CXX,'--version']).stdout.split('\n')[0],os.uname().machine,'cores',os.cpu_count(),'group',G,'shard',I,'of',NS)
# controls: a search counts only if every one of them passes in both builds and the two builds print the same line
ok=True
def ctl(c,test,env=None,strip=False,eq=True):
    global ok; a=sh(c,env).stdout.strip(); b=sh([c[0]+'_O0']+c[1:],env).stdout.strip()
    if strip: a,b=(re.sub(r' [\d.]+ s($|\n)',r'\1',x) for x in (a,b))          # the running time may differ, the number of boxes may not
    g1,g2,same=bool(test(a)),bool(test(b)),a==b or not eq; g=g1 and g2 and same; ok&=g
    say('CONTROL','ok' if g else 'FAILED (optimised %s, not optimised %s, same output %s)'%(g1,g2,same),' '.join(c),env or '','|',a.replace('\n',' / ')[:260],'' if same else '| not optimised: '+b.replace('\n',' / ')[:260])
def kp(o,want):
    m=re.search(r'tested (\d+) kept (\d+)',o); return m and int(m[1])>0 and (m[1]==m[2] if want else m[2]=='0')
yes=lambda o:kp(o,True)
no=lambda o:kp(o,False)
empty=lambda o:'RESULT ' in o and o.count('-> EMPTY')==1
ctl(['./scal','A'],lambda o:'violations 0' in o)
ctl(['./scal','K','true_neg.txt','0x1cfffff','1e-6'],yes)      # 33 solutions of all equations with Lambda < 0; left out: two bits that need Lambda >= 0
# b_eq.txt: points that satisfy the four components of the B-field equation (bit 22) and the F4 Bianchi identity (bit 23) and NO Einstein equation; b_eq_shift.txt: the same points shifted.
# Bit 24 contains the sum "e-m" of the two off-diagonal Einstein equations: these points must violate it, the 33 solutions must satisfy it.
for m in ('0x0c00001','0x0400001','0x0800001'): ctl(['./scal','K','b_eq.txt',m,'1e-6'],yes); ctl(['./scal','K','b_eq_shift.txt',m,'1e-6'],no)
ctl(['./scal','K','true_neg.txt','0x1000001','1e-6'],yes); ctl(['./scal','K','b_eq.txt','0x1000001','1e-6'],no)
ctl(['./scal','K','subn1.txt','0x33ffff','1e-6','S'],yes); ctl(['./scal','K','subn1.txt','0x37ffff','1e-6','S'],no); ctl(['./scal','K','subn2.txt','0x3ff1ff','1e-6'],yes)
ctl(['./scal','K','sub_pos.txt','0x304fff','1e-6','S'],yes); ctl(['./scal','K','sub_pos.txt','0x31ffff','1e-6','S'],no)
for e in (None,{'H2':'1'},{'PS':'1'},{'PS':'1','H2':'1'}): ctl(['./nil','K','subn1.txt','0x33ffff','1e-6'],yes,e); ctl(['./nil','K','subn1.txt','0x37ffff','1e-6'],no,e)
# NEW.  true_tneg.txt: 14 solutions of ALL equations with Lambda > 0 and D4 charge T < 0, both signs of k; left out are the bits 20, 21, which use T > 0.  The same points shifted by 3e-4 violate the new relations.
# kappa_flipped.txt: those of the 33+14 solutions which, with the wrong sign of kappa, violate the inequality of bit 25.  true_tneg_nil.txt: without one point with Sigma < 0.
N1='0x1fcfffff'      # with bit 28
ctl(['./scal','K','true_neg.txt',N1,'1e-6'],yes); ctl(['./scal','K','true_tneg.txt',N1,'1e-6'],yes); ctl(['./scal','K','kappa_flipped.txt','0x2000001','1e-6'],no)
for m in ('0x4000001','0x8000001','0xec00001','0x10000001'): ctl(['./scal','K','true_tneg.txt',m,'1e-6'],yes); ctl(['./scal','K','true_tneg_shift.txt',m,'1e-6'],no)
for e in (None,{'H2':'1'},{'PS':'1'},{'PS':'2'},{'PS':'1','H2':'1'},{'PS':'2','H2':'1'},{'BM':'1'},{'BM':'2'}): ctl(['./nil','K','true_tneg_nil.txt',N1,'1e-6'],yes,e); ctl(['./nil','K','true_tneg_shift.txt','0x8000001','1e-6'],no,e); ctl(['./nil','K','kappa_flipped.txt','0x2000001','1e-6'],no,e)
# small cells of the real search: both builds must need exactly the same boxes; with the relations of the oldest list only, the corner has a solution of first order, so there the program must NOT say EMPTY
for c,e in ((['./scal','-1','1','1','0.15','0.157','300',FULL],{'JR':'0.95:1.0'}),(['./scal','-1','2','2','0.38','0.4','300',FULL],{'JR':'0.9:1.0'}),(['./nil','-1','2','1','0','0.02','300',FULL],{'JR':'0.995:1.0','BM':'2'}),(['./nil','-1','2','1','0','0.02','300',FULL],{'JR':'0.6:0.61','BM':'1'})): ctl(c,empty,e,True)
ctl(['./nil','-1','2','1','0','0.02','5','0x33ffff'],lambda o:'EMPTY' not in o and ('UNDECIDED BOX' in o or 'TIME ' in o),{'JR':'0.995:1.0','UMAX':'1'},eq=False)
# the undecided boxes of part 43 (s/l, P s -> infinity): without bit 28 this small region is not decided within 5 seconds, with bit 28 it is EMPTY at once
Z43={'H2':'1','H0':'0.3','JR':'0.65:1.0','BOX':'o=0:0.001,Zc=0:0.0001,t=0:0.001','UMAX':'1'}
ctl(['./nil','-1','2','2','0','0.1','60',FULL],empty,Z43,True); ctl(['./nil','1','2','2','0','0.1','60',FULL],empty,Z43,True); ctl(['./nil','-1','2','2','0','0.1','5','0xfffffff'],lambda o:'EMPTY' not in o and ('UNDECIDED BOX' in o or 'TIME ' in o),Z43,eq=False)
# do the starting cells contain the corner?  And does this test see a gap: the list of part 39, where j/h stopped at 0.3 and 0.4246
import member
for g in ('zpos','zneg'):
    C=cells(g); n,used,ex=member.uncovered(C); ok&=n==0 and min(used)>0; say('CONTROL','ok' if n==0 and min(used)>0 else 'FAILED','membership',g,'cells',len(C),'uncovered',n,'fewest points in a cell',min(used),ex or '')
    n,_,_=member.uncovered([c for c in C if not('H2' in c[5] and c[5]['JR'].startswith(('0.3:','0.65:')))]); ok&=n>0; say('CONTROL','ok' if n>0 else 'FAILED','membership with the gap of part 39 must fail: uncovered',n)
if ONLY: say('CONTROLS','all passed' if ok else 'FAILED'); sys.exit(0 if ok else 1)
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
