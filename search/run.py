"""Interval search over cells (range of the parameter k, chart, range of j = 1/l).  Compiled C++, 4 processes, one line per finished cell, written at once.
python3 run.py HOURS CELLSECONDS        environment GROUP = pos (0 <= k <= 0.01) or neg (-0.01 <= k <= 0); SHARD = i/n
python3 run.py controls                 builds the programs, runs the controls and stops
python3 run.py list                     prints the number of cells of every group and shard and stops
Lines: CELL EMPTY (nothing is left in this cell), SPLIT (time limit reached, the cell is cut into two), CLOSED (all parts of a starting cell are empty), UNDECIDED (small boxes are left, they are printed), LEFT (not finished).
EXIT CODE 0 only if every control passed and every starting cell of this shard is CLOSED.  One undecided box or one unfinished cell gives exit code 1: the job is red."""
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
# a starting cell: (priority, program and chart, k0, k1, mask, environment).  k is |k|; for ./nil the range is that of the scale t (rho with LB=1)
FULL='0x3fffffff'; OUT='0x1fffffff'; HA=((0.,.25),(.25,.5)); HB=((.5,.75),(.75,1.)); QU=HA+HB; HH=((0.,.3),(.3,.65),(.65,1.))
T1S,T1P,CO=.3,.4243,'0.3'      # inner charts: Sigma <= T1S^2 = 0.09 (s >= l), T1P^2 = 0.18 >= 2 x 0.09 (s <= l; for PS=1 the scale is t^2 = Sigma+s/l <= 2 Sigma); outer cells: Sigma >= CO^2 = 0.09
def cells(sg):
    """a complete cover of the corner |k| <= 0.01 for one sign of k (sg = '1' or '-1'), 77 cells; nothing is taken over from earlier runs"""
    L=[]
    def add(pr,c,b,e,js,a=0.): L.extend((pr,c,a,b,OUT if c[0]=='./scal' else FULL,dict(e,JR='%r:%r'%q)) for q in js)
    for s_ in '12':
        add(0,['./scal',sg,s_,'1'],.01,{'CUT':CO},QU); add(0,['./scal',sg,s_,'2'],.01,{'CUT':CO},QU[1:]); add(0,['./scal',sg,s_,'2'],.01,{'CUT':CO,'LBCUT':'0.3','HCUT':'0.15'},QU[:1])      # outside: boxes with Sigma <= 0.09 are left out, and those of the chart LB
    add(0,['./nil',sg,'1','2'],.3,{'LB':'1','KMAX':'0.01'},((0.,.5),(.5,1.)))                                   # the end l -> infinity, s/l -> 1, a22/l -> -1; JR is j/rho
    for e in ({},{'PS':'2','BM':'1','QH':'1'},{'PS':'2','BM':'1','QH':'2'},{'PS':'2','BM':'2'}): add(0,['./nil',sg,'1' if e else '2','2'],3.3,dict({'BIG':'1','H2':'1','H0':'0.15'},**e),((0.,.5),(.5,1.)),.2999)      # the end l -> infinity, a22/l -> 0, U, c -> 1 with Sigma of order one (part 50 found it; NOTES: no limit of solutions); s/l >= 0.25 is enough
    for z in '12':
        cut=(lambda x:{'CUT':x}) if z=='2' else (lambda x:{})
        for b in '12': add(1,['./nil',sg,'2',z],T1S,{'BM':b},HB)                                                   # inside, s >= l, j >= 1/2: B >= T^2 and B <= T^2
        add(1,['./nil',sg,'2',z],T1S,cut('0.3'),HA)                                                              # inside, s >= l, j <= 1/2
        add(2,['./nil',sg,'1',z],T1P,dict({'PS':'1'},**cut('0.21')),QU)                                     # inside, s/l <= Sigma
        for b in '12': add(2,['./nil',sg,'1',z],T1P,dict({'PS':'2','BM':b},**cut('0.21')),QU)                 # inside, s/l >= Sigma, B >= T^2 and B <= T^2
    add(1,['./nil',sg,'2','2'],T1S,{'H2':'1','H0':'0.3'},HH); add(2,['./nil',sg,'1','2'],T1P,{'H2':'1','H0':'0.4245','PS':'1'},HH)      # corner l, P s or P l -> infinity.  With H2 = 1 the letter of JR is j/h, which runs over ALL of [0,1]
    for e in ({'PS':'2','BM':'1','QH':'1'},{'PS':'2','BM':'1','QH':'2'},{'PS':'2','BM':'2'}): add(2,['./nil',sg,'1','2'],T1P,dict({'H2':'1','H0':'0.4245'},**e),HH)
    return L
def key(x): return ' '.join(x[1])+' '+' '.join('%s=%s'%z for z in sorted(x[5].items()))
def group(g): return cells({'pos':'1','neg':'-1'}[g])
def shard(g,i,n): return [x for q,x in enumerate(sorted(group(g),key=lambda x:(x[0],key(x)))) if q%n==i]
if LIST:
    for g,n in (('pos',4),('neg',8)): print(g,len(group(g)),[len(shard(g,i,n)) for i in range(n)])
    sys.exit(0)
G=os.environ.get('GROUP','neg'); I,NS=map(int,os.environ.get('SHARD','0/1').split('/'))
if G not in('pos','neg'): sys.exit('GROUP must be pos or neg')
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
ctl(['./scal','A'],lambda o:'violations 0' in o); ctl(['./nil','A'],lambda o:'violations 0' in o)
ctl(['./scal','K','true_neg.txt','0x1cfffff','1e-6'],yes)      # 33 solutions of all equations with Lambda < 0; left out: two bits that need Lambda >= 0
# b_eq.txt: points that satisfy the four components of the B-field equation (bit 22) and the F4 Bianchi identity (bit 23) and NO Einstein equation; b_eq_shift.txt: the same points shifted.  Bit 24 contains the sum "e-m" of two Einstein equations: these points must violate it.
for m in ('0x0c00001','0x0400001','0x0800001'): ctl(['./scal','K','b_eq.txt',m,'1e-6'],yes); ctl(['./scal','K','b_eq_shift.txt',m,'1e-6'],no)
ctl(['./scal','K','true_neg.txt','0x1000001','1e-6'],yes); ctl(['./scal','K','b_eq.txt','0x1000001','1e-6'],no)
ctl(['./scal','K','subn1.txt','0x33ffff','1e-6','S'],yes); ctl(['./scal','K','subn1.txt','0x37ffff','1e-6','S'],no); ctl(['./scal','K','subn2.txt','0x3ff1ff','1e-6'],yes)
ctl(['./scal','K','sub_pos.txt','0x304fff','1e-6','S'],yes); ctl(['./scal','K','sub_pos.txt','0x31ffff','1e-6','S'],no)
# true_tneg.txt: 14 solutions of ALL equations with Lambda > 0 and D4 charge T < 0, both signs of k; left out are the bits 20, 21, which use T > 0.  The same points shifted by 3e-4 violate the relations.  kappa_flipped.txt: with the wrong sign of kappa they violate the inequality of bit 25.  true_tneg_nil.txt: without one point with Sigma < 0.
N1='0x1fcfffff'; N2='0x3fcfffff'
ctl(['./scal','K','true_neg.txt',N1,'1e-6'],yes); ctl(['./scal','K','true_tneg.txt',N1,'1e-6'],yes); ctl(['./scal','K','kappa_flipped.txt','0x2000001','1e-6'],no)
for m in ('0x4000001','0x8000001','0xec00001','0x10000001'): ctl(['./scal','K','true_tneg.txt',m,'1e-6'],yes); ctl(['./scal','K','true_tneg_shift.txt',m,'1e-6'],no)
OPT=({},{'H2':'1'},{'BM':'1'},{'BM':'2'},{'PS':'1'},{'PS':'1','H2':'1'},{'PS':'2'},{'PS':'2','BM':'1'},{'PS':'2','BM':'2'},{'PS':'2','BM':'1','H2':'1','QH':'1'},{'PS':'2','BM':'1','H2':'1','QH':'2'},{'PS':'2','BM':'2','H2':'1'},{'LB':'1','KMAX':'9'})
for e in OPT:
    lb='LB' in e; ctl(['./nil','K','true_tneg_nil.txt',N2,'1e-6'],yes,e); ctl(['./nil','W','true_tneg_nil.txt',N2,'1e-6'],yes,e)      # W: random WIDE boxes that contain the solution; it must still be inside after the contraction
    for m in (N2,'0x4000001','0x20000001','0x10000001')+(() if lb else ('0x8000001',)): ctl(['./nil','K','true_tneg_shift.txt',m,'1e-6'],no,e)
    if not lb: ctl(['./nil','K','kappa_flipped.txt','0x2000001','1e-6'],no,e)
    if 'PS' not in e: ctl(['./nil','K','subn1.txt','0x33ffff','1e-6'],yes,e); ctl(['./nil','K','subn1.txt','0x37ffff','1e-6'],no,e)      # these points have s >= l
    ctl(['./nil','K','subn2.txt','0x3ff1ff','1e-6'],yes,e); ctl(['./nil','K','sub_pos.txt','0x304fff','1e-6'],yes,e)
# small cells of the real search: both builds must need exactly the same boxes
for c,e in ((['./scal','-1','1','1','0.15','0.157','300',OUT],{'JR':'0.95:1.0'}),(['./scal','-1','2','2','0.38','0.4','300',OUT],{'JR':'0.9:1.0'}),(['./nil','-1','2','1','0','0.02','300',FULL],{'JR':'0.995:1.0','BM':'2'}),(['./nil','1','1','2','0','0.1415','300',FULL],{'JR':'0.75:1.0','PS':'1','CUT':'0.21'})): ctl(c,empty,e,True)
# with the relations of the oldest list only, the corner has a solution of first order (Lemma A of the notes), for s >= l at l = 1 and for s <= l at s/l = 0.85, j = 0.5: there the program must NOT say EMPTY
lost=lambda o:'EMPTY' not in o and ('UNDECIDED BOX' in o or 'TIME ' in o)
ctl(['./nil','-1','2','1','0','0.02','5','0x33ffff'],lost,{'JR':'0.995:1.0','BM':'2','UMAX':'1'},eq=False); ctl(['./nil','-1','1','2','0','0.02','5','0x33ffff'],lost,{'JR':'0.49:0.5','PS':'2','BM':'2','CUT':'0.21','UMAX':'1'},eq=False)
# do the starting cells contain the corner?  And does this test see a gap: j/h only up to 0.3 (the list of part 39), the charts B >= T^2 missing, the chart LB missing
import member
def mem(nm,C,must):
    global ok; n,used,ex=member.uncovered(C); g=(n==0 and min(used)>0) if must else n>0; ok&=g; say('CONTROL','ok' if g else 'FAILED','membership',nm,'cells',len(C),'uncovered',n,'fewest points in a cell',min(used),(ex or '') if must else '')
new=cells('-1'); assert [c[1][2:]+[c[2:]] for c in new]==[c[1][2:]+[c[2:]] for c in cells('1')]; mem('cell list (the same for both signs)',new,True)
mem('gap in j/h must be seen',[c for c in new if not('H2' in c[5] and c[5]['JR'].startswith(('0.3:','0.65:')))],False); mem('missing BM=1 must be seen',[c for c in new if c[5].get('BM')!='1'],False); mem('missing BIG must be seen',[c for c in new if 'BIG' not in c[5]],False); mem('missing QH=2 must be seen',[c for c in new if c[5].get('QH')!='2'],False); mem('missing LB must be seen',[c for c in new if 'LB' not in c[5]],False)
# start box: points climb to the largest value of every letter inside the inequalities of the hand proof; the box is printed by the program itself.  With a planted error the control must fail.
import startbox
for nm,bad in startbox.everything(D): ok&=not bad; say('CONTROL','FAILED' if bad else 'ok','start box',nm)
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
            root[r][1]=True; say('UNDECIDED',nm,'|',(x or 'NO RESULT LINE')[:200]); [say('   ',y[:1500]) for y in L if 'box' in y.lower()][:3]
        with lock: run[0]-=1
Th=[threading.Thread(target=work) for _ in range(4)]; [t.start() for t in Th]; [t.join() for t in Th]
for it in sorted(left+P,key=lambda z:z[:2]): say('LEFT',name(it[3],it[4],it[5],it[7]))
closed=sum(v[0]==0 and not v[1] for v in root.values()); say('CLOSED starting cells',closed,'of',len(root),'with undecided boxes',sum(v[1] for v in root.values())); good=closed==len(root) and not left and not P
say('END','GREEN: every starting cell of this shard is closed' if good else 'RED: this shard is NOT closed'); sys.exit(0 if good else 1)
