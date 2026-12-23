"""Interval search, second program (compiled C++), 4 processes: controls, maps of the limit points at k = 0 (numerical), then ranges of k with a time limit per piece; pieces that run out of time are halved.
python run.py [HOURS] [PIECELIMIT]"""
import os,sys,time,heapq,threading,subprocess,zlib,base64,ast,re
T0=time.time(); W=os.path.abspath('out'); os.makedirs(W,exist_ok=True); os.chdir(W)
HOURS=float(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].replace('.','').isdigit() else 8.3; LIM=float(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2].isdigit() else 900.; END=T0+3600*HOURS
D=os.path.dirname(os.path.abspath(__file__))
log=open('result2.log','a'); lock=threading.Lock()
def say(*a):
    with lock: t='%6.0f '%(time.time()-T0)+' '.join(map(str,a)); print(t,flush=True); log.write(t+'\n'); log.flush()
def sh(c,env=None): return subprocess.run(c,cwd=D,capture_output=True,text=True,env=dict(os.environ,**(env or {})))
CXX='g++' if sh(['which','g++']).returncode==0 else 'clang++'
for p in ('scal','nil'):
    r=sh([CXX,'-O2','-std=c++17','-ffp-contract=off','-fno-fast-math','-frounding-math','-mfma' if os.uname().machine=='x86_64' else '-O2','-o',p,p+'.cpp'])
    if r.returncode: say('COMPILE ERROR',p,r.stderr[-1500:]); sys.exit(1)
say('compiler',sh([CXX,'--version']).stdout.split('\n')[0],os.uname().machine,'cores',os.cpu_count()); ok=True
def ctl(c,test,env=None):
    global ok; r=sh(c,env); g=bool(test(r.stdout)); ok&=g; say('CONTROL','ok' if g else 'FAILED',' '.join(c),'|',r.stdout.strip()[:700])
def kp(o,all_):
    m=re.search(r'tested (\d+) kept (\d+)',o); return m and int(m[1])>0 and (m[1]==m[2] if all_ else m[2]=='0')
ctl(['./scal','A'],lambda o:'violations 0' in o)
ctl(['./scal','K','true_neg.txt','0xfffff','1e-6'],lambda o:kp(o,True))        # true solutions with L < 0, all relations except 20 (Theorem D needs L >= 0)
ctl(['./scal','K','subn1.txt','0x33ffff','1e-6','S'],lambda o:kp(o,True)); ctl(['./scal','K','subn1.txt','0x37ffff','1e-6','S'],lambda o:kp(o,False))   # k < 0, L > 0: everything except the off-diagonal equations; with (e): none
ctl(['./scal','K','subn2.txt','0x3ff1ff','1e-6'],lambda o:kp(o,True))          # k < 0, L > 0: off-diagonal equations, without (a) to (d): the start box uses (a), (b), so these points are tested without it
ctl(['./scal','K','sub_pos.txt','0x304fff','1e-6','S'],lambda o:kp(o,True)); ctl(['./scal','K','sub_pos.txt','0x31ffff','1e-6','S'],lambda o:kp(o,False))
def resid(o,n):       # relations typed with the scaled letters: at the points with k < 0, L > 0 only the off-diagonal equations (e), M0off may be violated
    L=[x for x in o.split('\n') if x.startswith('POINTS sign -1')]; return len(L)==n and all(' 59 points' in x and [m[0] for m in re.findall(r'(\S+)\((?:\d+)\) (\S+)',x.split('1e-6:')[1]) if float(m[1])>1e-4]==['(e)','M0off'] for x in L)
for e in (None,{'H2':'1'}): ctl(['./nil','P','subn1.txt'],lambda o:resid(o,4),e)
for q in ('1','2'):
    for e in ({'PS':q},{'PS':q,'H2':'1'}): ctl(['./nil','P','subn1.txt'],lambda o:resid(o,2),e)
ctl(['./scal','P','subn1.txt'],lambda o:resid(o,4))
for e in (None,{'H2':'1'},{'PS':'1'},{'PS':'1','H2':'1'}): ctl(['./nil','K','subn1.txt','0x33ffff','1e-6'],lambda o:kp(o,True),e); ctl(['./nil','K','subn1.txt','0x37ffff','1e-6'],lambda o:kp(o,False),e)
if not ok: say('A CONTROL FAILED, stop'); sys.exit(1)
Q=[]; seq=[0]
def put(pr,c,a=None,b=None,d=0,env=None): seq[0]+=1; heapq.heappush(Q,(pr,seq[0],d,c,a,b,env))
MK={1:'0x33ffff',-1:'0x3fffff'}; FULL='0x3fffff'                              # k > 0 away from 0 without the off-diagonal equations; k < 0 with them
CH=[(s,z) for s in (1,2) for z in (1,2)]
# k = 0 charts.  T0: size of the neighbourhood of the nilpotent family; HH: size of the corner (l, Zc -> infinity) inside it; K0: the outer search covers 0 <= |k| <= K0
T0,K0='0.1','0.01'
def charts(sg):     # (program, arguments without the time, environment).  Union of the regions: by hand
    z=[]
    for e in ({'H2':'1','H0':'0.3'},{'CUT':'0.3'}): z.append((['./nil',str(sg),'2','2','0',T0],e))
    z.append((['./nil',str(sg),'2','1','0',T0],{}))
    for q in (1,2): z.append((['./scal',str(sg),'2',str(q),'0',K0],{'CUT':T0}))
    for ps in ('1','2'):
        for e in ({'H2':'1','H0':'0.4245','PS':ps},{'CUT':'0.21','PS':ps}): z.append((['./nil',str(sg),'1','2','0','0.1415'],e))
        z.append((['./nil',str(sg),'1','1','0','0.1415'],{'PS':ps}))
    for q in (1,2): z.append((['./scal',str(sg),'1',str(q),'0',K0],{'CUT':T0}))
    return z
for sg in (1,-1):
    for c,e in charts(sg):
        put(-10,c+['12',FULL,'1'],env=e)                                       # NUMERICAL samples
        put(-9 if sg>0 else -8.9,c+['1800',FULL],env=e)                        # the search itself
    for s in (2,1):
        for a,b_ in ((.3,.31),(.05,.052),(.01,.0104)):
            for z in (1,2): put(-9.5,['./scal',str(sg),str(s),str(z),repr(a),repr(b_),'6',MK[sg],'1'])
def ladder(a,b,q):
    v=[b]
    while v[-1]/q>a*1.0001: v.append(float('%.5g'%(v[-1]/q)))
    return list(zip(v[1:]+[a],v))
for s,z in CH:
    for a,b in ladder(.3,.36,1.1)+ladder(.5,.95,1.08): put(-7-b/10,(1,s,z),a,b)          # first the ranges closed by program 1
    for a,b in ladder(.1,.107,1.08): put(-6.5,(1,s,z),a,b)
    for a,b in ladder(.36,.5,1.08)+ladder(.107,.3,1.06)+ladder(.004,.1,1.06): put(-b,(1,s,z),a,b)
    for a,b in ladder(.004,.4,1.06): put(-b,(-1,s,z),a,b)
done=[]; bad=[]; run=[0]
def work():
    while True:
        with lock:
            it=None
            if not Q:
                if run[0]==0: return
            else: it=heapq.heappop(Q); run[0]+=1
        if it is None: time.sleep(1); continue
        pr,_,d,c,a,b,env=it; left=END-time.time()
        if left<60:
            with lock: heapq.heappush(Q,it); run[0]-=1
            return
        if isinstance(c,list): say(' '.join(c),env or '','\n'+'\n'.join(x[:1100] for x in sh(c,env).stdout.strip().split('\n')))
        else:
            sg,s,z=c; o=sh(['./scal',str(sg),str(s),str(z),repr(a),repr(b),str(min(LIM,left-20)),MK[sg]]).stdout.strip().split('\n'); L=o[0]
            if L.startswith('RESULT') and L.count('-> EMPTY')==1: done.append((c,a,b)); say(L)
            elif L.startswith('TIME') and d<10:
                say('HALVED',L); m=float('%.6g'%((a*b)**.5))
                with lock: put(pr+(1e-3 if pr<-6 else 0),c,a,m,d+1); put(pr,c,m,b,d+1)
            else: bad.append((c,a,b)); say('UNDECIDED',' '.join(o)[:1200])
        with lock: run[0]-=1
SH=os.environ.get('SHARD','0/1').split('/'); I,N=int(SH[0]),int(SH[1])
ALL=sorted(Q); Q=[x for j,x in enumerate(ALL) if j%N==I]; heapq.heapify(Q); say('SHARD',I,'of',N,'pieces',len(Q),'of',len(ALL))
Th=[threading.Thread(target=work) for _ in range(4)]; [t.start() for t in Th]; [t.join() for t in Th]
def union(v):
    u=[]
    for a,b in sorted(v):
        if u and a<=u[-1][1]: u[-1][1]=max(u[-1][1],b)
        else: u.append([a,b])
    return u
for sg in (1,-1):
    for s,z in CH: say('SUMMARY scal sign',sg,'charts',s,z,'EMPTY on',union([(a,b) for c,a,b in done if c==(sg,s,z)]))
say('SUMMARY not run',len(Q),'undecided',bad); say('END')
