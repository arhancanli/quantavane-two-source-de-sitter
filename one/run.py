"""Interval search (compiled C++) over ranges of a parameter k.  4 processes, time limit per piece, pieces that run out of time are halved.  One RESULT line per piece, summary at the end.
python run.py            full run (8.3 h)
python run.py HOURS PIECELIMIT   other limits"""
import os,sys,time,heapq,threading,subprocess,zlib,base64,ast
T0=time.time(); W=os.path.abspath('out'); os.makedirs(W,exist_ok=True); os.chdir(W)
HOURS=float(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].replace('.','').isdigit() else 8.3; LIM=float(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2].isdigit() else 900.; END=T0+3600*HOURS
D=os.path.dirname(os.path.abspath(__file__))
log=open('result.log','a'); lock=threading.Lock()
def say(*a):
    with lock: t='%6.0f '%(time.time()-T0)+' '.join(map(str,a)); print(t,flush=True); log.write(t+'\n'); log.flush()
def sh(c,env=None): return subprocess.run(c,cwd=D,capture_output=True,text=True,env=dict(os.environ,**(env or {})))
CXX='g++' if sh(['which','g++']).returncode==0 else 'clang++'; FL=['-O2','-std=c++17','-ffp-contract=off','-fno-fast-math']
for p in ('fp','hc0','hc','hcn','hc1'):
    r=sh([CXX]+FL+['-o',p,p+'.cpp']); 
    if r.returncode: say('COMPILE ERROR',p,r.stderr[-1500:]); sys.exit(1)
say('compiler',sh([CXX,'--version']).stdout.split('\n')[0],os.uname().machine,'cores',os.cpu_count())
r=sh(['./fp']); say(r.stdout.strip()); 
if r.returncode: say('ROUNDING CHECK FAILED'); sys.exit(1)
# controls first.  (command, environment, test on the output)
ok=True
def ctl(c,test,env=None):
    global ok; r=sh(c,env); g=test(r.stdout); ok&=g; say('CONTROL','ok' if g else 'FAILED',' '.join(c),'|',r.stdout.strip()[:220])
def kept(o,want):
    import re; m=re.search(r'inside the start box (\d+), kept (\d+)',o); return bool(m) and int(m[1])>0 and (int(m[2])==int(m[1]) if want else int(m[2])==0)
ctl(['./hc1','T'],lambda o:' 0 mismatches of 1550' in o)
ctl(['./hc','P','true_neg.txt','1e-6','0x7ffff'],lambda o:'33 true solutions with L < 0, kept 33' in o)
ctl(['./hc','1','0.1','0.8','5','0x8c3ff'],lambda o:kept(o,True),{'QFILE':'sub_pos.txt'}); ctl(['./hc','1','0.1','0.8','5','0xfffff'],lambda o:kept(o,False),{'QFILE':'sub_pos.txt'})
ctl(['./hcn','1','0.03','0.3','5','0x67ffff'],lambda o:kept(o,True),{'QFILE':'subn1.txt'}); ctl(['./hcn','1','0.03','0.3','5','0xe7ffff'],lambda o:kept(o,False),{'QFILE':'subn1.txt'}); ctl(['./hcn','1','0.03','0.3','5','0xe3fe7f'],lambda o:kept(o,True),{'QFILE':'subn2.txt'})
# the same number of boxes as on arm64 (only + - * / sqrt are used, so every box must agree)
ctl(['./hc1','0.05','200','0x7ffff'],lambda o:'boxes 45135 ' in o and '-> EMPTY' in o); ctl(['./hc0','2','0.3','0.33','400','0x1fffff'],lambda o:'boxes 335749 ' in o and '-> EMPTY' in o)
if not ok: say('A CONTROL FAILED, stop'); sys.exit(1)
def ladder(a,b,q):   # b > a, from b down to a, ratio q
    v=[b]
    while v[-1]/q>a*1.0001: v.append(float('%.5g'%(v[-1]/q)))
    return list(zip(v[1:]+[a],v))
P=[]
def put(prog,ch,a,b,d=0): heapq.heappush(P,(-b,d,prog,ch,a,b))
for a,b in ladder(.36,.5,1.08)+ladder(.107,.3,1.06)+ladder(.002,.1,1.06): put('hc',1,a,b); put('hc',2,a,b)
for a,b in ladder(.002,.3,1.04): put('hcn',1,a,b); put('hcn',2,a,b)
MASK={'hc':'0x1fffff','hcn':'0xefffff'}; done=[]; bad=[]; run=[0]
def work():
    while True:
        with lock:
            if not P:
                if run[0]==0: return
                it=None
            else: it=heapq.heappop(P); run[0]+=1
        if it is None: time.sleep(1); continue
        _,d,prog,ch,a,b=it; left=END-time.time()
        if left<60:
            with lock: heapq.heappush(P,it); run[0]-=1
            return
        o=sh(['./'+prog,str(ch),repr(a),repr(b),str(min(LIM,left-20)),MASK[prog]]).stdout.strip().split('\n'); L=o[0]
        if L.startswith('RESULT') and L.count('-> EMPTY')==1: done.append((prog,ch,a,b)); say(L)
        elif L.startswith('TIME') and d<12:
            say('HALVED',L); m=float('%.6g'%((a*b)**.5))
            with lock:
                put(prog,ch,a,m,d+1); put(prog,ch,m,b,d+1)
        else: bad.append((prog,ch,a,b)); say('UNDECIDED',' '.join(o)[:900])
        with lock: run[0]-=1
SH=os.environ.get('SHARD','0/1').split('/'); I,N=int(SH[0]),int(SH[1])
ALL=sorted(P); P=[x for j,x in enumerate(ALL) if j%N==I]; heapq.heapify(P); say('SHARD',I,'of',N,'pieces',len(P),'of',len(ALL))
Th=[threading.Thread(target=work) for _ in range(4)]; [t.start() for t in Th]; [t.join() for t in Th]
def union(v):
    u=[]
    for a,b in sorted(v):
        if u and a<=u[-1][1]: u[-1][1]=max(u[-1][1],b)
        else: u.append([a,b])
    return u
for prog in ('hc','hcn'):
    for ch in (1,2): say('SUMMARY',prog,'chart',ch,'EMPTY on',union([(a,b) for p,c,a,b in done if (p,c)==(prog,ch)]))
say('SUMMARY not run',len(P),'undecided',bad); say('END')
