"""Interval test, further rounds: treats only the boxes that check5.py cover reports as missing, the largest first.
usage: rest80.py plan RANGE RAY DIR OUT SHARES ROUND       RANGE = B (X1 <= B) or A:B
       rest80.py run SHAREFILE SECONDS RANGE RAY OUT TAG HMIN
       rest80.py again RANGE RAY DIR OUT SECONDS     tests stored records that have no mark 'valid' yet (they were not reached for lack of time)
       rest80.py left RANGE RAY DIR
       rest80.py control RANGE RAY DIR TMP      one valid record is removed: exactly one box more must be missing
       rest80.py test"""
import sys, os, json, glob, time, heapq, random, subprocess, re, itertools
HARD=.0004; REGS='TU'; HERE=os.path.dirname(os.path.abspath(__file__))
def iv(k): return [(k[2*r+1]/2.**(k[2*r]+1),(k[2*r+1]+1)/2.**(k[2*r]+1)) for r in range(4)]
def width(k): return .5**(min(k[0],k[2],k[4],k[6])+2)
def vol(k): return .5**(k[0]+k[2]+k[4]+k[6]+4)
def child(k,r,i): k=list(k); k[2*r]+=1; k[2*r+1]=2*k[2*r+1]+i; return tuple(k)
def inside(d,c): return all(d[2*r]>=c[2*r] and d[2*r+1]>>(d[2*r]-c[2*r])==c[2*r+1] for r in range(4))
def name(k): return ','.join(map(str,k))
def load(D):
    import check5 as ck
    recs={}; valid=set()
    for rec in ck.read(sorted(glob.glob(D+'/**/closed_*.jsonl',recursive=True))): recs.setdefault(tuple(rec['b']),set()).add((rec['t'],rec.get('a')))
    for rec in ck.read(sorted(glob.glob(D+'/**/valid_*.jsonl',recursive=True))): valid.add(tuple(rec['b']))
    return ck,recs,valid
def missing(ck,recs,valid,xm,ray): return ck.cover(recs,valid,ck.roots_of(str(xm)),ck.fmpq(int(round(float(ray)*10000)),10000))
def table(bad):
    F=(('X1',lambda c:c[0]),('X1-X2',lambda c:c[0]-c[1]),('X3',lambda c:c[2]),('X4',lambda c:c[3]),('X4/X3',lambda c:c[3]/c[2]))
    for n,B in (('hard',[k for k in bad if width(k)<HARD]),('other',[k for k in bad if width(k)>=HARD])):
        print('  %s: %d boxes, volume %.3g'%(n,len(B),sum(map(vol,B)))); G={}
        for k in B: c=[(a+b)/2 for a,b in iv(k)]; G.setdefault(int(c[0]*4)/4.,[]).append(c)
        for x in sorted(G): print('    X1 in [%.2f,%.2f]: %d, centres '%(x,x+.25,len(G[x])),', '.join('%s %.4g..%.4g'%(m,min(map(f,G[x])),max(map(f,G[x]))) for m,f in F))
def away(c5,k):
    lo,hi=c5.fl(k); x,h=(lo+hi)/2,(hi-lo)/2; r=float(c5.np.hypot(max(x[2],0),x[3])); return r>1.2*h[2:].max(),r,float(h.max())
def plan(xm,ray,D,out,shares,rnd):
    import cover5 as c5
    ck,recs,valid=load(D); os.makedirs(out,exist_ok=True); bad,cnt=missing(ck,recs,valid,xm,ray); T=time.time()
    print('round %d: records %d, valid %d,'%(rnd,len(recs),len(valid)),cnt,flush=True); op=[tuple(k) for f in glob.glob(D+'/**/open_*.json',recursive=True) for k in json.load(open(f))['open']]
    if rnd==1: print('open boxes in the lists of the earlier run: %d, missing boxes of the second program: %d, only in the lists %d, only in the second program %d'%(len(op),len(bad),len(set(op)-set(bad)),len(set(bad)-set(op))))
    un={k for k in bad if any(t in ('S','E') for t,_ in recs.get(k,()))}; ref=set(); again=0
    if un:
        with open(out+'/valid_again_r%d.jsonl'%rnd,'w') as W:
            for rec in ck.read(sorted(glob.glob(D+'/**/closed_*.jsonl',recursive=True))):
                k=tuple(rec['b'])
                if k in un and rec['t'] in ('S','E') and k not in valid and time.time()-T<900:
                    if ck.check_record(rec): valid.add(k); ref.discard(k); again+=1; W.write(json.dumps(dict(b=k,t=rec['t']))+'\n')
                    else: ref.add(k)
        bad,cnt=missing(ck,recs,valid,xm,ray); print('stored but not marked valid: %d, valid now %d, refused %d'%(len(un),again,len(ref)))
    table(bad); hard=[k for k in bad if width(k)<HARD and k not in ref]; heap=[]; X=open(out+'/closed_split_r%d.jsonl'%rnd,'w'); ncut=0
    def push(k): heapq.heappush(heap,(-width(k),-vol(k),k))
    def halve(k):
        r=c5.axis(*c5.fl(k)); X.write(json.dumps(dict(b=k,t='X',a=r))+'\n')
        for i in (0,1):
            c=child(k,r,i)
            if not c5.outside(*c5.fl(c)): push(c)
    for k in bad:
        if k in ref: halve(k); ncut+=1
        elif width(k)>=HARD: push(k)
    nh=0 if not hard else shares if not heap else min(shares-1,shares//2 if rnd>1 and len(hard)>50 else 2); nn=shares-nh
    while heap and nn and (len(heap)<8*nn or -heap[0][0]>.13) and -heap[0][0]>.002: halve(heapq.heappop(heap)[2]); ncut+=1
    X.close(); normal=sorted(h[2] for h in heap); par={}
    for k,R in recs.items():
        for t,a in R:
            if t=='X': par[child(k,a,0)]=par[child(k,a,1)]=(k,a)
    def groups(L,lift):
        G={}
        for k in L:
            a=k; ax={}; up=k
            for _ in range(lift):
                if a not in par: break
                p,r=par[a]; ax[name(p)]=r; a=p; ok,_,h=away(c5,a)
                if not ok or h>.016: break
                up=a
            g=G.setdefault(up,([],{})); g[0].append(k); g[1].update(ax)
        L=[[k,v[0],v[1]] for k,v in sorted(G.items())]; random.Random(1).shuffle(L); return L
    H=[groups(hard,5),groups(hard,10)] if nh==2 else [groups(hard[j::nh],5+5*(j%2)) for j in range(nh)]
    S=[[[k,None,{}] for k in normal[j::nn]] for j in range(nn)]+H
    for j in range(shares): json.dump(S[j] if j<len(S) else [],open(out+'/share_%d.json'%j,'w'))
    json.dump(dict(round=rnd,missing=len(bad),hard=len(hard),normal=len(normal)),open(out+'/plan_r%d.json'%rnd,'w'))
    print('RESULT plan, X1 range %s, ray zone %s, round %d: missing %d (hard %d), cuts %d, %d boxes in %d shares, hard boxes in %d shares (groups %s)'%(xm,ray,rnd,len(bad),len(hard),ncut,len(normal),nn,nh,[len(h) for h in H])); return len(bad)
def wide(lo,hi,kinds=('Rs','R','Es','E')):
    import cover5 as c5; np,ec=c5.np,c5.ec
    x,h=(lo+hi)/2,(hi-lo)/2; y=x.copy(); y[2]=max(y[2],0.); y[1]=max(y[1],y[2]); y[2]=max(y[2],abs(y[3])); y[0]=max(y[0],y[1],y[1]+y[2]+y[3]); out={}
    if not c5.PR: c5.PR.update({k:ec.Prop(k) for k in (1,2)})
    for q in (2,1):
        for kind in kinds:
            ray=kind[0]=='R'; p,t=c5.PR[q].solve(y,ray=ray,soft=len(kind)>1)
            if t>1e-7:
                d=ec.derive(y,p,q)
                if ec.check(x,h,d,q,ray=ray): out['q%d'%q]=dict(f='E',ray=ray,**d); break
        else:
            z=c5.gcert(x,h,q)
            if z is None: return None
            out['q%d'%q]=z
    return dict(t='E',**out)
def in_reg(lo,hi):
    from math import cosh
    l=[float(v) for v in lo]; h0=float(hi[0]); h1=min(float(hi[1]),h0); l[2]=max(l[2],l[3],0.); l[1]=max(l[1],l[2]); l[0]=max(l[0],l[1],l[1]+l[2]+l[3])
    return l[0]>=2 and h0<=4 and h0-l[1]<=.2-1e-9 and l[3]>=0 and (l[2]+l[3])*(cosh(l[0])*cosh(l[1]))**2>=(3.4 if l[0]-h1>=.0195+1e-9 else 4)+1e-9
def in_regU(lo,hi):
    l=[float(v) for v in lo]; h0=float(hi[0]); l[2]=max(l[2],l[3],0.); l[1]=max(l[1],l[2]); l[0]=max(l[0],l[1],l[1]+l[2]+l[3]); h1=min(float(hi[1]),h0); h2=min(float(hi[2]),h1)
    return l[0]>=1.5 and h0<=2.5 and h0-l[1]<=.2-1e-9 and l[3]>=0 and h2<=.1-1e-9 and (h0<=2 or l[0]-h1>=.02+1e-9)
def again(xm,ray,D,out,lim):
    ck,recs,valid=load(D); bad,_=missing(ck,recs,valid,xm,ray); T=time.time(); os.makedirs(out,exist_ok=True); un={k for k in bad if any(t in ('S','E') for t,_ in recs.get(k,()))}; n=ref=late=0
    with open(out+'/valid_again_last.jsonl','w') as W:
        for rec in ck.read(sorted(glob.glob(D+'/**/closed_*.jsonl',recursive=True))):
            k=tuple(rec['b'])
            if k in un and k not in valid and rec['t'] in ('S','E'):
                if time.time()-T>lim: late+=1
                elif ck.check_record(rec): valid.add(k); n+=1; W.write(json.dumps(dict(b=k,t=rec['t']))+'\n')
                else: ref+=1
    print('RESULT again: boxes with a record but without the mark valid %d, valid now %d, refused %d, not reached %d, %.0f s'%(len(un),n,ref,late,time.time()-T)); return 0
def work(items,lim,xm,ray,out,tag,hmin,cl=None,wd=None):
    import cover5 as c5
    cl=cl or c5.close; wd=wd or wide; t0=last=time.time(); heap=[]; num=itertools.count(); os.makedirs(out,exist_ok=True); W=open(os.path.join(out,'closed_%s.jsonl'%tag),'w'); F=os.path.join(out,'open_%s.json'%tag); st=dict(O=0,M=0,T=0,U=0,L=0,R=0,S=0,E=0,X=0); stay=[]; g=[0,0,0]; hd=0
    def push(k,l,ax): heapq.heappush(heap,(-width(k),-vol(k),next(num),tuple(k),l,ax))
    def rec(k,t,**d): W.write(json.dumps(dict(b=k,t=t,**d))+'\n')
    def left(): return sorted({tuple(b) for h in heap for b in (h[4] or [h[3]])}|set(stay))
    def save(): W.flush(); json.dump(dict(open=left(),counts=st),open(F,'w'))
    for k,l,ax in items: push(k,[tuple(b) for b in l] if l else None,ax)
    print('share',tag,'items',len(items),'open boxes',len(left()),flush=True); save()
    while heap and time.time()-t0<lim:
        if time.time()-last>300: last=time.time(); save(); print('%.0f s'%(last-t0),st,'open',len(heap),'largest half-width %.5f'%-heap[0][0],'at the smallest size',len(stay),'wide tried/closed',g[:2],flush=True)
        _,_,_,k,l,ax=heapq.heappop(heap); lo,hi=c5.fl(k)
        t='O' if c5.outside(lo,hi) else 'M' if c5.sc.in_M(lo,hi) else 'T' if 'T' in REGS and in_reg(lo,hi) else 'U' if 'U' in REGS and in_regU(lo,hi) else 'L' if c5.sc.in_L(lo,hi) else 'R' if c5.in_ray(lo,hi,ray) else None
        if t: st[t]+=1; rec(k,t); continue
        lifted=l is not None and l!=[k]; z=None if lifted else cl(lo,hi)
        if z is None:
            ok,r,h=away(c5,k); g[2]+=1
            if ok and (lifted or l is not None or (r<=.03 and h<=.008 and (g[0]<20 or g[1]>.05*g[0] or g[2]%10==0))): z=wd(lo,hi); g[0]+=1; g[1]+=z is not None
        if z: st[z['t']]+=1; rec(k,**z); hd+=len(l or ()); continue
        if lifted:
            a=ax[name(k)]
            for i in (0,1):
                c=child(k,a,i); m=[b for b in l if inside(b,c)]
                if m: push(c,m,ax)
            continue
        if width(k)<hmin: stay.append(k); continue
        a=c5.axis(lo,hi); rec(k,'X',a=a); st['X']+=1
        for i in (0,1): push(child(k,a,i),None,{})
    save(); W.close(); n=len(left()); print('RESULT share %s, X1 range %s, ray zone %s:'%(tag,xm,ray),'ALL CLOSED' if n==0 else 'OPEN: %d boxes left, %d of them at the smallest size'%(n,len(stay)),st,'hard boxes closed as they were given %d, wide tried %d closed %d, %.0f s'%(hd,g[0],g[1],time.time()-t0),flush=True); return n
def checker(xm,ray,D,V):
    p=subprocess.run([sys.executable,'-u',os.path.join(HERE,'check5.py'),'cover',str(xm),str(ray),D,V],capture_output=True,text=True); L=[l for l in p.stdout.splitlines() if l.startswith('RESULT')]; assert len(L)==1,p.stdout[-500:]+p.stderr[-1500:]
    m=re.search(r'NOT COMPLETE: (\d+) boxes',L[0]); n=int(m[1]) if m else 0; assert m or ' COMPLETE' in L[0]; return p.returncode,n,L[0]
def control(xm,ray,D,tmp):
    ck,recs,valid=load(D); par={}; RT=set(ck.roots_of(str(xm))); se=lambda k:k in valid and any(t in ('S','E') for t,_ in recs.get(k,()))
    for k,R in recs.items():
        for t,a in R:
            if t=='X': par[child(k,a,0)]=par[child(k,a,1)]=k
    L=sorted(k for k in valid if se(k) and not any(t=='X' for t,_ in recs[k])); random.Random(2).shuffle(L); pick=None
    for k in L:
        a=k; good=not ck.outside(*ck.box_of(k)) and not ck.in_M(*ck.box_of(k)) and not ck.in_R(*ck.box_of(k))
        while good and a in par: a=par[a]; good=not se(a) and not ck.in_R(*ck.box_of(a))
        if good and a in RT: pick=k; break
    if pick is None: print('RESULT control: no certificate found that can be removed: FAILED'); return 1
    os.makedirs(tmp,exist_ok=True)
    with open(tmp+'/valid_minus.jsonl','w') as W:
        for k in valid:
            if k!=pick: W.write(json.dumps(dict(b=k,t='E'))+'\n')
    c0,n0,l0=checker(xm,ray,D,D); c1,n1,l1=checker(xm,ray,D,tmp); print('all certificates:    ',l0); print('one of them removed: ',l1); ok=c1==1 and n1==n0+1 and (c0==0)==(n0==0)
    print('RESULT control: box %s removed, missing boxes %d -> %d, exit codes %d -> %d:'%(list(pick),n0,n1,c0,c1),'PASSED' if ok else 'FAILED'); return 0 if ok else 1
def test():
    import tempfile; import cover5 as c5, check5 as ck
    np=c5.np; ok=[True]; Z=dict(t='S',mode='plain',p=[0.]*7); P=np.array([.95,.5,.3,.1])
    def say(n,v): ok[0]&=bool(v); print(('ok     ' if v else 'FAILED ')+n,flush=True)
    def answers(hstop): return lambda lo,hi:None if (hi-lo).max()/2>.13 or ((lo<=P).all() and (P<=hi).all() and (hi-lo).max()/2>hstop) else dict(Z)
    def mark(D):
        V=[json.dumps(dict(b=r['b'],t='S')) for f in glob.glob(D+'/closed_*.jsonl') for r in ck.read([f]) if r['t']=='S']; open(D+'/valid_t.jsonl','w').write(''.join(v+'\n' for v in V))
    k=(3,-5,2,3,1,0,4,7); say('children are parts of their box, others are not',all(inside(child(child(k,r,i),s,1),child(k,r,i)) and not inside(child(k,r,1-i),child(k,r,i)) for r in range(4) for s in range(4) for i in (0,1)))
    rg=random.Random(5); n_=[0,0,0]
    for _ in range(3000):
        x=rg.uniform(1.9,4.1); d=rg.uniform(0,.22); t=min(rg.choice([1.,1.,3.])*rg.uniform(.9,1.1)*4/np.cosh(x)**2/np.cosh(x-d)**2,d); r=t*rg.random(); e=rg.choice([9,11,13]); b=tuple(v for X in (x,x-d,(t+r)/2,(t-r)/2) for v in (e,int(np.floor(X*2**(e+1))))); f_,g_=in_reg(*c5.fl(b)),ck.in_T(*ck.box_of(b)); n_[0]+=f_; n_[1]+=g_; n_[2]+=f_ and not g_
    say('region T: 3000 boxes, yes in floats %d, yes in the second program %d, yes only in floats %d'%tuple(n_),n_[0]>100 and n_[2]==0 and n_[1]<2900)
    n_=[0,0,0]
    for _ in range(3000):
        x=rg.uniform(1.45,2.55); d=rg.uniform(0,.22); t=min(rg.uniform(0,.24),d); r=t*rg.random(); e=rg.choice([9,11,13]); b=tuple(v for X in (x,x-d,(t+r)/2,(t-r)/2) for v in (e,int(np.floor(X*2**(e+1))))); f_,g_=in_regU(*c5.fl(b)),ck.in_U(*ck.box_of(b)); n_[0]+=f_; n_[1]+=g_; n_[2]+=f_ and not g_
    say('region U: 3000 boxes, yes in floats %d, yes in the second program %d, yes only in floats %d; the same regions are switched on in both programs'%tuple(n_),n_[0]>100 and n_[2]==0 and n_[1]<2900 and REGS==ck.REGS)
    say('sizes',abs(width(k)-max((b-a)/2 for a,b in iv(k)))<1e-15 and abs(vol(k)-np.prod([b-a for a,b in iv(k)]))<1e-15)
    for lift in (False,True):
        D=tempfile.mkdtemp(); c5.run(1,2,60,1.,0.,D+'/first1',cl=answers(0)); c5.run(0,2,0,1.,0.,D+'/first0',cl=answers(0)); mark(D+'/first0'); mark(D+'/first1')
        n0=plan(1,0,D,D+'/p1',4,1); J=[json.load(open(D+'/p1/share_%d.json'%j)) for j in range(4)]; nh=sum(len(i[1]) for i in J[2]); say('first plan: missing %d, hard %d, both hard shares have the same boxes'%(n0,nh),n0>nh>0 and nh==sum(len(i[1]) for i in J[3]))
        big=lambda lo,hi:dict(Z) if lift and (hi-lo).max()/2<.006 else None
        for j in range(4):
            work(J[j],0 if j==0 else 60,1,0.,D+'/r1_%d'%j,'r1_%d'%j,2e-5,cl=answers(1e-4 if not lift else 0),wd=big); mark(D+'/r1_%d'%j)
        n1=plan(1,0,D,D+'/p2',4,2); say('second plan: %d boxes missing, only those of the share without time'%n1,0<n1<=2*len(J[0])+1)
        for j in range(4): work(json.load(open(D+'/p2/share_%d.json'%j)),60,1,0.,D+'/r2_%d'%j,'r2_%d'%j,2e-5,cl=answers(1e-4 if not lift else 0),wd=big); mark(D+'/r2_%d'%j)
        c,n,l=checker(1,0,D,D); say('after the second round (%s): %s'%('with lift' if lift else 'smaller boxes',l),c==0 and n==0); say('control on the complete cover',control(1,0,D,D+'_minus')==0)
        os.remove(D+'/r2_0/closed_r2_0.jsonl'); c,n,l=checker(1,0,D,D); say('records of one share deleted: %s'%l,c==1 and n>0); say('control on a cover that is not complete',control(1,0,D,D+'_minus2')==0)
    for X,e in (((1.62,1.44,.09,.08),5),((3.6,2.,.8,-.3),6),((1.9,1.87,.014,.009),10)):
        k=tuple(v for x in X for v in (e,int(np.floor(x*2**(e+1))))); t1=time.time(); z=wide(*c5.fl(k),kinds=())
        if z is None: print('note    no pair of G certificates for the box of size 2^-%d at %s, %.1f s'%(e+1,X,time.time()-t1),flush=True)
        else: t2=time.time(); v=ck.check_record(json.loads(json.dumps(dict(b=k,**z)))); say('G certificates at %s: accepted by the second program (%d pieces, %.1f s and %.1f s)'%(X,v,t2-t1,time.time()-t2),v>0)
    print('RESULT rest80 test','PASSED' if ok[0] else 'FAILED'); return 0 if ok[0] else 1
if __name__=='__main__':
    a=sys.argv; c=a[1] if len(a)>1 else ''
    if c=='plan' and len(a)==8: plan(a[2],a[3],a[4],a[5],int(a[6]),int(a[7])); sys.exit(0)
    if c=='run' and len(a)==9: work(json.load(open(a[2])),float(a[3]),a[4],float(a[5]),a[6],a[7],float(a[8])); sys.exit(0)
    if c=='again' and len(a)==7: sys.exit(again(a[2],a[3],a[4],a[5],float(a[6])))
    if c=='left' and len(a)==5: b,n=missing(*load(a[4]),a[2],a[3]); print('missing boxes',len(b),n); table(b); sys.exit(1 if b else 0)
    if c=='control' and len(a)==6: sys.exit(control(*a[2:]))
    if c=='test': sys.exit(test())
    print(__doc__); sys.exit(2)
