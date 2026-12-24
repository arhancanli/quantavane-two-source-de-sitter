"""Tests of the two programs against each other (floating point; nothing here is part of a proof).
 A  the quadratic forms of check5.py (V and its derivatives) against the independent tensor of tensors.py
 W  the W-terms of the full class (check5.wterms) against the tables of certificate.py at random P, N, W; a full-class certificate made by hand from an S certificate is valid, for q = 1 and 2
 B  E: certificates of cover5.py; the conditions of check5.py against the conditions in their first form (ecover.conds) at random points, also for randomly damaged constants: whatever is wrong at a point of the box must be refused
 C  all certificates of cover5.test_boxes are valid for check5.py; damaged S and G certificates are refused
 D  the driver with random answers instead of certificates: exactly the open boxes are missing in the covering; after a resumed run nothing is missing; exit codes
 E  a small complete run: certificates, check, covering
usage: cross5.py [quick]    (quick: without the full class G, whose program takes about 25 s to set up)"""
import sys, time, json, os, io, contextlib, tempfile, shutil; T0=time.time()
import numpy as np
import check5 as c5, scover as sc, ecover as ec, cover5 as cv
from tensors import both, ev
from flint import arb, fmpq
rng=np.random.default_rng(7); say=cv.say; say.__globals__['OK'][0]=True
rat=lambda v:[c5.rat(x) for x in v]
def quiet(f,*a,**k):
    with contextlib.redirect_stdout(io.StringIO()) as s: r=f(*a,**k)
    return r,s.getvalue()
def coords(Y): d=[(Y[s,s]+Y[s+3,s+3])/2 for s in range(3)]+[(Y[s,s]-Y[s+3,s+3])/2 for s in range(3)]+[Y[s,s+3] for s in range(3)]; I=c5.IN; return np.array(d+[(Y[i,j]+Y[i+3,j+3])/2 for i,j in I]+[(Y[i,j]-Y[i+3,j+3])/2 for i,j in I]+[(Y[i,j+3]+Y[j,i+3])/2 for i,j in I]+[(Y[i,j+3]-Y[j,i+3])/2 for i,j in I])
def partA():
    w=0.; P=[c5.VE]+c5.DV; F=[[[(np.array(k,float),float(v)) for k,v in p.items()] for p in row] for row in P]
    for _ in range(6):
        X=rng.normal(size=4)*.9; Q,dQ=both(X/2); Y=rng.normal(size=(6,6)); Y=Y+Y.T; y=coords(Y)
        for T,row in zip([Q,*dQ],F): a=sum((1 if i==j else 2)*y[i]*y[j]*sum(v*np.exp(k@X) for k,v in p) for (i,j),p in zip(c5.EN,row)); b=ev(T,Y,Y); w=max(w,abs(a-b)/(1+abs(b)))
    say('A: V and dV/dX_r of check5 against the independent tensor: %.1e'%w,w<1e-11)
def partW(store):
    from certificate import Lb,Tb,BA,TL,TT,TK,TO,KEYS,lin
    T=c5.wterms(); w=0.; G=lambda D,p,n:sum(float(v)*a*b for (i,j),v in D.items() for a,b in ((p[i] if i<21 else n[i-21],p[j] if j<21 else n[j-21]),)); sym=lambda M:(M+M.T)/2
    for _ in range(3):
        P,N=sym(rng.normal(size=(6,6))),sym(rng.normal(size=(6,6))); OP=[0,1,2,5,4,3]; P1,N1=P[np.ix_(OP,OP)],N[np.ix_(OP,OP)]; p,n=coords(P),coords(N)          # axes of certificate.py: partner of s is 5-s
        cf=lambda Y:{k:np.array([np.sum(Y*b)/np.sum(b*b) for b in BA[k]]) for k in KEYS}; a,b=cf(P1),cf(N1)
        for i,(bl,tab,x,y) in enumerate(((Lb,TL,a,a),(Tb,TT,a,b),(Lb,TL,b,b),(BA,TK,b,b))):
            for name,v in bl.items(): W=sym(rng.normal(size=(len(v),len(v)))); u=sum(x[k]@(lin(tab,{name:W},k)+np.zeros((len(x[k]),)*2))@y[k] for k in KEYS); z=sum(W[r,c]*G(T[i,name,r,c],p,n) for r in range(len(v)) for c in range(len(v))); w=max(w,abs(u-z)/(1+abs(u)))
        for s in range(3): u=sum(a[k]@TO[s][k]@b[k] for k in KEYS); z=G(T[4,'th',s,0],p,n); w=max(w,abs(u-z)/(1+abs(u)))
    say('W: terms of the full class in the two programs: %.1e'%w,w<1e-12); r=[]
    for name,rec,lo,hi in store:
        if rec['t']!='S' or rec['mode']!='plain': continue
        q0=np.array(rec['p']); m=q0[4:7].mean(); xi=-(q0[4:7]-m)/2; L=rat(lo),rat(hi); I=lambda n,e:[[e*(i==j) for j in range(n)] for i in range(n)]
        g=dict(m=q0[:4].tolist(),a=m,b=m,xi=xi.tolist(),th=[-2.**-20]*3,W=[{k:I(len(v),2.**-40) for k,v in B.items()} for B in (Lb,Tb,Lb,BA)]); r.append((name,[c5.check_G(g,q,*L,cap=9) for q in (1,2)],c5.check_G(dict(g,th=[0.,0.,0.]),1,*L,cap=2)))
    say('W: full-class certificates made from S certificates (name, pieces for q = 1, 2, without the PN-term): %s'%r,r and all(all(k) and not z for _,k,z in r))
def first_form(X,d,q):
    """smallest value of the conditions of CLAIM_COVER section 4 in their first form at X, constants d (scaled roughly)"""
    IN=c5.IN; c1,s1,c,s,dif=ec.prep(X); C,S_=np.array(c),np.array(s); y=s1*s1; P=C.prod(); pi=S_.prod(); Sp=(S_*S_).sum(); k=d['ck']/c1; bh=1+2*d['ck']; psi=(c1*c1+bh*y)/s1; g=np.array([s[i]**2+s[j]**2 for i,j in IN]); cc=np.array([c[i]*c[j] for i,j in IN]); ss=np.array([s[i]*s[j] for i,j in IN]); eta=k*d['h0']; phi=dif[5]
    Z=2*c1*(c1-P)+bh*(c1*c1+1+Sp-2*c1*P)-2*psi*pi; dg=c1+k*(1+(y+Sp)/2)+eta-P*(1+k*c1); M1=cc*(2*c1+k*(2+y+S_**2)); M2=C*(2+g)*(1+k*c1); z,ga=np.array(d['zeta']),np.array(d['gam']); r=(M1-(M2+ga-z+2*np.array(d['o'])*dg))*c1/2; be=S_/s1*(1+g/2); nu=S_*psi*(1+g/2)
    if d['ray']: r[0]=0.
    else: be=be+np.array(d['tP'])*phi/2; nu=nu+(np.array(d['tN'])*Z/2 if q==2 else 0)
    yu=y-S_**2; a=cc*yu-abs(ss*(yu+2)+2*be-2*S_/s1); tc=2*c1*c1+bh*(y+S_**2); b=cc*(tc+2*bh)-abs(ss)*tc if q==1 else cc*(c1-C)*(2*c1+bh*(c1-C))-abs(ss*tc-2*S_*psi+2*nu)
    p=dict(kap=k,eta=eta,beta=be,nu=nu,a=a,b=b,r=r,zeta=z,gam=ga); L=ec.conds(c1,s1,c,s,q,p,dif)[0]; m=min((6-2*q)-2*d['ck']*q,9.); C1=c1*c1
    for t in L:
        if t[0]=='s': v=t[1]/C1
        elif t[0]=='m3': D,o=t[1],t[2]; v=np.linalg.eigvalsh(np.array([[D[0],o[2],o[1]],[o[2],D[1],o[0]],[o[1],o[0],D[2]]]))[0]/C1
        elif t[0]=='r': v=(t[2]*t[3]-4*t[1]**2)/C1**3; v=min(v,t[2]/C1,t[3]/C1)
        else: v=np.linalg.eigvalsh(np.array([[t[1],t[3]],[t[3],t[2]]]))[0]/C1
        m=min(m,v)
    return m
def partB(recs,nd=25):
    """recs: (name, {q: constants}, lo, hi)"""
    good=0; tot=0; wrong=acc=0; low=np.inf; pcs=[]; t0=time.time(); t5=0.
    for n,R,lo,hi in recs:
        pts=list(cv.points(rng,lo,hi,60)); L,H=rat(lo),rat(hi)
        for q in (1,2):
            d=json.loads(json.dumps(R['q%d'%q]))
            if d['f']!='E': continue
            tot+=1; t1=time.time(); k=c5.check_E(d,q,L,H); t5+=time.time()-t1; good+=k>0; pcs.append(k); low=min(low,min(first_form(X,d,q) for X in pts))
            for _ in range(nd):
                e=dict(d); z=rng.choice(['ck','h0','zeta','gam','o','tP','tN']); f=float(rng.choice([.2,.5,.8,1.3,2.,5.])); e[z]=[v*f+float(rng.normal())*.3*(rng.random()<.5) for v in d[z]] if isinstance(d[z],list) else min(d[z]*f,1. if z=='h0' else 9.); m=min(first_form(X,e,q) for X in pts); ok=c5.check_E(e,q,L,H,cap=120)
                wrong+=m<-1e-9; acc+=(m<-1e-9 and ok>0)
    say('B: %d of %d E certificates valid for check5 (pieces %s, %.2f s), smallest value of the first form %.1e'%(good,tot,pcs,t5,low),good==tot and tot>0 and low>-1e-12); say('B: %d damaged certificates are wrong at a sampled point; accepted by check5: %d'%(wrong,acc),wrong>10 and acc==0)
def partC(store):
    bad=[]; t={}; ns=nw=0
    for n,r,lo,hi in store:
        r=json.loads(json.dumps(r)); L,H=rat(lo),rat(hi); t0=time.time()
        if r['t']=='S': k=c5.check_S(r,L,H)
        elif r['t']=='G': k=c5.check_G(r['c'],r['q'],L,H)
        else: continue
        t.setdefault(r['t'],[]).append((k,round(time.time()-t0,2)))
        if not k: bad.append(n)
        if r['t']=='S' and r['mode']=='plain':
            for _ in range(12):       # damaged constants: if the form has a negative eigenvalue at the centre it must be refused
                p=np.array(r['p']); p=p*np.where(rng.random(7)<.4,rng.choice([-1,.5,1.6],7),1); v=sc.at((lo+hi)/2); neg=min((sc.lin1(v)@p).min(),*[np.linalg.eigvalsh(np.array([[m[0],m[5],m[4]],[m[5],m[1],m[3]],[m[4],m[3],m[2]]]))[0] for m in (sc.lin3(v,j)@p for j in range(3))])<-1e-6
                if neg: nw+=1; ns+=c5.check_S(dict(r,p=p.tolist()),L,H,cap=3)>0
        if r['t']=='G':
            g=r['c']; q=r['q']; W=json.loads(json.dumps(g['W'])); W[1]['E+']=[[-x for x in v] for v in W[1]['E+']]
            for e in (dict(g,W=W),dict(g,b=-(6-q)*g['a']/q-1),dict(g,th=[g['th'][0]+1e3*max(map(abs,g['m']))*np.cosh(hi).prod()]+g['th'][1:]),dict(g,a=g['a']+1e3*(1+abs(g['a'])))): nw+=1; ns+=c5.check_G(e,q,L,H,cap=2)>0
    say('C: S and G certificates valid for check5, (pieces, seconds): %s'%t,not bad and t); say('C: %d damaged S and G certificates; accepted by check5: %d'%(nw,ns),nw>5 and ns==0)
def partD(tmp):
    H=cv.HMIN; cv.HMIN=.07; codes=[]; ops=[]
    def stub(lo,hi): return dict(t='S',mode='stub',p=[]) if rng.random()<.45 else None
    for part in range(8): (r,_)=quiet(cv.run,part,8,60,2.,0.,tmp+'/d',None,None,stub); codes.append(r); ops.append(len(json.load(open(tmp+'/d/open_%d.json'%part))['open']))
    def load():
        R={}
        for r in c5.read(sorted(c5.glob.glob(tmp+'/d/**/closed_*.jsonl',recursive=True))): R.setdefault(tuple(r['b']),set()).add((r['t'],r.get('a')))
        return R,{k for k,v in R.items() if any(a=='S' for a,_ in v)}
    op=sum(ops); R,V=load(); b,cnt=c5.cover(R,V,c5.all_roots(2),0); say('D: random answers: exit codes %s, open boxes of the parts %s, together %d, missing in the covering %d, %s'%(codes,ops,op,len(b),cnt),op>0 and len(b)==op and codes==[int(o>0) for o in ops])      # every part: exit code 1 exactly if it has an open box
    c2=[quiet(cv.run,p,8,60,2.,0.,tmp+'/d/r%d'%p,tmp+'/d/open_%d.json'%p,None,lambda lo,hi:dict(t='S',mode='stub',p=[]))[0] for p in range(8)]; R,V=load(); b,cnt=c5.cover(R,V,c5.all_roots(2),0); K=[k for k,v in R.items() if any(a in('X','S') for a,_ in v)]; miss=[]
    for i in rng.integers(0,len(K),20): miss.append(len(c5.cover({k:v for k,v in R.items() if k!=K[i]},V,c5.all_roots(2),0)[0]))
    say('D: after the resumed runs: exit codes %s, missing %d; one record taken away, 20 times: missing %s'%(c2,len(b),miss),not any(c2) and not b and all(m==1 for m in miss)); r,_=quiet(cv.run,3,8,0,2.,0.,tmp+'/d0'); say('D: no time: exit code %d'%r,r==1); cv.HMIN=H
    bad=0
    for _ in range(4000): k=int(rng.integers(3,8)); a=int(rng.integers(2**(k+1),2**(k+2)*2)); key=(k,a,k,a-int(rng.integers(0,4)),k,int(rng.integers(0,4)),k,int(rng.integers(-3,3))); lo,hi=cv.fl(key); L,U=c5.box_of(key); bad+=cv.in_ray(lo,hi,.02)!=bool(c5.in_ray(L,U,fmpq(200,10000))) or sc.in_M(lo,hi)!=bool(c5.in_M(L,U)) or cv.outside(lo,hi)!=c5.outside(L,U) or (sc.in_L(lo,hi) and not c5.in_L(L,U))
    say('D: regions O, M, L, R of the two programs at 4000 random boxes, contradictions %d'%bad,bad==0)
RTS=[(2,12,2,6,2,0,2,-1),(5,96,5,95,5,0,5,-1),(2,16,2,10,2,5,2,-3),(1,6,1,2,1,1,1,0),(5,250,5,160,5,0,5,-1)]
def partE(tmp):
    r,o=quiet(cv.run,0,1,60,4.,0.,tmp+'/e',None,RTS); op=len(json.load(open(tmp+'/e/open_0.json'))['open']); print('      '+o.strip().split('\n')[-1]); r2,o2=quiet(c5.main,['check5','certs',tmp+'/e',tmp+'/e/valid_0.jsonl','100']); print('      '+'\n      '.join(o2.strip().split('\n')[-4:])); R={}
    for x in c5.read(c5.glob.glob(tmp+'/e/closed_*.jsonl')): R.setdefault(tuple(x['b']),set()).add((x['t'],x.get('a')))
    b,cnt=c5.cover(R,{tuple(x['b']) for x in c5.read([tmp+'/e/valid_0.jsonl'])},RTS,0); say('E: small run (60 s at most): exit codes %d, %d; open %d, missing %d, %s; file %.0f kB'%(r,r2,op,len(b),cnt,os.path.getsize(tmp+'/e/closed_0.jsonl')/1000),r==(op>0) and r2==0 and len(b)==op)
if __name__=='__main__':
    quick='quick' in sys.argv; tmp=tempfile.mkdtemp(); tick=lambda n:print('      %s: %.0f s'%(n,time.time()-T0),flush=True)
    r,_=quiet(c5.test); say('own test of check5',r==0); partA(); tick('A'); partD(tmp); tick('D'); cv.controls(); store=[]; cv.test_boxes(store,full=False); tick('certificates E, S'); partW(store); tick('W'); partB([(n,r,lo,hi) for n,r,lo,hi in store if r['t']=='E']); tick('B'); partC(store); tick('C')
    if not quick:
        E0,S0=cv.EBOX[:],cv.SBOX[:]; cv.EBOX.clear(); cv.SBOX.clear(); st=[]; cv.test_boxes(st,full=True); tick('certificates G'); partC(st); cv.EBOX+=E0; cv.SBOX+=S0; partE(tmp); tick('E')
    shutil.rmtree(tmp); print('RESULT cross5','PASSED' if cv.OK[0] else 'FAILED','%.0f s'%(time.time()-T0)); sys.exit(0 if cv.OK[0] else 1)
