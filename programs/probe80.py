"""Interval test, search at single points (floating point; 'nothing found' proves nothing).
usage: probe80.py DIR SECONDS OUTFILE"""
import sys, json, glob, time, random
import numpy as np
import cover5 as c5
import scover as sc, ecover as ec
T0=time.time(); JS=(3,0,-3,-8)
def one(X):
    X=np.array(X,float); s=min(.00025,max(X[2],1e-6)/64); h0=np.array([.00025,.00025,s,s]); res=dict(X=X.tolist())
    if not c5.PR: c5.PR.update({k:ec.Prop(k) for k in (1,2)})
    t=sc.solve([sc.at(X)])[1]; res['tS']=float(t); res['S']=None
    for j in JS:
        if any(m.box(X-h0*2.**j,X+h0*2.**j) is not None for m in (sc.COTH,sc.PLAIN)): res['S']=j; break
    for q in (2,1):
        T=[]; res['E%d'%q]=None
        for ray,soft in ((True,True),(True,False),(False,True),(False,False)):
            p,t=c5.PR[q].solve(X,ray=ray,soft=soft); T.append(float(t))
            if t>1e-9:
                d=ec.derive(X,p,q)
                for j in JS:
                    if res['E%d'%q] is not None and j<=res['E%d'%q]: break
                    if ec.check(X,h0*2.**j,d,q,ray=ray): res['E%d'%q]=j; break
        res['tE%d'%q]=max(T); res['G%d'%q]=None; t1=time.time()
        if res['S'] is None and res['E%d'%q] is None:
            for j in JS:
                if c5.gcert(X,h0*2.**j,q) is not None: res['G%d'%q]=j; break
            res['sec%d'%q]=round(time.time()-t1,1)
    res['closed']=res['S'] is not None or all(res['E%d'%q] is not None or res['G%d'%q] is not None for q in (1,2)); return res
def line(r):
    f=lambda v:'  -' if v is None else '%3d'%v; X=r['X']; return 'X1 %.5f X1-X2 %.5f X3 %.6f X4 %.6f  t(S) %.1e t(E2) %.1e t(E1) %.1e  S %s E2 %s G2 %s E1 %s G1 %s  %s'%(X[0],X[0]-X[1],X[2],X[3],r['tS'],r['tE2'],r['tE1'],f(r['S']),f(r['E2']),f(r['G2']),f(r['E1']),f(r['G1']),'closed' if r['closed'] else 'NOTHING FOUND')
def main(D,lim,out):
    W=open(out,'w'); rng=random.Random(3); groups=[]
    for f in sorted(glob.glob(D+'/**/open_*.json',recursive=True)):
        B=[tuple(k) for k in json.load(open(f))['open']]; B=[k for k in B if .5**(min(k[0::2])+2)<.0004]; rng.shuffle(B); P=[]
        for k in B[:13 if len(B)==13 else 8]:
            lo,hi=c5.fl(k); x=(lo+hi)/2; x[2]=max(x[2],abs(x[3])); x[1]=max(x[1],x[2]); x[0]=max(x[0],x[1],x[1]+x[2]+x[3]); P.append(x)
        if P: groups.append(('open boxes of '+'/'.join(f.split('/')[-2:]),P,0))
    grid=[(X1,X1-d,v/np.cosh(X1)**2,v/np.cosh(X1)**2) for d in (.021,.1,.05,.2) for X1 in (2.,2.5,3.,3.5,3.9) for v in (.05,.1,.2,.4,.8,1.6,3.2) if 2*v/np.cosh(X1)**2<=d]; groups.append(('grid X3 = X4 = v/cosh(X1)^2, v = .05 .. 3.2',grid,lim))
    edge=[(X1,X1-D/C2,(1+r)*w*D/C2/2,(1-r)*w*D/C2/2) for X1 in (2.,1.9,1.8,1.7,1.6) for D in (2.6,2.9,3.2,3.6,4.) for C2 in (float(np.cosh(X1)**4),) for w in (.995,.94) for r in (0.,.17)]; groups.insert(max(len(groups)-1,0),('edge X3+X4 = X1-X2 for X1 <= 2',edge,0))
    low=[(X1,X1-d,w/np.cosh(X1)**4,w/np.cosh(X1)**4) for d in (.0205,.03,.05,.1) for X1 in (2.,2.1,2.25,2.5,2.75,3.) for w in (1.,1.5,1.9,2.05) if 2*w/np.cosh(X1)**4<=d]; groups.insert(max(len(groups)-1,0),('just below region T, X1 >= 2',low,0))
    groups=[(n,P,lim*(1 if i==len(groups)-1 else .6*(i+1)/(len(groups)-1))) for i,(n,P,_) in enumerate(groups)]; allr=[]
    for n,P,end in groups:
        print('==',n,flush=True); R=[]
        for X in P:
            if time.time()-T0>end: break
            r=one(X); r['group']=n; R.append(r); W.write(json.dumps(r)+'\n'); W.flush(); print(line(r),flush=True)
        allr+=R; print('RESULT probe, %s: %d of %d points tried; S %d, E2 %d, G2 %d, E1 %d, G1 %d; closed %d, nothing found %d'%(n,len(R),len(P),*[sum(r[k] is not None for r in R) for k in ('S','E2','G2','E1','G1')],sum(r['closed'] for r in R),sum(not r['closed'] for r in R)),flush=True)
    print('RESULT probe, all: %d points, closed %d, nothing found %d, %.0f s'%(len(allr),sum(r['closed'] for r in allr),sum(not r['closed'] for r in allr),time.time()-T0))
if __name__=='__main__': main(sys.argv[1],float(sys.argv[2]),sys.argv[3])
