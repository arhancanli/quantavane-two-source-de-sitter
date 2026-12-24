"""Cover of the chamber part X1 = 2 x1 <= XMAX by boxes; every certificate is stored.  Each box is closed by one of
  M  Theorem M (hand)      L  Theorem L (hand)      O  no inner point of the chamber
  S  a signature-free certificate with constant multipliers (scover.py; so(5,1) and so(4,2) at once)
  E  one certificate for so(5,1) and one for so(4,2): one-equation certificates with constant parameters (ecover.py; such boxes may contain points of the face X3 = X4 = 0 and of the ray), or, away from the face,
     constant multipliers of the full class (fullcert.py).
Boxes are exact: key (k1,i1,...,k4,i4) = product of the intervals [i,i+1]/2^(k+1); all ends, centres and half-widths are exact floating-point numbers, neighbours share the same number.
Files: OUT/closed_PART.jsonl, one record per line: {"b":key,"t":letter} for O, M, L, R (zone near the ray); {"b","t":"X","a":axis} = box was halved; {"b","t":"S","mode","p"}; {"b","t":"E","q1":{..},"q2":{..}} with f = "E" or "G".  check5.py reads them.
       OUT/open_PART.json: keys of the boxes that are still open at half-width HMIN or for lack of time: exit code 1 if there is one, 0 if everything is closed.
The zone X1 >= 2, X1-X2 <= RAY, X3 <= RAY (so |X4| <= RAY) next to the ray X = (s,s,0,0) is NOT claimed: boxes completely inside it are counted apart ('ray').  With RAY = 0 nothing is left out.
usage: cover5.py PART PARTS SECONDS XMAX RAY OUTDIR [resume FILE]     |     cover5.py test"""
import sys, time, json, os, itertools, warnings; warnings.filterwarnings('ignore'); T0=time.time()
import numpy as np
import scover as sc, ecover as ec, fullcert as fc
HMIN=.0004; PR={}; GP={}
def outside(lo,hi):
    """the box contains no INNER point of the chamber (all numbers are multiples of 2^-13 below 2^3, so every operation here is exact).  Such boxes are not needed: the chamber part X1 <= XMAX is convex with inner points, the other boxes are
    finitely many closed sets that contain all inner points, so their union contains the closure, that is everything"""
    return hi[0]<=lo[1] or hi[1]<=lo[2] or hi[2]<=max(lo[3],-hi[3],0) or hi[0]<=lo[1]+lo[2]+lo[3]
def fl(k): return np.array([k[2*r+1]/2.**(k[2*r]+1) for r in range(4)]),np.array([(k[2*r+1]+1)/2.**(k[2*r]+1) for r in range(4)])
def child(k,r,i): k=list(k); k[2*r]+=1; k[2*r+1]=2*k[2*r+1]+i; return tuple(k)
def gcert(x,h,q):
    """full class of fullcert.py (17 points, 6x6 forms), for boxes that keep away from the face"""
    if q not in GP: GP[q]=fc.SDP(q)
    c=np.cosh(x).prod(); sol=GP[q].solve([fc.PY.at(x)]+[fc.PY.at(x+h*np.array(e)) for e in itertools.product((-1,1),repeat=4)],c)
    if sol is None: return None
    sol=fc.final(sol,q); V,err=fc.PY.hull(x,h)
    if not fc.verify(sol,V,err,c,q): return None
    # stored form: multipliers of the forms themselves, not divided by c = prod cosh x_r (m, a, b, xi are the same, W and th get the factor c)
    return dict(f='G',m=sol['m'].tolist(),a=sol['a'],b=sol['b'],xi=sol['xi'].tolist(),th=(sol['th']*c).tolist(),W=[{k:(M*c).tolist() for k,M in w.items()} for w in sol['W']])
def ecert(lo,hi,full=True):
    """records for q = 2 and q = 1, None if one of them is missing"""
    x,h=(lo+hi)/2,(hi-lo)/2; y=x.copy(); y[2]=max(y[2],0.); y[1]=max(y[1],y[2]); y[2]=max(y[2],abs(y[3])); y[0]=max(y[0],y[1],y[1]+y[2]+y[3]); out={}; r=np.hypot(max(x[2],0),x[3]); away=full and r>1.2*h[2:].max() and r>.03
    if not PR: PR.update({k:ec.Prop(k) for k in (1,2)})
    for q in (2,1):
        for kind in (['G'] if away and q==2 else [])+(['Rs','R'] if r*np.cosh(y[0])*np.cosh(y[1])<1 else [])+['Es','E']+(['G'] if away and q==1 else []):
            if kind=='G':
                z=gcert(x,h,q)
                if z is not None: out['q%d'%q]=z; break
                continue
            ray=kind[0]=='R'; p,t=PR[q].solve(y,ray=ray,soft=len(kind)>1)          # s: other margins in the proposal
            if t>1e-7:
                d=ec.derive(y,p,q)
                if ec.check(x,h,d,q,ray=ray): out['q%d'%q]=dict(f='E',ray=ray,**d); break
        else: return None
    return out
def in_ray(lo,hi,ray): return ray>0 and lo[0]>=2 and hi[0]-lo[1]<=ray and hi[2]<=ray
def close(lo,hi):
    """record of a certificate for the box, or None"""
    x,h=(lo+hi)/2,(hi-lo)/2; C=np.cosh(x[0])*np.cosh(x[1]); e=(max(x[2],0)**2+x[3]**2)*C; hm=h.max(); order=('E','S') if e<.02 else ('S','E')
    for k in order:
        if k=='S' and hm<=.21:
            if sc.solve([sc.at(x)])[1]>1e-9:
                for n,md in ((('coth',sc.COTH),) if lo[1]>.05 and e<4 else ())+(('plain',sc.PLAIN),):
                    p=md.box(lo,hi)
                    if p is not None: return dict(t='S',mode=n,p=[float(v) for v in p])
        if k=='E' and hm<=.126 and e<6 and C<900:
            z=ecert(lo,hi)
            if z is not None: return dict(t='E',**z)
    return None
def axis(lo,hi):
    x,h=(lo+hi)/2,(hi-lo)/2; C=np.cosh(x[0])*np.cosh(x[1]); l=max(.4*np.hypot(max(x[2],0),x[3]),.05/np.sqrt(C)); l=np.array([.05,.05,min(l,.05),min(l,.05)]); return int(np.argmax(h/l))
def roots(xm):
    n=int(round(2*xm)); assert n==2*xm; return [k for k in ((0,a,0,b,0,c,0,d) for a,b,c,d in itertools.product(range(n),range(n),range(n),range(-n,n))) if not outside(*fl(k))]
def run(part,parts,lim,xm,ray,out,resume=None,rts=None,cl=None):
    """rts: list of keys instead of the root boxes; cl: function instead of close (both for the tests)"""
    t0=time.time() if rts or cl else T0; cl=cl or close; todo=list(rts) if rts else [b for i,b in enumerate(roots(xm)) if i%parts==part]; os.makedirs(out,exist_ok=True); n=len(todo); tag=''
    if resume: todo=[tuple(k) for k in json.load(open(resume))['open']]; tag=' RESUMED from %s (%d boxes; only these are treated here)'%(resume,len(todo))
    st=dict(O=0,M=0,L=0,S=0,E=0,ray=0); small=[]; last=time.time(); print('part',part,'of',parts,'root boxes',n,'start with',len(todo),flush=True); vol=0.; F=os.path.join(out,'open_%d.json'%part); W=open(os.path.join(out,'closed_%d%s.jsonl'%(part,'_r%d'%time.time_ns() if resume else '')),'w')
    def rec(k,t,**d): W.write(json.dumps(dict(b=k,t=t,**d))+'\n')
    def save(): W.flush(); json.dump(dict(open=todo+small,counts=st),open(F,'w'))
    while todo and time.time()-t0<lim:
        k=todo.pop(); lo,hi=fl(k)
        if time.time()-last>300: last=time.time(); todo.append(k); save(); todo.pop(); print('%.0f s'%(time.time()-t0),st,'open',len(todo),'not closed',len(small),'volume %.4f'%vol,flush=True)
        t='O' if outside(lo,hi) else 'M' if sc.in_M(lo,hi) else 'L' if sc.in_L(lo,hi) else 'R' if in_ray(lo,hi,ray) else None
        if t: st['ray' if t=='R' else t]+=1; rec(k,t); continue
        z=cl(lo,hi)
        if z: st[z['t']]+=1; vol+=np.prod(hi-lo); rec(k,**z); continue
        if (hi-lo).max()/2<HMIN:
            small.append(k)
            if len(small)<=40: print('NOT CLOSED',((lo+hi)/2).round(5),flush=True)
            continue
        r=axis(lo,hi); rec(k,'X',a=r); todo+=[child(k,r,0),child(k,r,1)]
    save(); W.close(); ok=not todo and not small; print('RESULT part %d of %d, X1 <= %.2f, ray %.3f:'%(part,parts,xm,ray),'ALL CLOSED' if ok else 'OPEN: %d boxes left, %d at the smallest size'%(len(todo),len(small)),st,'volume %.4f'%vol,'%.0f s'%(time.time()-t0)+tag); return 0 if ok else 1
OK=[True]
def say(n,g): OK[0]&=bool(g); print(('ok     ' if g else 'FAILED ')+n,flush=True)
def randY(rng,q,kind):
    M=np.eye(6)[rng.permutation(6)]+rng.normal(size=(6,6))*kind; O=np.linalg.qr(M.T)[0]; d=np.exp(rng.normal(size=6)*rng.choice([.3,1.5,4])); return O[:,:6-q]@np.diag(d[:6-q])@O[:,:6-q].T,O[:,6-q:]@np.diag(d[6-q:])@O[:,6-q:].T
def rem(rec,q,X,Y,P,N,both,ev):
    """the inequality behind a record for q, from the independent tensor, divided by its size; must be >= 0"""
    Q,dQ=both(X/2)
    if rec['f']=='E': D=dQ[0]/np.tanh(X[0]); v=ev(D,Y,Y)-ev(Q,Y,P)-(1+2*rec['ck'])*ev(Q,Y,N); s=np.abs(D).max()
    else: D=np.tensordot(rec['m'],dQ,1); x=np.diag(np.r_[rec['xi'],rec['xi']]); v=ev(D,Y,Y)+ev(Q,Y,x@Y+Y@x)-rec['a']*ev(Q,Y,P)+rec['b']*ev(Q,Y,N); s=np.abs(D).max()+(abs(rec['a'])+abs(rec['b']))*np.abs(Q).max()
    return v/(s*np.sum(np.abs(Y))**2)
def points(rng,lo,hi,n):
    """n points of the box in the chamber, corners and walls weighted"""
    k=0
    for _ in range(500*n):
        if k==n: return
        X=lo+(hi-lo)*np.where(rng.random(4)<.35,rng.integers(0,2,4),rng.random(4)); X[2]=max(X[2],abs(X[3])); X[1]=max(X[1],X[2]); X[0]=max(X[0],X[1],X[1]+X[2]+X[3])
        if (X<=hi).all(): k+=1; yield X
def descent(rec,q,X,rng,both,ev,n=3):
    """minimise the inequality over Y of signature (6-q,q)"""
    from scipy.optimize import minimize
    Q,dQ=both(X/2); best=np.inf
    if rec['f']=='E': D=dQ[0]/np.tanh(X[0]); A=D; a,b=1.,-(1+2*rec['ck'])
    else: xi=np.r_[rec['xi'],rec['xi']]; w=xi[:,None]+xi[None]; A=np.tensordot(rec['m'],dQ,1)+(w[:,:,None,None]+w[None,None])*Q/2; a,b=rec['a'],rec['b']
    sz=np.abs(A).max(); F=lambda T,Y,Z:np.sum(np.tensordot(Y,T,2)*Z)
    def f(v):
        K=np.zeros((6,6)); K[np.triu_indices(6,1)]=v[:15]; K=K-K.T; O=O0@np.linalg.solve(np.eye(6)+K,np.eye(6)-K); d=np.exp(np.clip(v[15:],-6,6)); d=d/np.linalg.norm(d); P=O[:,:6-q]*d[:6-q]@O[:,:6-q].T; N=O[:,6-q:]*d[6-q:]@O[:,6-q:].T; Y=P-N; return (F(A,Y,Y)-a*F(Q,Y,P)+b*F(Q,Y,N))/sz
    for t in range(n): O0=np.eye(6)[rng.permutation(6)] if t%2 else np.linalg.qr(rng.normal(size=(6,6)))[0]; best=min(best,minimize(f,np.r_[rng.normal(size=15)*.2,rng.normal(size=6)],method='L-BFGS-B',options=dict(maxiter=25)).fun)
    return best
EBOX=[('face at (1.5,.8)',[1.49,.79,0,-.02],[1.51,.81,.02,.02]),('ray at 1',[.99,.98,0,-.01],[1.01,1.,.01,.01]),('ray at 1.5',[1.49,1.49,0,-.003],[1.495,1.495,.003,.003]),('x4 < 0',[1.2,.5,.28,-.12],[1.22,.52,.3,-.1]),('axis at 2.9',[2.9,.05,0,-.01],[2.91,.06,.01,.01]),
    ('ray at 2',[1.994,1.994,0,-.001],[1.996,1.996,.001,.001]),('face at (3.9,2.5)',[3.898,2.498,0,-.004],[3.902,2.502,.004,0]),('tube at (3.9,.3)',[3.89,.29,.015,.015],[3.91,.31,.025,.025]),('axis at 3.95',[3.94,.02,0,-.01],[3.96,.04,.02,.01]),('ray at 3.9',[3.9,3.9,0,-.0002],[3.9002,3.9002,.0002,.0002])]
SBOX=[('S at (2,1.2,.6,-.3)',[2,1.2,.6,-.3],.05),('S at (3.9,3.9,3.9,-3.9)',[3.9,3.9,3.9,-3.9],.01),('S at (3.9,2,1.9,-1.9)',[3.9,2,1.9,-1.9],.01),('S at (3.9,1.3,1.3,1.29)',[3.9,1.3,1.3,1.29],.01),('S at (3.95,3.9,.6,-.58)',[3.95,3.9,.6,-.58],.005)]
GBOX=[('G at (1.62,1.44,.09,.08)',[1.62,1.44,.09,.08],(.04,.02),(2,)),('G at (3.6,2,.8,-.3)',[3.6,2,.8,-.3],(.04,.02,.01),(2,1))]
def test_boxes(store,full=True):
    """builds the certificates of the lists above, tests the inequalities with the independent tensor and puts the records (with exact rational-friendly boxes) into `store`"""
    from tensors import both,ev; rng=np.random.default_rng(0)
    for n,lo,hi in EBOX:
        lo,hi=np.array(lo,float),np.array(hi,float); c=(lo+hi)/2; c[2:]=np.where(lo[2:]*hi[2:]<=0,0,c[2:]); far=lo[0]>2
        for f in (1,.5,.25,.1):       # smaller boxes if the first one is not closed
            l,h=np.round((c+f*(lo-c))*2**20)/2**20,np.round((c+f*(hi-c))*2**20)/2**20; r=ecert(l,h,full=False)
            if r is not None: break
        lo,hi=l,h
        if r is None: print('note   ' if far else 'FAILED ','no E certificate:',n,flush=True); OK[0]&=far; continue
        n+=' (size %.2f)'%f
        w=min(rem(r['q%d'%q],q,X,P-N,P,N,both,ev) for q in (1,2) for X in points(rng,lo,hi,8) for P,N in (randY(rng,q,rng.choice([1.,.1,.01])) for _ in range(20))); X=next(points(rng,lo,hi,1000)); v=min(descent(r['q%d'%q],q,X,rng,both,ev,2) for q in (1,2)); say('E box, %s, ray form %s: inequality at random (x,Y) %.1e, by descent %.1e'%(n,(r['q1']['ray'],r['q2']['ray']),w,v),w>-1e-13 and v>-1e-12); store.append((n,dict(t='E',**r),lo,hi))
    E=[np.outer(a,b)+np.outer(b,a) for i,a in enumerate(np.eye(6)) for b in np.eye(6)[i:]]
    for n,x,h in SBOX:
        x=np.round(np.array(x,float)*2**20)/2**20; h=round(h*2**20)/2**20; got=[]
        for m,md in (('coth',sc.COTH),('plain',sc.PLAIN)):
            p=md.box(x-h,x+h)
            if p is None: continue
            lam=np.inf; k=6 if m=='coth' else 4
            for X in points(rng,x-h,x+h,6):
                Q,dQ=both(X/2); c,s=np.cosh(X),np.sinh(X); W=np.diag(np.r_[p[k:],p[k:]]); mm=p[:4] if k==4 else np.array([p[0]*c[0]/s[0]+p[2],p[1]*c[1]/s[1]+p[3],p[4],p[5]]); D=np.tensordot(mm,dQ,1); F=np.array([[ev(D,A,B)-(ev(Q,A,W@B+B@W)+ev(Q,B,W@A+A@W))/4 for B in E] for A in E]); d=1/np.sqrt(np.maximum(np.diag(F),1e-300)); lam=min(lam,np.linalg.eigvalsh(F*d[:,None]*d)[0])
            got.append((m,float('%.1e'%lam))); store.append((n+' '+m,dict(t='S',mode=m,p=[float(v) for v in p]),x-h,x+h))
        say('%s: full 21x21 form, smallest eigenvalue (scaled) %s'%(n,got),got and all(l>0 for _,l in got))
    for n,x,hs,qs in GBOX if full else []:
        x=np.round(np.array(x,float)*2**20)/2**20
        for q in qs:
            for h in hs:
                h=round(h*2**20)/2**20; z=gcert(x,np.full(4,h),q)
                if z is not None: break
            if z is None: print('note   ' if x[0]>2 else 'FAILED ',n,'q = %d: no certificate'%q,flush=True); OK[0]&=bool(x[0]>2); continue
            w=min(rem(z,q,X,P-N,P,N,both,ev) for X in points(rng,x-h,x+h,20) for P,N in (randY(rng,q,1.) for _ in range(20))); v=descent(z,q,x,rng,both,ev,2); say('%s, q = %d, half-width %.3f: inequality at random (x,Y) %.1e, by descent %.1e'%(n,q,h,w,v),w>-1e-12 and v>-1e-12); store.append((n+' q%d'%q,dict(t='G',q=q,c=z),x-h,x+h))
def controls():
    F=lambda v:np.array(v,float); f8=lambda v:np.full(4,v)
    say('no S certificate on the face',sc.solve([sc.at(F([1.5,.8,0,0]))])[1]<1e-7); say('no S certificate at x = 0 (so(3,3) has de Sitter there)',sc.solve([sc.at(np.zeros(4))])[1]<1e-7)
    x=F([1.5,.8,.02,.01]); p,t=ec.Prop(2).solve(x); d=ec.derive(x,p,2); say('E certificate for q = 2 is accepted, and refused for q = 3 (by the last inequality eps q < 6-2q)',t>0 and ec.check(x,f8(.002),d,2) and not ec.check(x,f8(.002),d,3)); say('damaged certificate is refused',not ec.check(F([1.5,.8,.05,-.04]),f8(.002),dict(d,zeta=[0.,0.,0.]),2))
    say('Theorem M box',sc.in_M(F([.3,.1,0,0]),F([.75,.3,.1,.1])) and not sc.in_M(F([.3,.1,0,-.1]),F([.75,.3,.1,.1])))
    R=roots(4.); say('root boxes of X1 <= 4: %d, ends exact, neighbours share walls'%len(R),all((fl(k)[1]==fl(child(k,0,1))[1]).all() and (fl(child(k,2,0))[1][2]==fl(child(k,2,1))[0][2]) for k in R[::7]))
def test():
    controls(); test_boxes([]); print('RESULT cover5 test','PASSED' if OK[0] else 'FAILED','%.0f s'%(time.time()-T0)); return 0 if OK[0] else 1
if __name__=='__main__':
    a=sys.argv; sys.exit(test() if a[1]=='test' else run(int(a[1]),int(a[2]),float(a[3]),float(a[4]),float(a[5]),a[6],a[8] if len(a)>8 and a[7]=='resume' else None) if len(a) in (7,9) else print(__doc__) or 2)
