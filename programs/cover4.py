"""Cover of the chamber part X1 = 2 x1 <= XMAX by boxes.  Each box is closed by one of
  M  Theorem M (hand)      L  Theorem L (hand)      O  no point of the chamber
  S  a signature-free certificate with constant multipliers (scover.py; so(5,1) and so(4,2) at once)
  E  one certificate for so(5,1) and one for so(4,2): one-equation certificates with constant parameters (ecover.py; such boxes may contain points of the face X3 = X4 = 0 and of the ray), or, away from the face,
     constant multipliers of the full class (fullcert.py).
Boxes that are still open at half-width HMIN are written to the file OPEN and counted: exit code 1 if there is one (or if the time is over), 0 if everything is closed.
The zone X1 >= 2, X1-X2 <= RAY, X3 <= RAY (so |X4| <= RAY) next to the ray X = (s,s,0,0) is NOT claimed: boxes completely inside it are counted apart ('ray').  With RAY = 0 nothing is left out.
usage: cover4.py PART PARTS SECONDS XMAX RAY OUTDIR [resume FILE]     |     cover4.py test"""
import sys, time, json, os, itertools, warnings; warnings.filterwarnings('ignore'); T0=time.time()
import numpy as np
import scover as sc, ecover as ec, fullcert as fc
HMIN=.0009; PR={}
GP={}
def gcert(x,h,q):
    """full class of fullcert.py (17 points, 6x6 forms), for boxes that keep away from the face"""
    if q not in GP: GP[q]=fc.SDP(q)
    c=np.cosh(x).prod(); sol=GP[q].solve([fc.PY.at(x)]+[fc.PY.at(x+h*np.array(e)) for e in itertools.product((-1,1),repeat=4)],c)
    if sol is None: return None
    V,err=fc.PY.hull(x,h); return sol if fc.verify(sol,V,err,c,q) else None
def ecert(lo,hi,full=True):
    """for q = 2 and q = 1: ('E',parameters,ray) or ('G',multipliers); None if one of them is missing"""
    x,h=(lo+hi)/2,(hi-lo)/2; y=x.copy(); y[2]=max(y[2],0.); y[1]=max(y[1],y[2]); y[2]=max(y[2],abs(y[3])); y[0]=max(y[0],y[1],y[1]+y[2]+y[3]); out={}; r=np.hypot(max(x[2],0),x[3]); away=full and r>1.2*h[2:].max() and r>.03
    if not PR: PR.update({k:ec.Prop(k) for k in (1,2)})
    for q in (2,1):
        for kind in (['G'] if away and q==2 else [])+(['R'] if r*np.cosh(y[0])*np.cosh(y[1])<1 else [])+['E']+(['G'] if away and q==1 else []):
            if kind=='G':
                z=gcert(x,h,q)
                if z is not None: out[q]=('G',z); break
                continue
            p,t=PR[q].solve(y,ray=kind=='R')
            if t>1e-7 and ec.check(x,h,p,q,ray=kind=='R',centre=y): out[q]=('E',p,kind=='R'); break
        else: return None,-1.
    return out,1.
def in_ray(lo,hi,ray): return ray>0 and lo[0]>=2-1e-12 and hi[0]-lo[1]<=ray and hi[2]<=ray
def close(lo,hi):
    x,h=(lo+hi)/2,(hi-lo)/2; C=np.cosh(x[0])*np.cosh(x[1]); e=(max(x[2],0)**2+x[3]**2)*C; hm=h.max(); order=('E','S') if e<.02 else ('S','E')
    for k in order:
        if k=='S' and hm<=.21:
            if sc.solve([sc.at(x)])[1]>1e-9 and ((lo[1]>.05 and e<4 and sc.COTH.box(lo,hi) is not None) or sc.PLAIN.box(lo,hi) is not None): return 'S'
        if k=='E' and hm<=.11 and e<6 and C<900:
            if ecert(lo,hi)[0] is not None: return 'E'
    return None
def split(lo,hi):
    x,h=(lo+hi)/2,(hi-lo)/2; C=np.cosh(x[0])*np.cosh(x[1]); l=max(.4*np.hypot(max(x[2],0),x[3]),.05/np.sqrt(C)); l=np.array([.05,.05,min(l,.05),min(l,.05)]); i=int(np.argmax(h/l)); a,b=hi.copy(),lo.copy(); a[i]=b[i]=x[i]; return [(lo,a),(b,hi)]
def roots(xm,h0=.4):
    n=int(round(xm/h0)); out=[]
    for ix in itertools.product(range(n),range(n),range(n),range(-n,n)):
        lo=np.array(ix)*h0; hi=lo+h0
        if not sc.outside(lo,hi): out.append((lo,hi))
    return out
def run(part,parts,lim,xm,ray,out,resume=None):
    todo=[b for i,b in enumerate(roots(xm)) if i%parts==part]; os.makedirs(out,exist_ok=True); n=len(todo)
    if resume: todo=[(np.array(a),np.array(b)) for a,b in json.load(open(resume))['open']]
    st=dict(O=0,M=0,L=0,S=0,E=0,ray=0); small=[]; last=time.time(); print('part',part,'of',parts,'root boxes',n,'start with',len(todo),flush=True); vol=0.; F=os.path.join(out,'open_%d.json'%part)
    def save(): json.dump(dict(open=[(a.tolist(),b.tolist()) for a,b in todo+small],counts=st),open(F,'w'))
    while todo and time.time()-T0<lim:
        lo,hi=todo.pop()
        if sc.outside(lo,hi): st['O']+=1; continue
        if sc.in_M(lo,hi): st['M']+=1; continue
        if sc.in_L(lo,hi): st['L']+=1; continue
        if in_ray(lo,hi,ray): st['ray']+=1; continue
        k=close(lo,hi)
        if k: st[k]+=1; vol+=np.prod(hi-lo); continue
        if (hi-lo).max()/2<HMIN: small.append((lo,hi)); print('NOT CLOSED',((lo+hi)/2).round(5),flush=True) if len(small)<=40 else None; continue
        todo+=split(lo,hi)
        if time.time()-last>300: last=time.time(); save(); print('%.0f s'%(time.time()-T0),st,'open',len(todo),'not closed',len(small),'volume %.4f'%vol,flush=True)
    save(); ok=not todo and not small; print('RESULT part %d of %d, X1 <= %.2f, ray %.3f:'%(part,parts,xm,ray),'ALL CLOSED' if ok else 'OPEN: %d boxes left, %d at the smallest size'%(len(todo),len(small)),st,'volume %.4f'%vol,'%.0f s'%(time.time()-T0)); return 0 if ok else 1
def test():
    ok=True
    def say(n,g): nonlocal ok; ok&=bool(g); print(('ok     ' if g else 'FAILED ')+n,flush=True)
    b=lambda x,h:(np.array(x,float)-h,np.array(x,float)+h)
    say('S box at (2,1.2,.6,-.3)',sc.box(*b([2,1.2,.6,-.3],.05)) is not None); say('no S certificate on the face',sc.solve([sc.at(np.array([1.5,.8,0,0]))])[1]<1e-7); say('no S certificate at x = 0 (so(3,3) has de Sitter there)',sc.solve([sc.at(np.zeros(4))])[1]<1e-7)
    say('E box with points of the face at (1.5,.8,0,0)',ecert(np.array([1.49,.79,0,-.02]),np.array([1.51,.81,.02,.02]))[0] is not None)
    p,t=ec.Prop(2).solve(np.array([1.5,.8,.02,.01])); say('E certificate for q = 2 is refused for q = 3',t>0 and not ec.check(np.array([1.5,.8,.02,.01]),np.full(4,.002),p,3)); p2=dict(p); p2['zeta']=[0.,0.,0.]; say('damaged certificate is refused',not ec.check(np.array([1.5,.8,.05,-.04]),np.full(4,.002),p2,2))
    say('Theorem M box',sc.in_M(np.array([.3,.1,0,0]),np.array([.75,.3,.1,.1])) and not sc.in_M(np.array([.3,.1,0,-.1]),np.array([.75,.3,.1,.1])))
    # audit with the independent tensor (tensors.py): the inequality behind an E box at random points of the box and random Y of signature (6-q,q), many of them close to the null directions
    from tensors import both,ev; rng=np.random.default_rng(0); worst=0.; n=0
    for lo,hi in (([1.49,.79,0,-.02],[1.51,.81,.02,.02]),([.99,.98,0,-.01],[1.01,1.,.01,.01]),([1.49,1.49,0,-.003],[1.495,1.495,.003,.003]),([1.2,.5,.28,-.12],[1.22,.52,.3,-.1]),([2.9,.05,0,-.01],[2.91,.06,.01,.01])):
        lo,hi=np.array(lo,float),np.array(hi,float); r=ecert(lo,hi)[0]; say('E box %s'%((lo+hi)/2).round(3),r is not None)
        if r is None: continue
        for q in (1,2):
            if r[q][0]!='E': continue
            p,ray=r[q][1:]; y=(lo+hi)/2; y[0]=max(y[0],y[1]+y[2]+y[3]); eps=2*ec.derive(y,p,q)['ck']
            for _ in range(40):
                x=lo+(hi-lo)*rng.random(4)
                if not(x[0]>=x[1]>=x[2]>=abs(x[3]) and x[0]>=x[1]+x[2]+x[3]): continue
                Q,dQ=both(x/2); D=dQ[0]/np.tanh(x[0])
                for k in range(30):
                    M=np.eye(6)[rng.permutation(6)]+rng.normal(size=(6,6))*rng.choice([1.,.1,.01]); O=np.linalg.qr(M.T)[0]; d=np.exp(rng.normal(size=6)*rng.choice([.3,1.5,4])); P=O[:,:6-q]@np.diag(d[:6-q])@O[:,:6-q].T; N=O[:,6-q:]@np.diag(d[6-q:])@O[:,6-q:].T; Y=P-N
                    v=ev(D,Y,Y)-ev(Q,Y,P)-(1+eps)*ev(Q,Y,N); size=np.abs(D).max()*np.sum(np.abs(Y))**2; worst=min(worst,v/size); n+=1
    say('E inequality at %d random (x,Y), worst relative value %.1e'%(n,worst),worst>-1e-13)
    bad=0
    for _ in range(12):
        x=rng.uniform(-.5,2,4); h=rng.uniform(.01,.15,4); V,err=fc.PY.hull(x,h)
        for _ in range(12): v=fc.PY.at(x+h*rng.uniform(-1,1,4)); u=rng.normal(size=V.shape[1]); m=err@np.abs(u)+1e-9*np.abs(V).max(); bad+=not (V@u).min()-m<=v@u<=(V@u).max()+m
    say('hull of fullcert.py contains 144 random points',bad==0)
    x=np.array([1.62,1.44,.09,.08]); h=np.full(4,.04); z=gcert(x,h,2); say('G box (full class) at (1.62,1.44,.09,.08), q = 2',z is not None); w=0.
    for _ in range(3000 if z is not None else 0):
        if _%30==0: y=x+h*rng.uniform(-1,1,4); Q,dQ=both(y/2); D=np.tensordot(z['m'],dQ,1); X=np.diag(np.r_[z['xi'],z['xi']])
        O=np.linalg.qr(rng.normal(size=(6,6)))[0]; d=np.exp(rng.normal(size=6)*rng.choice([.3,1.5,3])); P=O[:,:4]@np.diag(d[:4])@O[:,:4].T; N=O[:,4:]@np.diag(d[4:])@O[:,4:].T; Y=P-N; w=min(w,(ev(D,Y,Y)+ev(Q,Y,X@Y+Y@X)-z['a']*ev(Q,Y,P)+z['b']*ev(Q,Y,N))/np.sum(np.abs(Y))**2)
    say('G inequality at 3000 random (x,Y), worst value %.1e; 4a+2b = %.2f'%(w,4*z['a']+2*z['b'] if z else 0),z is not None and w>-1e-11 and 4*z['a']+2*z['b']>0)
    lo,hi=np.array([2.,1.2,.6,-.3])-.05,np.array([2.,1.2,.6,-.3])+.05; p=sc.PLAIN.box(lo,hi); lam=np.inf; E=[np.outer(a,b)+np.outer(b,a) for i,a in enumerate(np.eye(6)) for b in np.eye(6)[i:]]
    for _ in range(20):
        x=lo+(hi-lo)*rng.random(4); Q,dQ=both(x/2); W=np.diag(np.r_[p[4:7],p[4:7]]); F=np.array([[ev(np.tensordot(p[:4],dQ,1),A,B)-(ev(Q,A,W@B+B@W)+ev(Q,B,W@A+A@W))/4 for B in E] for A in E]); lam=min(lam,np.linalg.eigvalsh(F)[0])
    say('S form, full 21x21 matrix at 20 random points of a box, smallest eigenvalue %.2e'%lam,lam>0)
    print('RESULT test','PASSED' if ok else 'FAILED','%.0f s'%(time.time()-T0)); return 0 if ok else 1
if __name__=='__main__':
    a=sys.argv; sys.exit(test() if a[1]=='test' else run(int(a[1]),int(a[2]),float(a[3]),float(a[4]),float(a[5]),a[6],a[8] if len(a)>8 else None))
