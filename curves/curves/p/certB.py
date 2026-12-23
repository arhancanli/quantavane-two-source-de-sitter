"""PROGRAM B (shares no code with certA.py/charts.py).  Input: all ten-dimensional equations of the paper, Section 2, as exact polynomials (forms on the Lie algebra: ../../two/check2c/lib.py, the second reader code);
a basis of their linear span over Q is taken by exact elimination, so a zero of the chosen square system is a zero of EVERY ten-dimensional equation.  Interval arithmetic with end points and directed rounding (nextafter),
classical Krawczyk boxes with a fixed midpoint (no linear path), consecutive boxes linked.  Tachyon: exact second-order series of the potential (Vser of lib.py) along fixed rational directions.
usage: certB.py FAMILY [''|eq|dir|tsign]     needs start.json and lib.py, fast.py beside it or in check2c"""
import sys,os,time,json,numpy as np
from itertools import combinations
HERE=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True; sys.path[:0]=[HERE,HERE+'/../../two/check2c']
import lib; from lib import form,alg,d,dot,wedge,Vser
from fractions import Fraction as QQ
class PE:
    """polynomial over Q: {sorted tuple of variable numbers: coefficient}"""
    __slots__=('t','n')
    def __init__(s,t,n): s.t={k:v for k,v in t.items() if v}; s.n=n
    def _o(s,o): return o if isinstance(o,PE) else PE({():QQ(o)},s.n)
    def __add__(s,o):
        r=dict(s.t)
        for k,v in s._o(o).t.items(): r[k]=r.get(k,0)+v
        return PE(r,s.n)
    __radd__=__add__
    def __neg__(s): return PE({k:-v for k,v in s.t.items()},s.n)
    def __sub__(s,o): return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,o):
        if not isinstance(o,PE): return PE({k:v*o for k,v in s.t.items()},s.n)
        r={}
        for k,v in s.t.items():
            for l,w in o.t.items(): m=tuple(sorted(k+l)); r[m]=r.get(m,0)+v*w
        return PE(r,s.n)
    __rmul__=__mul__
    def __truediv__(s,o): return s*(QQ(1)/QQ(o))
    def __bool__(s): return bool(s.t)
    def __eq__(s,o): return not (s-o).t
    def __ne__(s,o): return bool((s-o).t)
    def terms(s): return [(tuple(k.count(i) for i in range(s.n)),v) for k,v in s.t.items()]
def ring(names,_): n=len(names); return (lambda x:x if isinstance(x,PE) else PE({():QQ(x)},n),*[PE({(i,):QQ(1)},n) for i in range(n)])
UN='a ri tau h w g cn c1 c2 b1 b2 b3 z1 z2 z3 p1 p2 p3 u1 u2 u3 q1 q2 l1 l2'.split()
R,*G=ring(UN,QQ); X=dict(zip(UN,G)); hf=QQ(1,2)
class TT:            # T with the two operations lib.eqs needs
    pass
def tensors(x,al,L=None):
    f=alg({'145':x['a'],'415':al,'425':x['b1'],'435':x['b2'],'465':x['b3']}); O=0*x['a']
    H=form({'152':-x['z1'],'153':-x['z2'],'156':-x['z3'],'536':x['c1'],'562':x['c2'],'523':x['cn'],'236':x['h']}); F2=form({'36':x['u1'],'62':x['u2'],'23':x['u3'],'52':-x['l1'],'53':-x['l2'],'15':x['w'],'16':x['tau']})
    F4=form({'4136':-x['p1'],'4162':-x['p2'],'4123':-x['p3'],'1452':x['q1'],'1453':x['q2'],'2346':x['g']}); return f,H,F2,F4
def tendim(x,al,T,sg4=1,sT=1):
    """every ten-dimensional equation, own text; one D6 set along 4,5,6-normal directions, dF2=-T e456, O4 along e4"""
    f,H,F2,F4=tensors(x,al); A2,A4,H2=dot(F2,F2),dot(F4,F4),dot(H,H); t4=4+T+A2+A4; t6=-sT*T; r=[]
    r+=[t4+t6-A2-A4-4, t4+3*t6+2*H2-3*A2-A4]; Ri=lib.ricci(f)
    for i in range(6):
        for j in range(i,6):
            v=Ri[i][j]-hf*sum((dot(lib.iota(W,i),lib.iota(W,j)) for W in (H,F2,F4)),0*T)
            if i==j: v+=QQ(1,4)*(t4+t6+A2+A4)-(hf*t4 if i==3 else 0)-(hf*t6 if i in(0,1,2) else 0)
            r.append(v)
    s=lib.lin((1,d(F2,f)),(1,{(3,4,5):T})); r+=list(d(H,f).values())+list(s.values())+list(lib.lin((1,d(F4,f)),(-1,wedge(H,F2)),(-sg4*t4,{(0,1,2,4,5):1})).values())+list(wedge(H,F4).values())
    cnt=[len(r)]
    r+=[dot(d({p:1},f),H)+dot(wedge({p:1},F2),F4) for p in combinations(range(6),2)]+[dot(d({(p,):1},f),F2)-dot(wedge(H,{(p,):1}),F4) for p in range(6)]+[dot(d({p:1},f),F4) for p in combinations(range(6),3)]
    return [y for y in r if not isinstance(y,int)],t4
def reduce_ari(p):   # a*ri=1
    o={}
    for m,c in p.terms(): k=min(m[0],m[1]); m=(m[0]-k,m[1]-k)+m[2:]; o[m]=o.get(m,0)+c
    return {k:c for k,c in o.items() if c}
def basis(L):
    """exact basis (echelon) of the span over Q of polynomials given as dicts"""
    B=[]
    for p in L:
        p=dict(p)
        for q,lead in B:
            if lead in p:
                c=p[lead]/q[lead]
                for k,v in q.items():
                    p[k]=p.get(k,0)-c*v
                    if p[k]==0: del p[k]
        if p: B.append((p,min(p)))
    return [q for q,_ in B]
# ---- charts: unscaled variable -> list of (coefficient, power of t, tuple of new variables)
def mulp(P,Q_):
    o={}
    for (p,v),c in P.items():
        for (q,w),e in Q_.items(): k=(p+q,tuple(sorted(v+w))); o[k]=o.get(k,0)+c*e
    return o
def addp(*Ps):
    o={}
    for c,P in Ps:
        for k,v in P.items(): o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if v}
def chart(fam,end):
    v=lambda n,p,c=1:{(p,(n,)):QQ(c)}; h=hf; Z={}
    if end=='low':
        E={1:'Dh 2 Sh -2 Dc 2 Sc -2 Dg 2 DA1 1 DA2 2 SA1 -3 SA2 -2 DB1 3 DB2 2 SB1 -1 SB2 -2 Dr 2 Sr -2 C1 3 s 3 k1 3 k2 2 m1 3 m2 2',2:'Dh 3 Sh -3 Dc 2 Sc -2 Dg 2 DA1 3 DA2 2 SA1 -1 SA2 -2 DB1 1 DB2 2 SB1 -3 SB2 -2 Dr 2 Sr -2 C1 3 s 3 k1 2 k2 3 m1 2 m2 3',
           3:'Dh 3 Sh -3 Dc 2 Sc -2 Dg 2 DA1 1 SA1 -3 DB1 1 SB1 -3 DA2 3 DB2 3 Dr 2 Sr -2 Ds 2 Ss -2 C1 3 C2 3 k1 2 k2 4 m1 2 m2 4'}[fam].split(); E=dict(zip(E[::2],map(int,E[1::2]))); V=lambda n:v(n,E[n]) if n in E else {}
        c=dict(h=addp((h,V('Sh')),(h,V('Dh'))),w=addp((h,V('Dh')),(-h,V('Sh'))),cn=addp((h,V('Sc')),(h,V('Dc'))),tau=addp((h,V('Sc')),(-h,V('Dc'))),a=v('aa',0),ri=v('ri',0)); c['g']=addp((1,V('Dg')),(1,c['tau']),(-6,c['ri']),(1,c['a']))
        for A,p in ('Ap','Bq'):
            for i in '12': c[A+i]=addp((h,V('D'+A+i)),(h,V('S'+A+i))); c[p+i]=addp((h,V('D'+A+i)),(-h,V('S'+A+i)))
        c['r']=addp((h,V('Dr')),(h,V('Sr'))); c['P1']=addp((h,V('Dr')),(-h,V('Sr'))); c['s']=V('s'); c['P2']={}
        if fam==3: c.update(A2={},B2={},p2=v('DA2',3),q2=v('DB2',3),s=addp((h,V('Ds')),(h,V('Ss'))),P2=addp((h,V('Ds')),(-h,V('Ss'))))
        for n in 'C1 C2 k1 k2 m1 m2'.split(): c[n]=V(n)
        names=list(E)+['aa','ri']; extra=[{(0,('aa','aa')):QQ(1),(0,()):QQ(-8),(2,()):QQ(-1)},{(0,('aa','ri')):QQ(1),(0,()):QQ(-1)}]
    else:
        E={2:'tau -1 cn -1 g -1 w -1 h -1 B1 -1 q1 -1 m1 -1 s 1 A1 1 p1 1 k1 1 C1 0 P1 0 r 0 A2 0 B2 0 p2 0 q2 0 k2 0 m2 0',3:'tau -1 cn -1 g -1 w -1 h -1 A1 -1 B1 -1 p1 -1 q1 -1 k1 -1 m1 -1 p2 1 q2 1 k2 1 m2 1 C1 0 C2 0 P1 0 P2 0 r 0 s 0',
           1:'T0 0 tau_ 1 cn_ 1 g_ 1 A_ 1 p1 -1 k1 0 h_ 2 w 2 s 2 m1 2 A2 1 B1 1 B2 1 p2 1 q1 1 q2 1 k2 0 m2 0 C1 0 P1 0 r 0'}[fam].split(); E=dict(zip(E[::2],map(int,E[1::2]))); c={n:(v(n,E[n]) if n in E else {}) for n in 'tau cn g w h A1 A2 B1 B2 p1 p2 q1 q2 k1 k2 m1 m2 C1 C2 P1 P2 r s'.split()}; c['a']={(-1,()):QQ(1)}; c['ri']={(1,()):QQ(1)}; extra=[]
        if fam==1: c['tau']=addp((1,v('T0',-1)),(1,v('tau_',1))); c['cn']=addp((-h,c['a']),(1,v('cn_',1))); c['g']=addp((h,c['a']),(1,v('g_',1))); c['A1']=addp((-1,c['p1']),(1,v('A_',1))); c['h']=addp((1,{(0,('k1','p1')):QQ(1)}),(1,v('h_',2))); extra=[{(0,('T0','T0')):QQ(1),(0,('T0',)):QQ(1),(0,()):QQ(-1,4)}]
        names=list(E)
    Z=dict(a=c['a'],ri=c['ri'],tau=c['tau'],h=c['h'],w=c['w'],g=c['g'],cn=c['cn'],c1=c['C1'],c2=c['C2'],b1=addp((h,c['A1']),(h,c['B1'])),b2=addp((h,c['A2']),(h,c['B2'])),b3=c['r'],z1=addp((h,c['A2']),(-h,c['B2'])),z2=addp((h,c['B1']),(-h,c['A1'])),z3=c['s'],
      p1=addp((h,c['p1']),(h,c['q1'])),p2=addp((h,c['p2']),(h,c['q2'])),p3=c['P1'],u1=addp((h,c['q2']),(-h,c['p2'])),u2=addp((h,c['p1']),(-h,c['q1'])),u3=addp((-1,c['P2'])),q1=addp((h,c['k2']),(-h,c['m2'])),q2=addp((h,c['m1']),(-h,c['k1'])),l1=addp((-h,c['k1']),(-h,c['m1'])),l2=addp((-h,c['k2']),(-h,c['m2'])))
    return Z,names,extra,E
def subst(p,Z):
    o={}
    for m,c in p.items():
        q={(0,()):c}
        for n,e in zip(UN,m):
            for _ in range(e): q=mulp(q,Z[n])
        for k,v in q.items(): o[k]=o.get(k,0)+v
    return {k:v for k,v in o.items() if v}
def saturate(L):
    """row operations over Q[t,1/t] until the leading forms (lowest power of t) are linearly independent"""
    low=lambda p:min(k[0] for k in p); L=[{(k[0]-low(p),k[1]):c for k,c in p.items()} for p in L]; ops=0
    while True:
        E=[]; again=False
        for i,p in enumerate(L):
            q=dict(p)
            for e,pv in E:
                if (0,pv) in q: q=addp((1,q),(-q[0,pv]/e[0,pv],e))
            z=[k[1] for k in q if k[0]==0]
            if not z: m=low(q); L[i]={(k[0]-m,k[1]):c for k,c in q.items()}; ops+=1; again=True; break
            E.append((q,min(z)))
        if not again: return L,ops
# ---- intervals: pairs (lo,hi) of arrays, directed rounding
dn=lambda x:np.nextafter(x,-np.inf); up=lambda x:np.nextafter(x,np.inf)
def im(a,b): p=np.stack([a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]); return dn(p.min(0)),up(p.max(0))
def ia(a,b): return dn(a[0]+b[0]),up(a[1]+b[1])
def q2i(c): f=float(int(c.numerator)/int(c.denominator)); return (f,f) if QQ(*f.as_integer_ratio())==c else (float(dn(f)),float(up(f)))
class Sys:
    def __init__(s,L,names,even=True):
        iv={n:i for i,n in enumerate(names)}; s.n=len(names); s.R=len(L); s.d=max(len(k[1]) for p in L for k in p); T=[(i,c,k[0],[iv[x] for x in k[1]]) for i,p in enumerate(L) for k,c in p.items()]; s.g=s.pack([(i,c,p,v) for i,c,p,v in T],s.R); s.j=s.pack([(i*s.n+x,c,p,v[:k]+v[k+1:]) for i,c,p,v in T for k,x in enumerate(v)],s.R*s.n); s.pm=max(t[2] for t in T); D=[(i,c*QQ(p,2),p-2,v) for i,c,p,v in T if p>0]; assert all(p%2==0 for _,_,p,_ in T) or even is False; s.dg=s.pack(D+[(s.R-1,QQ(0),0,[])],s.R) if even else None
    def pack(s,T,N):
        T.sort(key=lambda t:t[0]); cnt={}; slot=[]
        for t in T: slot.append(cnt.get(t[0],0)); cnt[t[0]]=slot[-1]+1
        c=[q2i(t[1]) for t in T]; return dict(N=N,row=np.array([t[0] for t in T]),slot=np.array(slot),m=max(cnt.values()),c=(np.array([x[0] for x in c]),np.array([x[1] for x in c])),p=np.array([t[2] for t in T]),v=np.array([t[3]+[s.n]*(s.d-len(t[3])) for t in T]))
    def ev(s,K,y,tp):      # y: interval vector with a 1 at the end, tp: intervals of t^p
        q=im(K['c'],(tp[0][K['p']],tp[1][K['p']]))
        for k in range(s.d): i=K['v'][:,k]; q=im(q,(y[0][i],y[1][i]))
        lo=np.zeros((K['N'],K['m'])); hi=lo.copy(); lo[K['row'],K['slot']]=q[0]; hi[K['row'],K['slot']]=q[1]; a,b=lo[:,0],hi[:,0]
        for k in range(1,K['m']): a,b=dn(a+lo[:,k]),up(b+hi[:,k])
        return a,b
    def fl(s,y,t):
        Y=np.r_[y,1.]; o=[]
        for K in (s.g,s.j): o.append(np.bincount(K['row'],K['c'][0]*t**K['p']*Y[K['v']].prod(1),K['N']))
        return o[0],o[1].reshape(s.R,s.n)
def tpow(lo,hi,pm):
    a,b=max(0.,dn(np.sqrt(lo))) if lo>0 else 0.,up(np.sqrt(hi)); L=[1.,a]; U=[1.,b]; s=(max(lo,0.),hi)
    for p in range(2,pm+1): L.append(max(0.,dn(L[p-2]*s[0]))); U.append(up(U[p-2]*s[1]))
    return np.array(L),np.array(U)
def pm_mul(B,M):   # point matrix times interval matrix/vector
    a=b=None
    for k in range(B.shape[1]):
        q=im((B[:,k][:,None],)*2,(M[0][k][None,:],M[1][k][None,:])); a,b=q if a is None else ia((a,b),q)
    return a,b
CAP=9000.
def boxes(S,y,end,h,check=None,lim=3e5,target=None):
    """boxes covering sigma in [0,end]; the last one is thin and contains the (interval) target"""
    n=S.n; out=[]; lo=0.; prev=None; bad=0; Newton=lambda y,s,k=4: [y:=y-np.linalg.solve(S.fl(y,np.sqrt(s))[1],S.fl(y,np.sqrt(s))[0]) for _ in range(k)][-1]; y=Newton(y,0.,12); fin=False; thin=False; wid=.002
    while not fin:
        if bad>2e5 or time.process_time()>CAP or len(out)>lim or h<1e-15: return out,False,bad
        hi=lo+h
        if hi>=target[0]*(1-1e-9) and not thin: hi=target[0]*(1-1e-9)
        if thin: hi=target[1]*(1+1e-9)
        s=(lo+hi)/2; ym=Newton(y,s); tp=tpow(lo,hi,S.pm); J=S.fl(ym,np.sqrt(s))[1]; B=np.linalg.inv(J); yy=(np.r_[ym,1.],)*2; tm=np.sqrt(s); g=S.ev(S.g,yy,tpow(s,s,S.pm)); c=pm_mul(B,(g[0][:,None],g[1][:,None])); g=S.ev(S.dg,yy,tp); q=pm_mul(B,(g[0][:,None],g[1][:,None])); c=ia(c,im(q,(np.full((n,1),dn(lo-s)),np.full((n,1),up(hi-s)))));      # mean value form in sigma
        c0=np.maximum(abs(c[0]),abs(c[1]))[:,0]
        Rr=3*c0+1e-9*(1+abs(ym))
        if prev is not None: Rr=np.maximum(Rr,1.2*np.maximum(abs(prev[0]-ym),abs(prev[1]-ym)))
        # radii along the direction in which the inverse is largest: two sweeps
        ok=False
        for sweep in range(5):
            Xl,Xh=dn(ym-Rr),up(ym+Rr); jj=S.ev(S.j,(np.r_[Xl,1.],np.r_[Xh,1.]),tp); M=pm_mul(B,(jj[0].reshape(S.R,n),jj[1].reshape(S.R,n))); I=np.eye(n); M=(dn(I-M[1]),up(I-M[0])); m=np.maximum(abs(M[0]),abs(M[1])); k=up(up(m@Rr*(1+1e-13))+up(c0*(1+1e-15)))
            if (k<Rr*(1-1e-12)).all(): ok=bool((k<=wid*(abs(ym)+.3)).all()); break
            Rr=np.maximum(Rr,1.5*k)
            if not np.isfinite(k).all() or (k>3*(1+abs(ym))).any(): break
        if ok: K=(dn(ym-k),up(ym+k)); ok=prev is None or bool((prev[0]>=Xl).all() and (prev[1]<=Xh).all())
        info=None
        if ok and check: info=check(ym,K,lo,hi,s); ok=info is not None
        if not ok: bad+=1; h=(hi-lo)*.5; thin=False if not thin else thin; h=max(h,0); 
        if not ok and (thin or out and hi-lo<.03*(out[-1][1]-out[-1][0])):      # the last boxes were too wide to be continued: go back
            if len(out)<6 or wid<1e-7: return out,False,bad
            wid*=.5; h=(out[-1][1]-out[-1][0])*.4; out=out[:-4]; prev=out[-1][4]; lo=out[-1][1]; y=out[-1][2]; thin=False; h=min(h,(out[-1][1]-out[-1][0])*.5); continue
        if not ok: continue
        wid=min(wid*1.03,.004)
        out.append((lo,hi,ym,(Xl,Xh),K,info)); prev=K; y=ym; fin=thin; lo=hi
        if not thin and hi>=target[0]*(1-1.0001e-9): thin=True
        elif not thin: h=h*1.25
    return out,True,bad
FL=['a','al']+UN[2:]
def main(fam,bad=''):
    t0=time.process_time(); al=6*X['ri']-X['a']-X['tau']; T=X['a']*X['tau']; ten,t4=tendim(X,al,T); ten=[reduce_ari(R(p)) for p in ten]; Bs=basis([p for p in ten if p]); print('ten-dimensional equations: %d polynomials, %d not identically zero, dimension of their span over Q: %d'%(len(ten),sum(1 for p in ten if p),len(Bs)),flush=True)
    st=json.load(open(HERE+'/start.json'))[str(fam)]; res={}; V2R,*vg=ring(FL+['t4','T'],QQ); from fast import NAMES,KIN,hess as fhess,arr; lib.sq_half=hf
    for end in ('low','inf'):
        Z,names,extra,E=chart(fam,end); L=[subst(p,Z) for p in Bs]+extra; L=[p for p in L if p]
        if bad=='eq' and end=='low': L[0][0,()]=L[0].get((0,()),0)+QQ(1,16); L[0]={k:c for k,c in L[0].items() if c}
        L,ops=saturate(L); S=Sys(L,names); y=np.array([st[end][n] for n in names]); assert S.R==S.n,(S.R,S.n)
        # fluxes (times t for the chart 'inf') as polynomials of the chart
        fx={n:Z[n] for n in UN[2:]}; fx['a']=Z['a']; fx['al']=addp((6,Z['ri']),(-1,Z['a']),(-1,Z['tau'])); sh=1 if end=='inf' else 2; PF=Sys([{(k[0]+sh+(1 if end=='low' and n!='tau' else 0),k[1]):c for k,c in fx[n].items()} or {(0,()):QQ(0)} for n in FL],names,False); it,ih=FL.index('tau'),FL.index('h'); mk=np.array([1. if n in 'tau w g p1 p2 p3 u1 u2 u3 q1 q2 l1 l2'.split() else 0. for n in FL]); cur={}; rg=np.random.default_rng(3)
        def direction(c,s):
            """lowest eigenvector of the floating Hessian of the second library at the centre, rounded; exact quadratic form of V'' in the fluxes"""
            a=1/np.sqrt(s) if s>0 else 1e4; ph=dict(zip(FL,c*a)); x={n:ph.get(n,0.) for n in UN}; T_=a*x['tau']; t=tensors(x,ph['al']); F_=4+T_+dot(t[2],t[2])+dot(t[3],t[3]); lib.sq_half=.5; Q=fhess(arr((*t,F_,T_,form({'456':1}))))[2]; lib.sq_half=hf; k=KIN**-.5; e,U=np.linalg.eigh(k[:,None]*Q*k); u=U[:,0]*k
            if bad=='dir': u=rg.normal(size=33)
            u=np.round(u/abs(u).max()*2**14); uq=[QQ(int(z),2**14) for z in u]; dd=QQ(0); hh=[[QQ(0)]*6 for _ in range(6)]; B_={}; C_={}; kin=QQ(0)
            for q,nm,kk in zip(uq,NAMES,KIN):
                kin+=q*q*QQ(int(2*kk),2)
                if nm=='d': dd=q
                elif nm[0]=='h': i,j=int(nm[1])-1,int(nm[2])-1; hh[i][j]=hh[j][i]=q
                elif nm[0]=='B': i=int(nm[2])-1; B_[(3,i) if i>3 else (i,3)]=q if i>3 else -q
                else: C_[tuple(int(z)-1 for z in nm[1:])]=q
            g=dict(zip(FL+['t4','T'],vg)); xs={n:g[n] for n in UN if n in g}; xs['ri']=0*vg[0]; t=tensors(xs,g['al']); v2=V2R(Vser((*t,g['t4'],g['T']*(-1 if bad=='tsign' else 1),form({'456':1})),(dd,hh,B_,C_))[2]); n=len(FL); W=[[QQ(0)]*n for _ in range(n)]; al_=be=QQ(0)
            for m,cf in v2.terms():
                i=[j for j,e in enumerate(m) for _ in range(e)]
                if i==[n]: be=cf
                elif i==[n+1]: al_=cf
                else: assert len(i)==2 and max(i)<n; W[i[0]][i[1]]+=cf/2; W[i[1]][i[0]]+=cf/2
            for i in range(n): W[i][i]+=be*int(mk[i])
            Wf=np.array([[float(int(z.numerator)/int(z.denominator)) for z in r] for r in W]); er=abs(Wf)*2.3e-16; cur.update(W=Wf,E=er,L=q2i(al_+be),b=q2i(4*be),kin=float(int(kin.numerator)/int(kin.denominator)),lam=e[0]/a**2,num=cur.get('num',0)+1)
        def bound(P,lo,hi):
            c=(P[0]+P[1])/2; e=up(np.maximum(P[1]-c,c-P[0])); W=cur['W']; g=W@c; q=c@g; aW=abs(W); pad=60*2.3e-16*(abs(c)@aW@abs(c)); r=2*abs(g)@e+2*pad+e@aW@e+(abs(c)+e)@cur['E']@(abs(c)+e)+60*2.3e-16*(e@aW@abs(c)); l=im(cur['L'],(P[0][it],P[1][it])); f=im(cur['b'],(lo,hi)); return (q+r*(1+1e-12)+l[1]+f[1])+1e-15*(abs(q)+abs(l[1])+abs(f[1])), cur['kin']
        def check(ym,K,lo,hi,s):
            tp=tpow(lo,hi,PF.pm); P=PF.ev(PF.g,(np.r_[K[0],1.],np.r_[K[1],1.]),tp)
            if P[0][it]<=0: return None
            sq=np.where((P[0]<0)&(P[1]>0),0,np.minimum(P[0]**2,P[1]**2))*(1-1e-15),np.maximum(P[0]**2,P[1]**2)*(1+1e-15)
            if end=='low': pq=((mk*sq[0]).sum()-sq[0][it])*(1-1e-14),((mk*sq[1]).sum()-sq[1][it]+sq[1][it]*hi+4*hi**3+3.17*P[1][it]*hi**2)*(1+1e-14); return dict(q=(sq[0][ih]/pq[1],sq[1][ih]/pq[0]))
            pq=((mk*sq[0]).sum()+P[0][it])*(1-1e-14),((mk*sq[1]).sum()+P[1][it]+4*hi)*(1+1e-14); q=(sq[0][ih]/pq[1],sq[1][ih]/pq[0]); mid=PF.fl(ym,np.sqrt(s))[0]
            for tr in range(2):
                if cur and tr==0 or tr==1:
                    ub,kin=bound(P,lo,hi)
                    if ub<0 and (ub/kin<=.6*cur['lam'] and cur['lam']<0) or bad=='dir' : return dict(q=q,ma=up(ub/kin),m=up(ub/kin/hi) if ub<0 else up(ub/kin/lo) if lo>0 else 9e9)
                if tr==0:
                    if cur and abs(cur['s']-s)<=.6*(hi-lo)+.01*s: return None
                    direction(mid,s); cur['s']=s
            return None
        tg=(2.,2.) if end=='low' else (float(dn(.1)),float(up(.1))); bx,ok,nb=boxes(S,y,tg[1],1e-6,check,target=tg); q=(min(b[5]['q'][0] for b in bx),max(b[5]['q'][1] for b in bx)) if bx else (0,0)
        print('%s family %d %s: complete %s, sigma from 0 to %.9g, boxes %d (refused %d), widest solution box %.1e, row operations %d, |C|^2/t4 in [%.4f,%.4f], T>0; cpu %.0f'%(end.upper(),fam,bad,ok,bx[-1][1] if bx else 0,len(bx),nb,max((b[4][1]-b[4][0]).max() for b in bx) if bx else 0,ops,*q,time.process_time()-t0),flush=True); res[end]=(bx,names,ok,q,E)
        if end=='inf' and bx: print('   directions used %d; mass^2 <= %.4f V for a^2>=10; mass^2/a^2 <= %.5f V; first box %.5f'%(cur['num'],max(b[5]['m'] for b in bx),max(b[5]['ma'] for b in bx),bx[0][5]['ma'])); print('   ','; '.join('a^2 in [%g,%g]: %.3f'%(c1,c2,max(b[5]['m'] for b in bx if b[1]>=1/c2 and b[0]<=1/c1)) for c1,c2 in ((10,12),(12,20),(20,50),(50,200),(200,1e3),(1e3,1e4)) if any(b[1]>=1/c2 and b[0]<=1/c1 for b in bx)),flush=True)
    J=False
    if res['low'][2] and res['inf'][2]:
        bl,bi=res['low'][0][-1],res['inf'][0][-1]; ZL,nl,_,EL=chart(fam,'low'); ZI,ni,_,_=chart(fam,'inf'); t=(dn(np.sqrt(.1))*(1-4e-16),up(np.sqrt(.1))*(1+4e-16)); it_=(1/t[1]*(1-4e-16),1/t[0]*(1+4e-16)); val={n:(bi[4][0][i],bi[4][1][i]) for i,n in enumerate(ni)}
        def ev(p):
            s=(0.,0.)
            for (pw,vs),c in p.items():
                q=q2i(c)
                for _ in range(abs(pw)): q=im(q,t if pw>0 else it_)
                for x in vs: q=im(q,val[x])
                s=ia(s,q)
            return s
        o={n:ev(p) for n,p in ZI.items()}; C=lambda *z:ia(*[im((c,c),o[n]) for c,n in z]) if len(z)==2 else None; add=lambda x,y,c=1:ia(x,im((c,c),y))
        A1,B1=C((1,'b1'),(-1,'z2')),C((1,'b1'),(1,'z2')); A2,B2=C((1,'b2'),(1,'z1')),C((1,'b2'),(-1,'z1')); p1,q1=C((1,'p1'),(1,'u2')),C((1,'p1'),(-1,'u2')); p2,q2=C((1,'p2'),(-1,'u1')),C((1,'p2'),(1,'u1')); alv=add(add(im((6.,6.),o['ri']),o['a'],-1),o['tau'],-1)
        w=dict(Dh=C((1,'h'),(1,'w')),Sh=C((1,'h'),(-1,'w')),Dc=C((1,'cn'),(-1,'tau')),Sc=C((1,'cn'),(1,'tau')),Dg=add(o['g'],alv),DA1=add(A1,p1),SA1=add(A1,p1,-1),DB1=add(B1,q1),SB1=add(B1,q1,-1),DA2=add(A2,p2),SA2=add(A2,p2,-1),DB2=add(B2,q2),SB2=add(B2,q2,-1),Dr=C((1,'b3'),(1,'p3')),Sr=C((1,'b3'),(-1,'p3')),Ds=C((1,'z3'),(-1,'u3')),Ss=C((1,'z3'),(1,'u3')),C1=o['c1'],C2=o['c2'],s=o['z3'],k1=C((-1,'l1'),(-1,'q2')),m1=C((-1,'l1'),(1,'q2')),k2=C((-1,'l2'),(1,'q1')),m2=C((-1,'l2'),(-1,'q1')),aa=(3.1622776601683791,3.1622776601683800),ri=(.31622776601683789,.31622776601683800))
        r2=(1.4142135623730949,1.4142135623730952)
        for s1 in (1,-1):
            for s3 in (1,-1):
                good=True
                for i,n in enumerate(nl):
                    s=s1 if n in('C1','C2') else s3 if n in('Dr','Sr','Ds','Ss','s') else s1*s3 if n[:2] in('DA','SA','DB','SB') or n[0] in 'km' else 1; q=im((s,s),w[n]); p=EL.get(n,0)
                    for _ in range(abs(p)): q=im(q,r2 if p<0 else (.70710678118654746,.70710678118654757))
                    good&=bool(q[0]>=bl[3][0][i] and q[1]<=bl[3][1][i])
                J|=good
    qa=[res[e][3] for e in res]; print('RESULT B family %d %s: all ten-dimensional equations, every a^2 in (8,infinity): boxes joined at a^2=10: %s; |C|^2/t4 in [%.4f,%.4f]; mass^2 <= %.4f V for a^2>=10; cpu %.0f s'%(fam,'CONTROL '+bad if bad else '',J,min(x[0] for x in qa),max(x[1] for x in qa),max([b[5]['m'] for b in res['inf'][0]] or [9]),time.process_time()-t0),flush=True)
if __name__=='__main__': main(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else '')
