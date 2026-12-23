"""FIRST PROGRAM for Theorem 37: one curve of solutions over the whole range a^2 in (8,oo), and a tachyon on all of it.
Two charts with regular ends (charts.py, exact coefficients): sigma=a^2-8 in [0,2] and sigma=1/a^2 in [0,1/10].  On each interval of sigma a contraction test, uniform in sigma, gives exactly one zero in a box around a
linear path.  Neighbouring intervals are linked, and the two charts are joined at a^2=10.  For a^2>=10 a fixed rational direction with V''<0 on each interval (table.py).  For a^2<=10 the paper has a bound by hand.
Doubles, rounding to nearest; every operation carries an explicit bound for its rounding error (centre and radius).
usage: first.py 1|2|3      first.py controls
Controls: 'eq' one coefficient changed in the lower chart; 'link' upper chart of the next family; 'dir' random test directions."""
import sys,os,time,json,math,numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from charts import *
from table import table
BOUND={1:-2.82,2:-2.89,3:-2.97}; RANGE={1:(0,.067),2:(.541,.741),3:(.290,.386)}      # what the paper states: mass^2/V for a^2>=10, and |C|^2/t4
TAB=[]; dn=lambda x:math.floor(x*1e4)/1e4; upw=lambda x:math.ceil(x*1e4)/1e4 if x<1e6 else x
u=2.0**-53; TI=1e-300; ab=np.abs
def bmul(x,y): m=x[0]*y[0]; return m,(ab(x[0])*y[1]+ab(y[0])*x[1]+x[1]*y[1]+ab(m)*u)*(1+8*u)+TI
def badd(x,y): m=x[0]+y[0]; return m,(x[1]+y[1]+ab(m)*u)*(1+4*u)+TI
mag=lambda x:(ab(x[0])+x[1])*(1+2*u)
def tmul(A,B):
    a0,a1,a2,ea=A; b0,b1,b2,eb=B; c0=bmul(a0,b0); c1=badd(bmul(a0,b1),bmul(a1,b0)); c2=badd(badd(bmul(a0,b2),bmul(a1,b1)),bmul(a2,b0)); m=[mag(x) for x in (a0,a1,a2,b0,b1,b2)]
    c2=(c2[0],(c2[1]+m[1]*m[5]+m[2]*m[4]+m[2]*m[5])*(1+8*u)); return c0,c1,c2,((m[0]+m[1]+m[2])*eb+(m[3]+m[4]+m[5])*ea+ea*eb)*(1+16*u)
take=lambda A,i:tuple((x[0][i],x[1][i]) for x in A[:3])+(A[3][i],)
class Poly:
    """rows of exact polynomials in (y,t); value and Jacobian as Taylor models y=yc+theta V+-e, sigma=t^2=sc+theta r"""
    def __init__(s,E,vs):
        iv={v:i for i,v in enumerate(vs)}; s.n=n=len(vs); s.R=len(E); G=[]; J=[]
        for i,e in enumerate(E):
            for (p,v),c in e.items():
                assert Fr(float(c))==c; ids=[iv[x] for x in v]; G.append((float(c),i,p,ids)); J+=[(float(c),i*n+j,p,ids[:k]+ids[k+1:]) for k,j in enumerate(ids)]
        s.D=max(len(g[3]) for g in G); pack=lambda L:(np.array([x[0] for x in L]),np.array([x[1] for x in L]),np.array([x[2] for x in L]),np.array([x[3]+[n]*(s.D-len(x[3])) for x in L])); s.G=pack(G); s.J=pack(J); s.pm=max(s.G[2])
        s.cg=np.bincount(s.G[1]).max()+3; s.cj=np.bincount(s.J[1]).max()+3
    def f(s,y,t):
        Y=np.r_[y,1.]; c,r,p,I=s.G; g=np.bincount(r,c*t**p*Y[I].prod(1),s.R); d=np.bincount(r,c*np.where(p>1,p/2*t**np.maximum(p-2,0),0)*Y[I].prod(1),s.R); c,r,p,I=s.J; return g,np.bincount(r,c*t**p*Y[I].prod(1),s.R*s.n).reshape(s.R,s.n),d
    def tm(s,part,Y,S):
        c,r,p,I=part; N=s.R if part is s.G else s.R*s.n; cnt=s.cg if part is s.G else s.cj; A=take(S,p)
        for k in range(s.D): A=tmul(A,take(Y,I[:,k]))
        out=[]
        for m,q in A[:3]: m=c*m; q=(ab(c)*q+ab(m)*u)*(1+4*u); out.append((np.bincount(r,m,N),(np.bincount(r,q,N)+cnt*u*np.bincount(r,ab(m),N))*(1+2*cnt*u)+TI))
        return (*out,np.bincount(r,ab(c)*A[3],N)*(1+2*cnt*u))
Z0=lambda n:(np.zeros(n),np.zeros(n))
def ymodel(yc,V,e): n=len(yc); return ((np.r_[yc,1.],np.zeros(n+1)),(np.r_[V,0.],np.zeros(n+1)),Z0(n+1),np.r_[e,0.])
def tpowers(sc,r,lo,hi,pm,odd):
    """Taylor models of t^p, p=0..pm, t=sqrt(sigma)"""
    o=lambda x,q=0.:(np.array([x]),np.array([q])); one=(o(1.),o(0.),o(0.),np.zeros(1)); sg=(o(sc),o(r),o(0.),np.zeros(1))
    if odd:
        if lo>0 and r<.4*sc: q=np.sqrt(sc); d=r*r/(8*(sc-r)**1.5)*(1+1e-14); t=(o(q,2*u*q),o(r/(2*q),4*u*r/q),o(-d/2,d/2*(1+1e-14)),np.zeros(1))
        else: q=np.sqrt(hi)*(1+1e-15); t=(o(q/2),o(0.),o(0.),np.array([q/2*(1+1e-14)]))
    L=[one,t if odd else one]
    for p in range(2,pm+1): L.append(tmul(L[p-2],sg))
    cat=lambda k:(np.concatenate([x[k][0] for x in L]),np.concatenate([x[k][1] for x in L])); return cat(0),cat(1),cat(2),np.concatenate([x[3] for x in L])
def Bdot(B,x):
    k=(B.shape[1]+4)*u; m=B@x[0]; return m,(ab(B)@x[1]+k*(ab(B)@ab(x[0])))*(1+4*k)+TI
def march(P,y,send,h,hook=None,tmax=1e9,hmax=1e9):
    """tubes covering sigma in [0,send]"""
    assert (P.G[2]%2==0).all() and (P.J[2]%2==0).all()      # only even powers of t: the equations are polynomials in sigma=t^2
    n=P.n; lo=0.; prev=None; tubes=[]; nf=0; big=.02; T0=time.process_time(); y=y.copy(); v=np.zeros(n); sp=0.
    for _ in range(12): g,J,d=P.f(y,0.); y=y-np.linalg.solve(J,g)
    while lo<=send:
        if time.process_time()-T0>tmax or h<1e-13 or nf>20000: return tubes,False,nf
        hi=lo+h; sc=(lo+hi)/2; r=max(hi-sc,sc-lo)*(1+4*u); yc=y+(sc-sp)*v; t=np.sqrt(sc); ok=True
        for _ in range(3): g,J,d=P.f(yc,t); yc=yc-np.linalg.solve(J,g)
        g,J,d=P.f(yc,t); B=np.linalg.inv(J); vv=-B@d; V=r*vv; w=ab(yc)+.03 if prev is None else prev[4]; S=tpowers(sc,r,lo,hi,P.pm,False)
        G=P.tm(P.G,ymodel(yc,V,np.zeros(n)),S); Yv=sum(mag(Bdot(B,G[k])) for k in range(3)); wn=ab(yc)+.03; assert (G[3]==0).all()
        def contraction(w,big):      # bound for |1-B J| on the box of radius big*w, and its norm with the weights w
            Jt=P.tm(P.J,ymodel(yc,V,big*w),S); R=lambda x:x.reshape(n,n); m,q=Bdot(B,(R(Jt[0][0]),R(Jt[0][1]))); m=np.eye(n)-m; M=(ab(m)*(1+2*u)+q+mag(Bdot(B,(R(Jt[1][0]),R(Jt[1][1]))))+mag(Bdot(B,(R(Jt[2][0]),R(Jt[2][1]))))+ab(B)@R(Jt[3])*(1+1e-13))*(1+1e-14); return M,((M@w)/w).max()*(1+1e-13)
        for it_ in range(10):
            M,ka=contraction(w,big)
            if ka<.6 and (it_>1 or prev is not None and (Yv/w).max()/(1-ka)<.099*big): break
            if it_%2==0: w=np.maximum(np.maximum(w*.3+.7*(M@w)/ka,.02*wn),15*Yv/big); q_=(w/wn).max(); w=w/q_; big*=q_      # any positive weights are allowed; this moves them towards the dominant vector
            else: big*=min(.8,max(.1,.5/ka))
        else: M,ka=contraction(w,big)
        Y=(Yv/w).max()*(1+1e-13); rho=Y/(1-ka)*(1+1e-10) if ka<1 else 9e9; ok=bool(ka<.9 and rho<.1*big and Y+ka*rho<=rho*(1-1e-15))
        if ok and prev is not None:      # the solution of the last tube at sigma=lo lies in the uniqueness box of this one
            pc,pr,py,pV,pw,prho=prev; th=(lo-pc)/pr; tn=(lo-sc)/r; diff=ab(py+th*pV-yc-tn*V)+1e-14*(ab(py)+ab(yc))+(ab(pV)+ab(V))*(4*u*(1+lo/r+lo/pr)); ok=bool((diff+prho*pw*(1+1e-12)<=big*w*(1-1e-12)).all())
        info=None
        if ok and hook: info=hook(sc,r,lo,hi,yc,V,rho*w*(1+1e-14)); ok=info is not None
        if not ok: h*=.6; nf+=1; big=min(big*1.5,.1); continue
        prev=(sc,r,yc,V,w,rho); tubes.append(dict(sc=sc,r=r,lo=lo,hi=hi,yc=yc,V=V,w=w,rho=rho,big=big,ka=ka,info=info)); y,v,sp=yc,vv,sc; lo=hi; h=min(h*(1.5 if len(tubes)<40 else 1.12),hmax); big=min(big*1.3,.1)
    return tubes,True,nf
def rng_(A):   # interval of a Taylor model
    c=A[0][0]; e=(A[0][1]+mag(A[1])+mag(A[2])+A[3])*(1+8*u); return c-e*(1+4*u)-2*u*ab(c),c+e*(1+4*u)+2*u*ab(c)
def isq(l,h): return np.where((l<=0)&(h>=0),0,np.minimum(l*l,h*h))*(1-4*u),np.maximum(l*l,h*h)*(1+4*u)
def main(fam,bad='',which='both'):
    t0=time.process_time(); st=json.load(open(HERE+'/first_start.json'))[str(fam)]; mask=np.zeros(27); mask[[k for n,s in KEY if n in ('p','u','q','l','tau','g','w') for k in range(IDX[n],IDX[n]+s)]]=1; W=aT=at=KK=None
    if which!='low':
        if not TAB: TAB.append(table([x for n,s in KEY for x in ([n] if s==1 else [n+i for i in '123'])]))
        W,aT,at,KK=TAB[0]
    # ---- chart 'low', delta=a^2-8=sigma
    E,nm,log,vs,f=chart_low(fam); E=[e*Fr(12) if any(c.denominator%3==0 for c in e.values()) else e for e in E]
    if bad=='eq': j=nm.index('Mnn'); E[j]=E[j]+Fr(1,2)
    P=Poly(E,vs); y=np.array([st['low'][v] for v in vs])
    for l in log: print('   low  ',l)
    fx=[t_(3)*x for x in flux(f)]; Pf=Poly(fx+[t_(2)*f['tau']],vs); ih,it=IDX['h'],IDX['tau']
    def hookL(sc,r,lo,hi,yc,V,e):
        l,h=rng_(Pf.tm(Pf.G,ymodel(yc,V,e),tpowers(sc,r,lo,hi,Pf.pm,True))); Tl,Th=l[-1]*2.828427,h[-1]*3.2; sl,sh=isq(l[:-1],h[:-1]); t4l=(mask*sl).sum()*(1-1e-13); t4h=((mask*sh).sum()+4*hi**3+Th*hi**2)*(1+1e-13)
        return dict(q=(sl[ih]/t4h,sh[ih]/max(t4l,1e-300)),T=Tl/hi) if l[-1]>0 else None
    res=dict(low=None,inf=None); J=False      # J: both charts complete and joined
    if which!='inf':
        tb,ok,nf=march(P,y,2.0001,1e-3,hookL,tmax=3000); q=(min(x['info']['q'][0] for x in tb),max(x['info']['q'][1] for x in tb)) if tb else None
        print('LOW family %d %s: complete %s, a^2-8 from 0 to %.6g, tubes %d (refused %d), largest existence radius %.1e, smallest uniqueness radius %.1e; T>0; |C|^2/t4 in [%.4f,%.4f]; cpu %.1f'%(fam,bad,ok,tb[-1]['hi'] if tb else 0,len(tb),nf,max([x['rho'] for x in tb] or [0]),min([x['big'] for x in tb] or [0]),*((dn(q[0]),upw(q[1])) if q else (0,0)),time.process_time()-t0),flush=True); print('   end point delta=0:',{k:round(float(z),5) for k,z in zip(vs,tb[0]['yc']-tb[0]['V'])} if tb else ''); res['low']=(tb,vs,ok)
    # ---- chart 'inf', sigma=1/a^2
    f2=fam if bad!='link' else fam%3+1; s2=json.load(open(HERE+'/first_start.json'))[str(f2)]
    E,nm,log,vi,fi=chart_inf(f2)
    P=Poly(E,vi); y=np.array([s2['inf'][v] for v in vi]); fx=[t_(1)*x for x in flux(fi)]; Pf=Poly(fx,vi); worst=[-1e9,0]; wa=[-1e9,0]; rg=np.random.default_rng(5); sq=np.sqrt(KK) if KK is not None else None
    for l in log: print('   inf  ',l)
    W2=W.reshape(33*33,-1) if W is not None else None
    def hookI(sc,r,lo,hi,yc,V,e):
        F=Pf.tm(Pf.G,ymodel(yc,V,e),tpowers(sc,r,lo,hi,Pf.pm,True)); l,h=rng_(F)
        if l[it]<=0: return None
        sl,sh=isq(l,h); t4l=((mask*sl).sum()+l[it])*(1-1e-13); t4h=((mask*sh).sum()+4*hi+h[it])*(1+1e-13); q=(sl[ih]/t4h,sh[ih]/t4l)
        c=F[0][0]; H=(W2@np.outer(c,c).ravel()).reshape(33,33)+(aT+at)*c[it]+at*(4*sc+(mask*c)@c); lam,U=np.linalg.eigh(H/np.outer(sq,sq)); z=U[:,0]/sq
        if bad=='dir': z=rg.normal(size=33)
        z=np.round(z/ab(z).max()*2**18)/2**18; b=z@at@z; al=z@aT@z+b; Wu=(np.outer(z,z).ravel()@W2).reshape(27,27)+b*np.diag(mask); kin=(KK*z)@z     # exact: multiples of 2^-40, below 2^12
        aW=ab(Wu); n=len(c); k=(2*n+8)*u; m=[mag(F[i]) for i in range(3)]; q0=c@Wu@c; L=(Wu@c); err=2*k*(m[0]@aW@m[0])+2*(F[0][1]@aW@m[0]); e1=ab(2*(L@F[1][0]))+4*k*(m[0]@aW@m[1])+2*(F[1][1]@aW@m[0])+2*(F[0][1]@aW@m[1]); e2=2*ab(L@F[2][0])+2*(F[2][1]@aW@m[0])+4*k*(m[0]@aW@m[2])+2*(F[0][1]@aW@m[2])+m[1]@aW@m[1]+2*(m[1]@aW@m[2])+m[2]@aW@m[2]; ee=2*(ab(L)@F[3])+2*((k*(aW@m[0])+aW@F[0][1])@F[3])+2*((m[1]+m[2])@aW@F[3])+F[3]@aW@F[3]
        # linear part: al*T t^2+4 b sigma, T t^2=t tau
        lin_=al*c[it]+4*b*sc; el=ab(al)*(F[0][1][it]+m[1][it]+m[2][it]+F[3][it])+4*ab(b)*r+4*u*(ab(al*c[it])+4*ab(b)*sc); ub=q0+lin_+(err+e1+e2+ee+el)*(1+1e-12)+4*u*(ab(q0)+ab(lin_))
        if bad=='dir': 
            if ub/kin/hi>worst[0]: worst[:]=[ub/kin/hi,1/sc]
            if ub/kin>wa[0]: wa[:]=[ub/kin,1/sc]
            return dict(q=q,m=ub/kin/hi,ma=ub/kin,a2=1/sc)
        if not (ub<0 and ub/kin<=(.8 if fam<3 else .6)*lam[0]): return None      # the second condition only asks for a good bound
        if ub/kin/hi>worst[0]: worst[:]=[ub/kin/hi,1/sc]
        if ub/kin>wa[0]: wa[:]=[ub/kin,1/sc]
        return dict(q=q,m=ub/kin/hi,ma=ub/kin,a2=1/sc,lam=lam[0])
    if which!='low':
        ti,ok,nf=march(P,y,.10001,1e-6,hookI,tmax=3000); q=(min(x['info']['q'][0] for x in ti),max(x['info']['q'][1] for x in ti)) if ti else (0,0)
        print('INF family %d %s: complete %s, 1/a^2 from 0 to %.6g, tubes %d (refused %d), largest existence radius %.1e, smallest uniqueness radius %.1e; T>0; |C|^2/t4 in [%.4f,%.4f]; mass^2 <= %.4f V (weakest at a^2=%.2f); mass^2/a^2 <= %.5f V (weakest at a^2=%.4g); in the first tube %.5f; cpu %.1f'%(f2,bad,ok,ti[-1]['hi'] if ti else 0,len(ti),nf,max([x['rho'] for x in ti] or [0]),min([x['big'] for x in ti] or [0]),dn(q[0]),upw(q[1]),upw(worst[0]),worst[1],math.ceil(wa[0]*1e5)/1e5,wa[1],math.ceil(ti[0]['info']['ma']*1e5)/1e5 if ti else 0,time.process_time()-t0),flush=True); print('   end point 1/a=0:',{k:round(float(z),5) for k,z in zip(vi,ti[0]['yc']-ti[0]['V'])} if ti else '')
        for c1,c2 in ((10,12),(12,20),(20,50),(50,200),(200,1e3),(1e3,1e4)):
            z=[x['info']['m'] for x in ti if x['hi']>=1/c2 and x['lo']<=1/c1]
            if z: print('      a^2 in [%g,%g]: mass^2 <= %.4f V'%(c1,c2,upw(max(z))),end=';')
        print(); res['inf']=(ti,vi,ok)
    if which=='both' and res['low'][2] and res['inf'][2]:
        A=next(x for x in tb if x['lo']<=2.<=x['hi']); I=next(x for x in ti if x['lo']<=.1*(1-1e-12) and .1*(1+1e-12)<=x['hi'])
        def at_(T,s): th=(s-T['sc'])/T['r']; e=8*u*(s+T['sc'])/T['r']; rd=ab(T['V'])*e+4*u*(ab(T['yc'])+ab(T['V'])); return T['yc']+th*T['V'],T['rho']*T['w']*(1+1e-12)+rd,rd
        yi,ei,_=at_(I,.1); yl,el,rl=at_(A,2.); g=conv(fi,ex_low(fam),fam); best=9e9; J=False
        if g is not None:
            Pc=Poly(g,vi); t=np.sqrt(.1); o=lambda x:(np.array(x),np.array([4*u*z for z in x])); pw=[t**p for p in range(Pc.pm+1)]; S=(o(pw),Z0(len(pw)),Z0(len(pw)),np.zeros(len(pw))); v=Pc.tm(Pc.G,ymodel(yi,0*yi,ei),S); xs=dict(zip(CN,zip(v[0][0],v[0][1]+v[3]))); xs['aa']=(np.sqrt(10.),8*u*4); xs['ri']=(np.sqrt(.1),4*u)
            for s1 in (1,-1):
                for s3 in (1,-1):
                    m=[];q=[]
                    for vn in vs:
                        c,e=xs[vn]; s=1
                        if vn in('C1','C2'): s=s1
                        elif vn in('Dr','Sr','Ds','Ss','s'): s=s3
                        elif vn[0]=='D' and vn[1] in 'AB' or vn[0]=='S' and vn[1] in 'AB' or vn[0] in 'km': s=s1*s3
                        p=ex_low(fam).get(vn,0); k=2.0**(-p/2); m.append(s*c*k); q.append(e*k*(1+1e-14)+4*u*ab(c*k))
                    d=((ab(np.array(m)-yl)+np.array(q)+rl+4*u*ab(yl))/A['w']).max(); d2=((ab(np.array(m)-yl)-np.array(q)-4*u*ab(yl))/A['w']).max(); d=d if d2<=A['rho']*1.0001+(el/A['w']).max()-A['rho'] else d+1e3      # the two existence balls must also meet
                    best=min(best,d)
        print('JUNCTION at a^2=10: distance/weight %.2e, uniqueness radius %.2e, existence radius %.1e -> joined: %s'%(best,A['big'],A['rho'],bool(best+0<=A['big']*(1-1e-10))))
        J=bool(best<=A['big']*(1-1e-10))
    if which!='both' or not ti: return dict(J=False)
    qs=(min(x['info']['q'][0] for x in tb+ti),max(x['info']['q'][1] for x in tb+ti)) if tb else (0,9)
    print('   family %d %s: one curve over all a^2 in (8,oo): %s; |C|^2/t4 in [%.4f,%.4f]; mass^2 <= %.4f V for a^2>=10; cpu %.1f s'%(fam,'control '+bad if bad else '',J,dn(qs[0]),upw(qs[1]),upw(worst[0]),time.process_time()-t0),flush=True)
    return dict(J=J,q=qs,m=worst[0],ma=wa[0])
if __name__=='__main__':
    if sys.argv[1]=='controls':
        r={(F,k):main(F,k) for k in ('eq','link','dir') for F in (1,2,3)}
        print('RESULT first program, controls: one coefficient changed, not joined: %s | upper chart of another family, not joined: %s | random directions, no negative bound: %s'%(not any(r[F,'eq']['J'] for F in (1,2,3)),not any(r[F,'link']['J'] for F in (1,2,3)),all(r[F,'dir']['m']>0 for F in (1,2,3))))
    else:
        F=int(sys.argv[1]); r=main(F); lo,hi=RANGE[F]; ok=r['J']
        print('RESULT first program, family %d: one curve over all a^2 in (8,oo), T>0: %s | |C|^2/t4 in [%g,%g]: %s | mass^2 <= %g V for a^2>=10: %s'%(F,ok,lo,hi,ok and lo<=r['q'][0] and r['q'][1]<=hi,BOUND[F],ok and r['m']<=BOUND[F]))
