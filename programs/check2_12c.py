# check2_12c.py : a second program for the list of inequalities that charged_gb6.cpp tests (branch interval-tests-74). Other language, other method, other formulas:
#  * the variable p is not boxed: the inequality, times p and positive factors, is a polynomial in p (degree 4 or 6); its Bernstein coefficients on [0,pm]
#    (or on dyadic pieces of it) must be positive. The coefficient at p=0 is a square times J>=0 and needs no test;
#  * the other four variables: centred form with interval gradients only; rounding by nextafter after every operation (numpy);
#  * f and F=rf' from f=P/(x^2 g2), F=2f(1+2aKx^2/q)+N/(2q), P=h(om d0+h c0), N=om e0+h n0, derived again;
#  * all end points are dyadic or shared doubles; the region x<=1/10 of the second choice is one estimate with exact fractions (far2).
# Units and names: r_h=1, x=1/r=1-h, K sphere constant, L=-Lambda/10, a coupling, om=1-Q^2/Q_ext^2, e=xi/X, t=3-tau.
# usage: check2_12c.py test | check2_12c.py SHARE I N SECONDS | check2_12c.py names        exit code 1 unless the last line is RESULT2 CLOSED / RESULT2 TEST PASSED
import sys, time, random, os
from math import comb, isqrt
from fractions import Fraction as Fr
import numpy as np
np.seterr(all='ignore'); INF=np.inf
dn=lambda v:np.nextafter(v,-INF); up=lambda v:np.nextafter(v,INF)
class I:                                                             # intervals (arrays); NaN or infinite ends never pass a test "lower end > 0"
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
    def __add__(x,y): y=iv(y); return I(dn(x.a+y.a),up(x.b+y.b))
    def __neg__(x): return I(-x.b,-x.a)
    def __mul__(x,y): y=iv(y); p,q,r,s=x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b; return I(dn(np.minimum(np.minimum(p,q),np.minimum(r,s))),up(np.maximum(np.maximum(p,q),np.maximum(r,s))))
    def inv(x): k=(x.a>0)|(x.b<0); return I(np.where(k,dn(1/x.b),-INF),np.where(k,up(1/x.a),INF))
    def sq(x): u,v=np.abs(x.a),np.abs(x.b); lo=np.where((x.a<=0)&(x.b>=0),0.,np.minimum(u,v)); hi=np.maximum(u,v); return I(np.maximum(0.,dn(lo*lo)),up(hi*hi))
    def sqrt(x): k=x.a>0; return I(np.where(k,dn(np.sqrt(np.where(k,x.a,1.))),-INF),np.where(k,up(np.sqrt(np.where(k,x.b,1.))),INF))
def iv(y):
    if isinstance(y,I): return y
    f=float(y); return I(f) if Fr(f)==Fr(y) else I(dn(f),up(f))
class D:                                                             # value and gradient in four variables, both intervals; None = 0
    def __init__(s,v,g): s.v,s.g=v,g
    def __add__(x,y): return D(x.v+y.v,[q if p is None else p if q is None else p+q for p,q in zip(x.g,y.g)]) if isinstance(y,D) else D(x.v+y,x.g)
    def __neg__(x): return D(-x.v,[None if p is None else -p for p in x.g])
    def __mul__(x,y):
        if not isinstance(y,D): y=iv(y); return D(x.v*y,[None if p is None else p*y for p in x.g])
        return D(x.v*y.v,[None if p is None and q is None else q*x.v if p is None else p*y.v if q is None else p*y.v+q*x.v for p,q in zip(x.g,y.g)])
    def ch(x,v,k): return D(v,[None if p is None else p*k for p in x.g])
    def inv(x): w=x.v.inv(); return x.ch(w,-w.sq())
    def sq(x): return x.ch(x.v.sq(),x.v*2)
    def sqrt(x): w=x.v.sqrt(); return x.ch(w,(w*2).inv())
for C in (I,D):
    C.__radd__=C.__add__; C.__rmul__=C.__mul__; C.__sub__=lambda x,y:x+(-y); C.__rsub__=lambda x,y:(-x)+y; C.__truediv__=lambda x,y:x*y.inv() if isinstance(y,(I,D)) else x*(1/Fr(y)); C.__rtruediv__=lambda x,y:x.inv()*y
H=5/16; AL,AM=(3/64,97/32),(0.,13/256); V=(0.,1.)                   # name: (par, chart, choice), four ranges. par 0: z0=A=1-4aL, K=1; 1: z0=L, K=1; 2: z0=K, L=1. z1=a
S={}                                                                 # chart 1: z2=om/h, z3=h; chart 2: z2=om, z3=h/om; chart 3: z2=om, z3=x
for n,p,z0,za,om,c in (('a1',0,(1/64,1.),AL,(0.,.9),0),('a1n',0,(1/64,1.),AL,(.9,1.),1),('a3',2,V,(0.,.25),(19/128,.9),0),('a3n',2,V,(0.,.25),(.9,1.),1),('a2',1,V,AM,(19/128,1.),0),('c1',1,V,AM,(0.,39/256),2)):
    if c!=1: S[n+'_near1']=(p,1,c,om,(z0,za,V,(0.,H)))
    S[n+'_near2']=(p,2,c,om,(z0,za,om,V)); S[n+'_mid']=(p,3,c,om,(z0,za,om,(3/32 if c==2 else 19/64,11/16)))
S['control_corner']=(1,1,0,(0.,39/256),((0.,1/16),(0.,1/256),V,(0.,H))); S['control_neutral']=(0,2,0,(.95,1.),((9/32,21/64),(7/64,1/8),(.95,1.),(0.,1/16)))
S['control_mid']=(1,3,2,(0.,39/256),((0.,2.**-20),(0.,1/256),(0.,1/16),(3/32,1/8))); FS=('c1_mid','control_mid')   # shares with the second form of f and F
def bg(par,z):
    if par==0: K,a,l4=1,z[1],1-z[0]; L=l4/(4*a)
    else: K,L=(1,z[0]) if par==1 else (z[0],1); a=z[1]; l4=4*a*L
    aK=a*K; aKK=aK*K; Qe=K+(aKK+5*L)/3; return K,a,L,l4,aK,aKK,Qe,4*aK+4*aK.sq(),4*aK+(4*aK.sq()+5*l4)/3    # last two: 4a(K+aK^2), 4aQe
def poly(sh,z):                                                      # coefficients in p, and pm
    par,ch,cho,_,_=S[sh]; K,a,L,l4,aK,aKK,Qe,m0,q0=bg(par,z)
    if ch==1: h=s=z[3]; om=h*z[2]; x=1-h
    elif ch==2: om=s=z[2]; h=om*z[3]; x=1-h
    else: om,x=z[2],z[3]; h=1-x; s=1
    x2=x.sq(); x3=x*x2; p2=1+x+x2; c0=K*(x2*p2.sq())+(aKK*x2.sq()*(3+2*x+x2)+L*(3+x*(6+x*(9+x*(12+x*(15+x*(10+5*x)))))))/3; d0=Qe*(x2*x3*p2); e0=Qe*(x3*(16*x3-10))
    n0=K*(4*p2*(4*x3-1))+(aKK*(8*x2*(2*x3+2*x2+2*x-3))+L*(80*x3*p2))/3
    Q4=(1-om)*q0; M4=m0+l4+Q4; w=5*M4-8*Q4*x3; Y=(1-l4)+x2*x3*(M4-Q4*x3); q=Y.sqrt(); iq=q.inv(); t=x2*x3*w/(2*Y); tau=3-t
    if par==0: e=24*Q4*x3/w; X=x3*w*iq/(2*a)
    else: Q2=(1-om)*Qe; w=5*(K+aKK+L+Q2)-8*Q2*x3; e=24*Q2*x3/w; X=2*x3*w*iq
    i=(x2*((1+q)/2+aK*x2)).inv()
    if ch==1: f=(z[2]*d0+c0)*i; N=z[2]*e0+n0
    elif ch==2: f=z[3]*(d0+z[3]*c0)*i; N=e0+z[3]*n0
    else: f=h*(om*d0+h*c0)*i; N=om*e0+h*n0                            # f, F, N are divided by s^2, s, s with s=max(h,om) in charts 1, 2
    F=2*s*f*(1+2*aK*x2*iq)+N*iq/2; J=(3*(2-t).sq()+e*t)/tau.sq(); pm=X/(X+6*K)
    if sh in FS:                                                      # the same f and F, written without large terms that cancel (chart 3, par 1 only)
        k1=(1+q).inv(); F=4*L*k1*x2.inv()+x3*(w*iq-4*(K+aKK+L+Q2-Q2*x3)*k1)
        f=h*(om*Qe*(x3*p2)+h*(K*p2.sq()+(aKK*(x2*(3+2*x+x2))+L*(3+x*(6+x*(9+x*(12+x*(15+x*(10+5*x))))))*x2.inv())/3))*((1+q)/2+aK*x2).inv()
        if sh=='control_mid': J=J*Fr(2,5)                             # a false inequality
    if cho<2: g,sx=((1+3*h)/40,3*x/40) if cho==1 else (h/10,x/10); o=1-g
    else: den=32*e+60; o=(Fr(11,10)+e.sq()/den).inv(); g=1-o; sx=-(o.sq()*e*(3+e)*(2*e*den-32*e.sq())/den.sq())
    u,W,fF=o*F,s*tau*f,s*f*F; oe=o*e; A=J*u.sq()/2; B=g*o*F.sq()-X*f*(g*tau+oe)/2+fF*(oe+sx); Cc=fF*(g*tau-oe)
    if cho<2: uu,uw,ww=u.sq(),2*u*W,W.sq(); return [2*A,2*B+e*(A-uu),2*Cc+e*(B-uw+uu),e*(Cc-ww+uw),e*ww],pm
    cv=lambda P,Q:[add([P[i]*Q[k-i] for i in range(max(0,k-len(Q)+1),min(k,len(P)-1)+1)]) for k in range(len(P)+len(Q)-1)]
    r=s*f/F; ff=f/F.sq(); eX=e*X; Fx=2*s*F-X*(tau-e)/2; Dp=[X,4*K+eX-X]; DD=cv(Dp,Dp); br=cv(Dp,[1-(6+tau)*r-ff*Fx-eX*ff/2,-2*e*r]); br[1]=br[1]+eX*((3+tau)*r+eX*ff/2)
    he,hx=e/2,eX/2; M=[DD[0],DD[1]+he*DD[0]+hx*br[0],DD[2]+he*DD[1]+hx*br[1],he*DD[2]+hx*br[2]]
    T=cv([A,B,Cc],M); inn=cv([u,W],Dp); inn=[inn[0],inn[1]-eX*r*u,inn[2]-2*eX*r*W]; sq=cv(inn,inn); T=T+[None]
    for k in range(1,7): d=[c for c in ((sq[k-1] if k-1<5 else None),(-sq[k-2] if k>=2 else None)) if c is not None]; v=he*add(d); T[k]=-v if T[k] is None else T[k]-v
    return T,pm
def add(l): return l[0] if len(l)==1 else add(l[:-1])+l[-1]
YS=('a3_near2',)                                                     # shares with the second rule for splitting p (search order only)
LV=5; TAB={}                                                         # pieces of y=p/pm: node j at level k is [i/2^k,(i+1)/2^k], j=2^k-1+i
def table(n):
    if n not in TAB:
        lo=np.empty((n+1,n+1,2**(LV+1)-1)); hi=lo.copy()
        for k in range(LV+1):
            for i in range(2**k):
                y0,w=Fr(i,2**k),Fr(1,2**k)
                for r in range(n+1):
                    for j in range(n+1): m=iv(sum(Fr(comb(r,c)*comb(j,c),comb(n,c))*(y0**(j-c) if j>c else 1)*w**c for c in range(min(r,j)+1))); lo[r,j,2**k-1+i],hi[r,j,2**k-1+i]=m.a,m.b
        TAB[n]=lo,hi
    return TAB[n]
def bern(c,pm,node):                                                 # Bernstein coefficients on the piece
    n=len(c)-1; lo,hi=table(n); q=pm; c=list(c)
    for k in range(1,n+1): c[k]=c[k]*q; q=q*pm
    return [add([c[j]*I(lo[r,j][node],hi[r,j][node]) for j in range(n+1)]) for r in range(n+1)]
def excluded(sh,z):                                                  # T''(r_h)<0 in the whole box, or outside the range of the chart
    par,ch,_,om,_=S[sh]; K,a,L,l4,aK,aKK,Qe,m0,q0=bg(par,z); o=z[2]*z[3] if ch==1 else z[2]; Q4=(1-o)*q0; b2=(1+2*aK).sq(); t=(5*(m0+l4)-3*Q4)/(2*b2)
    k=(6-t.sq()-12*Q4/b2).b<0
    if ch==1: k=k|(o.a>om[1])|(o.b<om[0])
    if ch==2: k=k|((z[2]*z[3]).a>H)
    return k
def close(sh,lo,hi,dead,cap=1e12,B=4096):                            # lo, hi: 4 x N; all boxes closed? depth first in blocks
    nd=np.zeros(lo.shape[1],int); done=0
    while lo.shape[1]:
        l,u,k=lo[:,-B:],hi[:,-B:],nd[-B:]; lo,hi,nd=lo[:,:-B],hi[:,:-B],nd[:-B]; done+=l.shape[1]
        if time.time()>dead or done>cap: return False,done,l[:,0]
        z=[I(l[j],u[j]) for j in range(4)]; q=~excluded(sh,z); l,u,k=l[:,q],u[:,q],k[q]; N=l.shape[1]
        if not N: continue
        m=(l+u)/2; z=[I(l[j],u[j]) for j in range(4)]; one,zero=I(np.ones(N)),None
        cm=bern(*poly(sh,[I(m[j]) for j in range(4)]),k); cb=bern(*poly(sh,[D(z[j],[one if i==j else zero for i in range(4)]) for j in range(4)]),k)
        first=(k&(k+1))==0; low=[]; con=[]                            # node 2^k-1: the piece begins at p=0, there the coefficient 0 is >=0 by itself
        for r in range(len(cm)):
            v=cm[r]; w=[]
            for j in range(4): g=cb[r].g[j]; d=(g*(z[j]-I(m[j]))) if g is not None else I(np.zeros(N)); v=v+d; w.append(np.maximum(-d.a,0))
            low.append(np.where(first,INF,v.a) if r==0 else v.a); con.append(w)
        low=np.array(low); bad=~(low>0).all(axis=0); i=np.where(bad)[0]
        if not len(i): continue
        r=np.argmin(np.where(np.isnan(low),-INF,low)[:,i],axis=0); con=np.nan_to_num(np.array(con),nan=1e300,posinf=1e300); mid=np.array([c.a*np.ones(N) for c in cm])[r,i]; lev=np.log2(k[i]+1).astype(int); con=con[r,:,i].T
        ysp=(~(mid>0))&(lev<LV)
        if sh in YS: n_=len(cm)-1; xi=r/n_; ysp=ysp|((lev<LV)&(mid<=.5*sum(comb(n_,s_)*xi**s_*(1-xi)**(n_-s_)*(cm[s_].a*np.ones(N))[i] for s_ in range(n_+1))))   # split p also where the coefficient is far below the polynomial
        wid=(u-l)[:,i]; con=np.where(wid>1e-11,con,-1.); j=np.argmax(np.where(con.max(axis=0)>=1e299,wid*(wid>1e-11),con),axis=0); l,u,m,k=l[:,i],u[:,i],m[:,i],k[i]; c=np.arange(len(i))
        if ((wid.max(axis=0)<=1e-11)&~ysp).any(): return False,done,l[:,np.argmax((wid.max(axis=0)<=1e-11)&~ysp)]
        l2,u1=l.copy(),u.copy(); z_=~ysp; u1[j[z_],c[z_]]=m[j[z_],c[z_]]; l2[j[z_],c[z_]]=m[j[z_],c[z_]]
        lo=np.hstack([lo,l,l2]); hi=np.hstack([hi,u1,u]); nd=np.concatenate([nd,np.where(ysp,2*k+1,k),np.where(ysp,2*k+2,k)])
    return True,done,None
def far2(x=Fr(1,10)):                                                # second choice, r>=10 r_h, a<=13/256, L<=1, every charge: lower bound of the inequality times p/F^2
    rt=lambda q,u:Fr(isqrt(q.numerator*10**24//q.denominator)+u,10**12); a=Fr(13,256); Qm=1+(a+5)/3; mu=2+a+Qm; A=1-4*a; ze=4*a*mu*x**5/A; sY=rt(1+ze,1); sA=rt(A,0); c=Fr(8,5)
    t=ze*5/2; J=3*(2-t)**2/(3-t)**2; e=24*x**3/(5*c-8*x**3); b=x**3/c/(1-x**3/c); R=2/(1-4/(5-3*b)*sY/(1+sY)); A1=max(R/6,Fr(1,2)); A2=max(R*R/6,R/4)
    r0=R*sY/10; R1=r0+x**3/2; R2=r0**2+x**3*r0/8; xt=48*Qm/(10*sA); Xt=10*mu/sA; ph=x**3*xt*R1; M=1-((11+2*e)*ph+e*x**3*Xt*xt*R2/2+5*xt**2*x**6*R2)/2
    oh=Fr(10,11); ol=1/(Fr(11,10)+e*e/60); sx=e*(3+e)*2*e/60; g=J*ol**2/2-A2/2*(3*(1-ol)+oh*e)-A1*sx
    return g*M-e/8*(oh+3*A1)**2 if ph<Fr(1,2) and M>0 and g>0 and t<2 else Fr(-1)
def share(sh,i,n,sec,G=16):                                          # G x G parts in the first two variables, slice i of n
    (z0,za),dead,ok,tot=S[sh][4][:2],time.time()+sec,0,0; ks=range(i,G*G,n); cut=lambda r,k:r[0] if k==0 else r[1] if k==G else r[0]+(r[1]-r[0])*k/G
    for k in ks:
        r=[(cut(z0,k//G),cut(z0,k//G+1)),(cut(za,k%G),cut(za,k%G+1))]+list(S[sh][4][2:]); a=np.array([[q[0]] for q in r]); b=np.array([[q[1]] for q in r]); T=time.time(); c,m,w=close(sh,a,b,dead); ok+=c; tot+=m
        print('%s %s part %d of %d boxes %d seconds %.0f'%('CLOSED2' if c else 'LEFT2',sh,k,G*G,m,time.time()-T),'' if c else 'open at '+' '.join('%.9g'%v for v in w),flush=True)
    print('RESULT2 %s %s slice %d of %d: %d of %d parts, boxes %d'%('CLOSED' if ok==len(ks) else 'LEFT',sh,i,n,ok,len(ks),tot)); return ok==len(ks)
def test(src):                                                       # controls
    random.seed(5); ok=True; g={}; code=open(src).read(); exec(code[:code.index('random.seed(int')],g); worst=0; shifted=0; tot=0
    for sh in ('a1_near1','a1_near2','a1_mid','a3_near1','a3_near2','a3_mid','a2_near2','c1_near1','c1_near2','c1_mid','a1n_near2','a3n_mid'):
        for _ in range(3):
            z=[p+(q-p)*random.uniform(.05,.95) for p,q in S[sh][4]]; y=random.uniform(.05,1.); nm=sh.replace('n_','_') +('_neutral' if 'n_' in sh else ''); c,pm=poly(sh,[I(v) for v in z]); lo=I(0.); p=pm*y
            for q in reversed(c): lo=lo*p+q
            val,_=g['value'](nm,z+[y]); par,ch=S[sh][:2]; K=1 if par<2 else z[0]; X=float(pm.a)*6*K/(1-float(pm.a)); P=float(p.a)
            x=1-z[3] if ch==1 else 1-z[2]*z[3] if ch==2 else z[3]; om=z[2]*z[3] if ch==1 else z[2]; L=(1-z[0])/(4*z[1]) if par==0 else z[0] if par==1 else 1.; Q2=(1-om)*(K+(z[1]*K*K+5*L)/3); mu=K+z[1]*K*K+L+Q2; e=24*Q2*x**3/(5*mu-8*Q2*x**3)
            fac=P*(2+e*P) if S[sh][2]<2 else P*(X+P*(4*K+X*(e-1)))**2; d=abs(float(lo.a)/(float(val)*fac)-1); worst=max(worst,d); tot+=1; shifted+=abs(float(lo.a)/(float(val)*fac*1.001)-1)>1e-6
    ok&=worst<1e-7 and shifted==tot; print('polynomial in p against check_formula.py (90 digits, differences): %d points, largest relative difference %.1e'%(tot,worst))
    r=np.random.default_rng(1); a,b=r.normal(size=(2,300)); n=0
    for F_,E_ in ((lambda p,q:p+q,lambda p,q:p+q),(lambda p,q:p*q,lambda p,q:p*q),(lambda p,q:p/q,lambda p,q:p/q)): v=F_(I(a),I(b)); n+=sum(not Fr(float(v.a[i]))<E_(Fr(a[i]),Fr(b[i]))<Fr(float(v.b[i])) for i in range(300))
    print('rounding: %d of 900 wrong'%n); ok&=n==0; v=far2(); w=far2(Fr(1,2)); ok&=v>0>w; print('far2: r>=10 r_h: %.4f ; control r>=2 r_h must fail: %s'%(v,w<0))
    for s in ('control_corner','control_neutral'): z=S[s][4]; c,m,_=close(s,np.array([[q[0]] for q in z]),np.array([[q[1]] for q in z]),time.time()+20,2e4); ok&=not c; print(s,'must stay open:',not c)
    z=[I(p+(q-p)*r.random(20000)) for p,q in S['control_corner'][4]]; c,pm=poly('control_corner',z); lo=I(0.); p=pm*I(r.random(20000))
    for q in reversed(c): lo=lo*p+q
    neg=int(((lo.b<0)&~excluded('control_corner',z)).sum()); ok&=neg>0; print('first choice at small nearly extremal holes: negative at %d of 20000 points (must be > 0)'%neg)
    z=[I(p+(q-p)*r.random(20000)) for p,q in S['c1_mid'][4]]; c,pm=poly('c1_mid',z); fs=FS; globals()['FS']=(); d,_=poly('c1_mid',z); globals()['FS']=fs; n=sum(int((~((u.a<=v.b)&(v.a<=u.b))).sum()) for u,v in zip(c,d))
    v=far2(Fr(1,4)); ok&=v>0; print('far2: r>=4 r_h: %.4f (covers the slow part 3/32<=x<=1/4 of c1_mid a second time)'%v)
    ok&=n==0; print('two forms of f and F: %d of 140000 coefficients do not meet (must be 0)'%n)
    z=S['control_mid'][4]; c,m,_=close('control_mid',np.array([[q[0]] for q in z]),np.array([[q[1]] for q in z]),time.time()+20,2e5); ok&=not c; print('control_mid must stay open:',not c)
    z=[I(p+(q-p)*r.random(20000)) for p,q in z]; c,pm=poly('control_mid',z); lo=I(0.); p=pm*I(r.random(20000))
    for q in reversed(c): lo=lo*p+q
    neg=int((lo.b<0).sum()); ok&=neg>0; print('control_mid: negative at %d of 20000 points (must be > 0)'%neg)
    k6=1-2*Fr(24495,10**4)/5; ok&=Fr(24495,10**4)**2>6 and k6*(1+2*Fr(97,32))**2>1 and k6*(1+Fr(6,64))**2>Fr(1,64) and Fr(3,64)<Fr(1,20)<Fr(13,256) and Fr(19,128)<Fr(3,20)<Fr(39,256) and Fr(.9)>=Fr(9,10) and Fr(19,64)<Fr(3,10) and Fr(3,32)<Fr(1,10)
    print('RESULT2 TEST '+('PASSED' if ok else 'FAILED')); return ok
if __name__=='__main__':
    v=sys.argv
    if v[1:]==['names']: print('\n'.join(n for n in S if n[:7]!='control')); sys.exit(0)
    if v[1:2]==['test']: sys.exit(not test(v[2] if len(v)>2 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_formula.py')))
    if len(v)!=5 or v[1] not in S: print('RESULT2 LEFT: wrong call, nothing was run'); sys.exit(1)
    sys.exit(not share(v[1],int(v[2]),int(v[3]),float(v[4])))
