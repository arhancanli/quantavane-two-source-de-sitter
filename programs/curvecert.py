"""The curve of O6/D6 solutions (Proposition 6 of the paper), ball arithmetic.  For every r in [r0,r1] the nine equations have a solution with all printed signs, t > 0, T > 0;
it is unique in a moving box and continuous in r, and at r = -1/2 it is the point of cert6.py.  In every box a direction with V'' < 0 is found and checked (tachyon).
Method: Krawczyk test for the unknown w in X(r) = Xc + v(r-rc) + w (v = tangent), with the polynomials expanded exactly in r-rc; neighbouring boxes are joined at their common end.
usage: curvecert.py r0 r1 cap      (rationals; cap bounds the number of boxes per scale)"""
import sys,time
from cert6 import *
from flint import arb_poly
from tach import HS,KD
import numpy as np
fctx.prec=150
def evp(p,X):
    S=arb_poly([0])
    for e,c in p.terms():
        q=arb_poly([arb(c)])
        for i,n in enumerate(e):
            for _ in range(int(n)): q=q*X[i]
        S=S+q
    return S
Jf=lambda Y,cols:arb_mat(9,len(cols),[ev(DP[n][i],Y) for n in names for i in cols]); mid=lambda M:arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()]); I9=arb_mat(9,9,[int(i==j) for i in range(9) for j in range(9)]); u1=arb(0,1)
def newton(X):
    for _ in range(12):
        dx=mid(Jf(X,range(1,10))).solve(arb_mat(9,1,[ev(PR[n],X) for n in names])); X=[X[0]]+[arb((X[i+1]-dx[i,0]).mid()) for i in range(9)]
        if max(abs(float((dx[i,0]/X[i+1]).mid())) for i in range(9))<1e-36: break
    return X
HP=[[(a_,i-1,j,g) for a_,n in enumerate(names) for i in range(1,10) for g in [DP[n][i].derivative(j)] if not g.is_zero()] for j in range(10)]; DT=[t.derivative(j) for j in range(10)],[T.derivative(j) for j in range(10)]
def peval(p,d):
    S=arb(0)
    for k_ in range(p.degree(),-1,-1): S=S*d+p[k_]
    return S
def step(X,rc,hw):
    """X approximate zero at rc, half width hw; returns None or (enclosure for all r, function r->uniqueness box, centre, enclosures of t and T)"""
    X=newton([arb(rc)]+X[1:]); Yi=mid(mid(Jf(X,range(1,10))).inv()); v=mid((Yi*Jf(X,[0]))*arb(-1)) if hw else arb_mat(9,1); d=u1*arb(hw)
    P=[arb_poly([X[0],1])]+[arb_poly([X[i+1],v[i,0]]) for i in range(9)]; co=[evp(PR[n],P) for n in names]; JP=[[evp(DP[n][i],P) for i in range(1,10)] for n in names]
    f0=arb_mat(9,1); dk=arb(1); E0=I9
    for k_ in range(8):
        f0=f0+(Yi*arb_mat(9,1,[c[k_] for c in co]))*dk; E0=E0-(Yi*arb_mat(9,9,[c[k_] for row in JP for c in row]))*dk; dk=dk*d
    w=[2*abs(f0[i,0]).upper()+abs(X[i+1])*arb(2)**-80 for i in range(9)]
    for it in range(5):
        box=[X[0]+d]+[X[i+1]+v[i,0]*d+u1*w[i] for i in range(9)]; E=E0
        for j in range(1,10):
            M=arb_mat(9,9); 
            for a_,i,j_,g in HP[j]: M[a_,i]=ev(g,box)
            E=E-(Yi*M)*(u1*w[j-1])
        K=E*arb_mat(9,1,[u1*q for q in w])-f0
        if all(abs(K[i,0])<w[i] for i in range(9)):
            tts=[peval(evp(p,P),d)+sum((ev(D_[j],box)*u1*w[j-1] for j in range(1,10)),arb(0)) for p,D_ in ((t,DT[0]),(T,DT[1]))]
            tts+=[P,box,w,d]
            return [box[0]]+[X[i+1]+v[i,0]*d+K[i,0] for i in range(9)],(lambda rr:[arb(rr)]+[X[i+1]+v[i,0]*(arb(rr)-X[0])+u1*w[i] for i in range(9)]),X,tts
        w=[2*abs(K[i,0]).upper() for i in range(9)]
    return None
def start(r0):
    """floating point only: follow the curve from r = -1/2 to r0; the result is certified afterwards"""
    X=newton(point()); r0=arb(r0)
    while abs(float(X[0].mid())-float(r0.mid()))>1e-15:
        x=float(X[0].mid()); g=float(r0.mid())-x; b=min(1+x,-x)/12; g=arb(g) if abs(g)<=b else arb(b if g>0 else -b)
        v=mid(Jf(X,range(1,10))).solve(mid(Jf(X,[0])))
        X=newton([arb((X[0]+g).mid()) if abs(float((X[0]+g-r0).mid()))>1e-15 else arb(r0.mid())]+[arb((X[i+1]-v[i,0]*g).mid()) for i in range(9)])
    return X
inside=lambda Y,B:all(B[i].contains(Y[i]) for i in range(1,10))
if __name__=='__main__':
    r0,r1=[fmpq(*map(int,x.split('/'))) for x in sys.argv[1:3]]; cap=int(sys.argv[3]) if len(sys.argv)>3 else 20; etas=[-99,99]; t0=time.time(); lo=r0; dl=(1+r0)/100; n=0; Tmin=(9e9,0); ratio=[9,0]; dmin=1; lim=3-2*arb(2).sqrt(); allT8=allrat=True; half_=None
    Z=step(start(r0),r0,0)[0]; stop=False; end=lambda Z:'F0 %s t %s T %s'%(Z[4].str(8),ev(t,Z).str(8),ev(T,Z).str(8)); e0=end(Z); rh=fmpq(-1,2); XH=[x+arb(0,1)*arb(2)**-100 for x in point()]
    while lo<r1:
        m_=float(min(1+lo,-lo))/cap; dl=min(dl,fmpq(max(1,int(m_*10**9)),10**9)); hi=min(lo+dl,r1); good=False; S=step(Z,(lo+hi)/2,(hi-lo)/2)
        if S:
            Bx,bf,Xc,(tt,TT,P_,box_,w_,d_)=S
            if tt>0 and TT>0 and all(Bx[i]>0 for i in (1,2,3,4,5,6,9)) and inside(Z,bf(lo)):
                Zn=step(Xc,hi,0)
                if Zn and inside(Zn[0],bf(hi)): good=True
                if good:
                    M=np.array([[float(ev(HS[a][b],Xc).mid()) for b in range(5)] for a in range(5)]); sK=np.sqrt(np.array(KD,float)); ew,ev_=np.linalg.eigh(M/sK[:,None]/sK); nv=[fmpq(int(round(x*1000)),1000) for x in ev_[:,0]/sK]
                    q=sum((HS[a][b]*nv[a]*nv[b] for a in range(5) for b in range(5)),one*0); val=(peval(evp(q,P_),d_)+sum((ev(q.derivative(j),box_)*u1*w_[j-1] for j in range(1,10)),arb(0)))/arb(sum(KD[a]*nv[a]**2 for a in range(5)))
                    if not val<0: good=False
                    else: lowest=(float(val.lower()),float(val.upper()))
        if not good:
            dl=dl/2
            if dl<fmpq(1,10**8): print('STOP at',float(lo)); stop=True; break
            continue
        n+=1; half_=(inside(XH,bf(rh)) and half_ is not False) if lo<=rh<=hi else half_; etas=[max(etas[0],lowest[1]),min(etas[1],lowest[0])]; lT=float(TT.lower()); Tmin=min(Tmin,(lT,float(lo))); rat=TT/tt; ratio=[min(ratio[0],float(rat.lower())),max(ratio[1],float(rat.upper()))]; allT8&=bool(TT>8); allrat&=bool(rat<lim); dmin=min(dmin,float(dl)); Z=Zn[0]; lo=hi
        if n%400==0: print(n,'%.5f'%float(lo),'T %.4f'%lT,'step %.1e'%float(dl),'%.0fs'%(time.time()-t0),flush=True)
        if n%3==0:
            nx=dl*fmpq(5,4); dl=fmpq(round(float(nx)*10**9),10**9)
    print('at r0: %s | at the upper end: %s'%(e0,end(Z)))
    print('boxes %d, smallest step %.1e, %.0f s | lower bound of T %.6f near r=%.4f | T/t in [%.6f,%.6f] | T/t < 3-2 sqrt 2: %s | quotients in [%.4f,%.4f]'%(n,dmin,time.time()-t0,Tmin[0],Tmin[1],ratio[0],ratio[1],allrat,etas[1],etas[0]))
    print('RESULT r in [%s,%s] complete: %s | contains the point r=-1/2: %s | T > 8 Lam: %s | mass^2 below %.2f Lam everywhere: %s'%(r0,r1,lo==r1 and not stop,half_ is True,allT8,-0.31 if etas[0]>-2.87 else -2.87,etas[0]<-0.31))
