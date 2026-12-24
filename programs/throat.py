# Interval arithmetic and the polynomials V, W (fit.json). Exit code 1 on failure. Rounding: every operation widened by nextafter.
import numpy as np, sys
from fractions import Fraction as F
class I:
    __slots__=("a","b")
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
def dn(x): return np.nextafter(x,-np.inf)
def up(x): return np.nextafter(x,np.inf)
def iv(x):
    if isinstance(x,I): return x
    if isinstance(x,F): f=float(x); return I(dn(f),up(f)) if F(f)!=x else I(f)
    return I(x)
def add(x,y): x,y=iv(x),iv(y); return I(dn(x.a+y.a),up(x.b+y.b))
def neg(x): return I(-x.b,-x.a)
def mul(x,y):
    x,y=iv(x),iv(y); p=np.stack(np.broadcast_arrays(x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b)); return I(dn(p.min(0)),up(p.max(0)))
def inv(x): assert np.all(x.a>0); return I(dn(1/x.b),up(1/x.a))
I.__add__=I.__radd__=lambda s,o:add(s,o); I.__neg__=neg; I.__sub__=lambda s,o:add(s,neg(iv(o))); I.__rsub__=lambda s,o:add(o,neg(s)); I.__mul__=I.__rmul__=lambda s,o:mul(s,o); I.__truediv__=lambda s,o:mul(s,inv(iv(o)))
def ipow(x,n): # x>=0
    return I(dn(x.a**n)*(1-1e-15),up(x.b**n)*(1+1e-15)) if n else I(np.ones_like(x.a))
# ---- polynomials in (q,R): dict (i,j)->Fraction
def pmul(p,q,N=99):
    r={}
    for (i,j),x in p.items():
        for (k,l),y in q.items():
            if i+j+k+l<=N: r[i+k,j+l]=r.get((i+k,j+l),0)+x*y
    return r
def padd(*ps):
    r={}
    for c,p in ps:
        for k,x in p.items(): r[k]=r.get(k,0)+F(c)*x
    return {k:x for k,x in r.items() if x}
def dq(p): return {(i-1,j):i*x for (i,j),x in p.items() if i}
def RdR(p): return {(i,j):j*x for (i,j),x in p.items() if j}
q_={(1,0):F(1)}; R_={(0,1):F(1)}; one={(0,0):F(1)}
def defects(V,W,N=99):
    G0=padd((1,q_),(F(-1,4),pmul(q_,q_)),(-3,R_))
    VW=pmul(V,W,N); WW=pmul(W,W,N)
    g=padd((1,G0),(6,pmul(R_,VW,N)),(9,pmul(R_,WW,N)))          # = V q'
    Fv=padd((1,one),(-1,pmul(V,V,N)),(F(-1,2),q_)); Fw=padd((F(1,6),q_),(-1,VW),(-1,WW))
    dv=padd((1,pmul(V,Fv,N)),(-1,pmul(dq(V),g,N)),(-2,pmul(pmul(RdR(V),W,N),V,N)))
    dw=padd((1,pmul(V,Fw,N)),(-1,pmul(dq(W),g,N)),(-2,pmul(pmul(RdR(W),W,N),V,N)))
    return dv,dw                                                  # V * defect
def manifold(N):
    V=dict(one); W={}
    for n in range(1,N+1):
        dv,dw=defects(V,W,n)
        for (p,D,e) in ((V,dv,2),(W,dw,1)):
            c={}
            for i in range(n,-1,-1): # (i+e) c_i - 3(i+1) c_{i+1} (one more R) = D
                c[i]=(D.get((i,n-i),F(0))+3*(i+1)*c.get(i+1,F(0)))/(i+e)
            for i,x in c.items():
                if x: p[i,n-i]=x
    return V,W
def homog(p): # degree d -> list of coefficients in theta, q=S th, R=S(1-th)/3
    out={}
    for (i,j),x in p.items():
        t=[F(1)]
        for _ in range(j): t=[(t[k] if k<len(t) else 0)-(t[k-1] if k else 0) for k in range(len(t)+1)]
        t=[F(0)]*i+[c*x/F(3)**j for c in t]
        o=out.setdefault(i+j,[]); o+= [F(0)]*(len(t)-len(o))
        for k,c in enumerate(t): o[k]+=c
    return out
def dth(h): return {d:[k*c for k,c in enumerate(t)][1:] or [F(0)] for d,t in h.items()}
def ev(h,th,S,shift=0): # centred form: value at the centre + derivative enclosures
    tc=I((th.a+th.b)/2); Sc=I((S.a+S.b)/2); hh={d-shift:t for d,t in h.items() if any(t)}; assert all(d>=0 for d in hh)
    if not hh: return I(np.zeros_like(S.a))
    dS={d-1:[d*c for c in t] for d,t in hh.items() if d} or {0:[F(0)]}
    return ev0(hh,tc,Sc)+ev0(dth(hh),th,S)*(th-tc)+ev0(dS,th,S)*(S-Sc)
def ev0(h,th,S,shift=0): # sum_d S^(d-shift) h_d(th)
    r=I(np.zeros_like(S.a))
    for d,c in h.items():
        assert d>=shift or not any(c)
        if d<shift: continue
        t=I(np.zeros_like(S.a))
        for x in reversed(c): t=t*th+iv(x)
        r=r+t*ipow(S,d-shift)
    return r
N,M=6,4
RMAX=F(16,100); QS=F(1)
def setup():
    import json; V,W=manifold(4); fit=json.load(open("fit.json"))
    for p,k in ((V,"V"),(W,"W")):
        for i,j,x in fit[k]: p[i,j]=F(x,2**24)
    dv,dw=defects(V,W); assert min(i+j for i,j in dv)==5==min(i+j for i,j in dw)
    return V,W,dv,dw
T0=F(2,5)
def blocks(nt=20,ns=16):                          # cover theta in [2/5,1], S in [0,min(1/theta,.48/(1-theta))]
    L=[]
    for i in range(nt):
        a=T0+F(3,5)*F(i,nt); b=T0+F(3,5)*F(i+1,nt); smax=1/a if b==1 else min(1/a,F(48,100)/(1-b)); smax=F(int(smax*4096)+1,4096)
        L+= [(a,b,smax*k/ns,smax*(k+1)/ns) for k in range(ns)]
    return L
def shift1(c,x):                                  # coefficients of c(x+u) in u, exact
    c=list(c)
    for i in range(len(c)):
        for k in range(len(c)-2,i-1,-1): c[k]+=x*c[k+1]
    return c
class Block:
    def __init__(s,b,m=5):
        s.tc=(b[0]+b[1])/2; s.Sc=(b[2]+b[3])/2; ht=(b[1]-b[0])/2; hs=(b[3]-b[2])/2
        g=lambda h:(lambda e:(dn(e[:-1]),up(e[1:])))(float(h)*np.linspace(-1,1,m+1))
        (ta,tb),(sa,sb)=g(ht),g(hs); ta,sa=[x.ravel() for x in np.meshgrid(ta,sa)]; tb,sb=[x.ravel() for x in np.meshgrid(tb,sb)]
        s.u=I(ta,tb); s.w=I(sa,sb); s.th=s.u+iv(s.tc); t=s.w+iv(s.Sc); s.S=I(np.maximum(t.a,0),t.b)
CUR=None
def ev(h,th,S,shift=0):
    B=CUR; hh={d-shift:t for d,t in h.items() if any(t)}
    if not hh: return I(np.zeros_like(B.S.a))
    assert min(hh)>=0
    D=max(hh); K=max(len(t) for t in hh.values()); M_=[shift1(hh.get(d,[])+[F(0)]*(K-len(hh.get(d,[]))),B.tc) for d in range(D+1)]
    cols=[shift1([M_[d][k] for d in range(D+1)],B.Sc) for k in range(K)]  # cols[k][d]: u^k w^d
    r=I(np.zeros_like(B.S.a))
    for k in reversed(range(K)):
        t=I(np.zeros_like(B.S.a))
        for d in reversed(range(D+1)): t=t*B.w+iv(cols[k][d])
        r=r*B.u+t
    return r
def quantities(P,th,S,cv,cw):
    V,W,dv,dw=P; al=I(-cv,cv); be=I(-cw,cw); Sm=ipow(S,M); H={k:ev(homog(p),th,S) for k,p in dict(V=V,Vq=dq(V),VR=RdR(V),Wq=dq(W),WR=RdR(W)).items()}
    W1=ev(homog(W),th,S,1); v=H["V"]+Sm*al; w1=W1+ipow(S,M-1)*be; w=S*w1; q=S*th; R1=(1-th)*iv(F(1,3)); R=S*R1
    G1=th-S*th*th*iv(F(1,4))-(1-th)              # G0/S
    qd1=G1/v+6*R1*w+9*R1*w*w/v                    # q'/S
    return H,W1,v,w1,w,q,R1,R,G1,qd1,Sm
def check(P,cv,cw,k1,k2,bl):
    global CUR
    V,W,dv,dw=P; ok=True; low=bl[0]==T0; CUR=Block(bl); th,S=CUR.th,CUR.S; res={}
    def rep(name,x,sign): 
        res[name]=float((-x.b).min() if sign<0 else x.a.min())
    H,W1,v,w1,w,q,R1,R,G1,qd1,Sm=quantities(P,th,S,cv,cw); W0=S*W1; Vv=H["V"]; 
    dV=ev(homog(dv),th,S,M)/Vv; dW=ev(homog(dw),th,S,M)/Vv
    lam=qd1+2*w*(1-th)                             # S'/S
    def dqd(al,be): # (q'(v,w)-q'(V,W))/S^M
        return S*G1*(-al)/(v*Vv)+6*R*be+9*R*(be*(w+W0)/v-W0*W0*al/(v*Vv))
    for sg in (1,-1):
        al=I(sg*cv); be=I(-cw,cw); a_=dV-al*(2*Vv+Sm*I(-cv,cv))-H["Vq"]*dqd(al,be)-2*H["VR"]*be-M*al*lam
        # note: RdR(V)=R V_R, so the term is 2 V_R b R = 2 (R V_R) b
        rep("tube v, side %+d"%sg,a_,-sg)
        al=I(-cv,cv); be=I(sg*cw); b_=dW-(al*w+Vv*be)-be*(w+W0)-H["Wq"]*dqd(al,be)-2*H["WR"]*be-M*be*lam
        rep("tube w, side %+d"%sg,b_,-sg)
    rep("w/S > 0",w1,1); rep("v > 0",v,1)
    # cone: dw in [0,k1] dq, dv in [-k2,0] dq, at equal r
    vd=1-v*v-q*iv(F(1,2)); qw=th/(6*w1)             # q/(6w)
    vq1=ev(homog(padd((1,one),(-1,pmul(V,V)),(F(-1,2),q_))),th,S,1)-ipow(S,M-1)*I(-cv,cv)*(Vv+v)   # v'/S
    vw=vq1/w1                                       # v'/w
    qdw=qd1/w1                                      # q'/w
    cw_=-qdw+3*R*(2*v+6*w)/v; cv_=-(S*qd1)/v+6*R*w/v; gq=(1-0.5*q)/v
    # cone around the tangent of the graph: dw = (Wq+bt) dq, dv = (Vq+at) dq, |bt|<=k1, |at|<=k2, at equal r
    Wq,Vq=H["Wq"],H["Vq"]; DWq=ev(homog(dq(dq(W))),th,S)*(S*qd1)+2*w*ev(homog(RdR(dq(W))),th,S); DVq=ev(homog(dq(dq(V))),th,S)*(S*qd1)+2*w*ev(homog(RdR(dq(V))),th,S)
    g0=cw_*Wq+cv_*Vq+gq; box=lambda k:I(np.full_like(S.a,-k),np.full_like(S.a,k))
    c0=-(qw+w)*Wq-w*Vq+iv(F(1,6))-Wq*g0-DWq; cb=-(qw+w)-g0-Wq*cw_; ca=-w-Wq*cv_
    d0=-vw*Wq-2*v*Vq-0.5-Vq*g0-DVq; db=-vw-Vq*cw_; da=-2*v-g0-Vq*cv_
    res["|c0|"]=-float(np.maximum(abs(c0.a),abs(c0.b)).max()); res["|d0|"]=-float(np.maximum(abs(d0.a),abs(d0.b)).max())
    for sg in (1,-1):
        rep("cone w, side %+d"%sg,c0+cb*(sg*k1)+ca*box(k2)-(cw_*(sg*k1)+cv_*box(k2))*(sg*k1),-sg)
        rep("cone v, side %+d"%sg,d0+da*(sg*k2)+db*box(k1)-(cw_*box(k1)+cv_*(sg*k2))*(sg*k2),-sg)
    if low: # part of the block that contains theta=2/5: u at its lower end
        CUR.u=I(np.full_like(CUR.u.a,CUR.u.a.min()),np.full_like(CUR.u.a,up(up(CUR.u.a.min())))); CUR.th=CUR.u+iv(CUR.tc); th=CUR.th
        H,W1,v,w1,w,q,R1,R,G1,qd1,Sm=quantities(P,th,S,cv,cw)
        rep("theta=.4: p/(sr)+q<0",G1+6*R1*v*w+9*R1*w*w+v*w*th,-1); rep("theta=.4: B>0",1-2*v*w-3*w*w,1); rep("theta=.4: Q<0",th-12*w1*(w+v),-1)
    return res
if __name__=="__main__":
    P=setup(); V,W=P[:2]
    print("V",{k:str(x) for k,x in V.items() if sum(k)<=2}); print("W",{k:str(x) for k,x in W.items() if sum(k)<=2})
    cv,cw,k1,k2=[float(x) for x in sys.argv[1:5]]
    tot={}; where={}
    for bl in blocks(int(sys.argv[5]),int(sys.argv[6])):
        for k,x in check(P,cv,cw,k1,k2,bl).items():
            if x<tot.get(k,9e9): tot[k]=x; where[k]=tuple(round(float(y),3) for y in bl)
    for k,x in tot.items(): print("  %-26s margin %.3e at %s %s"%(k,x,where[k],"" if x>0 else "FAIL"))
    ok=all(x>0 for k,x in tot.items() if k[0]!="|"); print("tube widths at S=1.48: v %.2e w %.2e"%(cv*1.48**M,cw*1.48**M)); print("RESULT throat", "PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
