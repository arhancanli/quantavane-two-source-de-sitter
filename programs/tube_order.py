# Interval check of (F3)-(F6) with c = R (c0 + c1 R), c3 = k0 + k1 R on the throat tube |v-V| <= 1e-4 S^4, |w-W| <= 2e-4 S^4 (S = q+3R), region q = 3R + e R^2, 0 <= e <= 3.6+30R, 0 <= R <= RMAX,
# and of the upper barrier: q. > (3R+3.6R^2+30R^3). on e = 3.6+30R. Everything divided by powers of R (exactly) so that R = 0 is included. nu = 12/q-6 (Lemma O3). Exit code 1 on failure.
import sys, numpy as np
from fractions import Fraction as F
from math import comb
import throat as T
from throat import I, iv, padd, pmul, ipow, Block
E0,E1=F(36,10),F(30); RMAX=F(16,100)
def sub(p): # (q,R) -> {power of R: coefficients in e}
    out={}
    for (i,j),x in p.items():
        for m in range(i+1):
            o=out.setdefault(i+j+m,[]); o+=[F(0)]*(m+1-len(o)); o[m]+=x*comb(i,m)*F(3)**(i-m)
    return out
def msk(x,lo=True): return x
def pos(x): return I(np.maximum(x.a,0),np.maximum(x.b,0))
def run(c0,c1,k0,k1,at,bt,ne,nr,verbose=True,barrier=True):
    V,W,_,_=T.setup(); one={(0,0):F(1)}; q_={(1,0):F(1)}
    V_,W_=sub(V),sub(W); assert not any(W_.get(0,[0]))
    # exact polynomials
    qq={1:[F(3)],2:[F(0),F(1)]}                       # q
    def mul(a,b):
        r={}
        for i,x in a.items():
            for j,y in b.items():
                o=r.setdefault(i+j,[]); o+=[F(0)]*(len(x)+len(y)-1-len(o))
                for k,s in enumerate(x):
                    for l,t in enumerate(y): o[k+l]+=s*t
        return r
    def lin(*ps):
        r={}
        for c,p in ps:
            for d,x in p.items():
                o=r.setdefault(d,[]); o+=[F(0)]*(len(x)-len(o))
                for k,s in enumerate(x): o[k]+=F(c)*s
        return {d:x for d,x in r.items() if any(x)}
    ZP=lin((1,mul(qq,V_)),(-6,W_)); YP=lin((1,qq),(-6,mul(V_,W_))); VP=lin((1,{0:[F(1)]}),(-1,mul(V_,V_)))
    assert min(ZP)>=2 and min(YP)>=2 and min(VP)>=1    # qV-6W = O(R^2), q-6VW = O(R^2), 1-V^2 = O(R)
    tot={}
    c0,c1,k0,k1=[iv(F(x)) for x in (c0,c1,k0,k1)]; A=I(-at,at); Bt=I(-bt,bt)
    for i in range(nr):
        R0,R1=RMAX*F(i,nr),RMAX*F(i+1,nr); emax=E0+E1*R1
        for j in range(ne):
            e0,e1=emax*F(j,ne),emax*F(j+1,ne); b=Block((e0,e1,R0,R1)); T.CUR=b; e,R=b.th,b.S
            S1=6+e*R; t4=ipow(S1,4); R2=R*R; R3=R2*R; a4=t4*A; b4=t4*Bt                    # a = R^4 a4, b = R^4 b4
            v=T.ev(V_,e,R)+R2*R2*a4; w1=T.ev(W_,e,R,1)+R3*b4; qr=3+e*R; q=R*qr
            cR=c0+c1*R; c3=k0+k1*R                                                         # c/R and c3 on the block
            iw=T.inv(w1); sR=2*R+2*v*iw-qr*iw*iw*iv(F(1,6))                                # (2-sigma) R
            nR=-2*v*iw
            Z=T.ev(ZP,e,R,2)+R2*(R*qr*a4-6*b4)                                            # (q v - 6 w)/R^2
            Y=T.ev(YP,e,R,2)-6*R2*(T.ev(V_,e,R)*b4+T.ev(W_,e,R,1)*R*a4+R3*R*a4*b4)          # (q - 6 v w)/R^2 ; vw-VW = V b + W a + a b
            U=T.ev(VP,e,R,1)-R3*a4*(v+T.ev(V_,e,R))                                        # (1-v^2)/R
            kk=qr+Z*iw*iv(F(1,3))                                                          # (k-2)/R
            g=e-qr*qr*iv(F(1,4))+9*R*w1*w1; pp=g*T.inv(v*w1)                               # -Pt/R ; pi/R = 6 + pp
            hh=6+pp+7*qr-R*Y*Y*iw*iw*iv(F(1,3))-12*U                                       # 6(h-2)/R
            r={}
            r["F3"]=2-q-R*pp*iv(F(1,6))+cR*R*(lambda x:I(np.minimum(x.a,0),np.minimum(x.b,0)))(18*R+2*R*pp-pp*sR)
            r["F4 (x R)"]=R*iv(F(1,2))+sR*iv(F(1,3))-cR*R*pos(hh)*iw*iw*iv(F(1,6))
            r["F5"]=cR*sR+2*c0*R+4*c1*R2-iv(F(1,6))-c3                                     # c. = 2 c0 R + 4 c1 R^2
            r["F6 (x R)"]=2*k1*R2+c3*(12*T.inv(qr)-5*R)-R*iv(F(1,2))-sR*iv(F(1,3))-cR*R*pos(-hh)*iw*iw*iv(F(1,6))
            r["w/R"]=w1; r["pi/R"]=6+pp; r["v"]=v; r["2-sigma (x R)"]=sR
            if barrier and j==ne-1 or (barrier and e1>=E0+E1*R0):                          # part with e = 3.6+30R: evaluated on the whole block, enough
                r["barrier"]=pp-R*(4*E0)-R2*(6*E1)
                bad=e.b<float(E0)+float(E1)*R.a-1e-9; r["barrier"]=I(np.where(bad,9.,r["barrier"].a),r["barrier"].b)
            for k,x in r.items():
                m=float(np.min(x.a)) if np.all(np.isfinite(x.a)) else -9.
                if m<tot.get(k,(9e9,))[0]: tot[k]=(m,round(float(e0),2),round(float(R0),4))
    ok=all(x[0]>0 for x in tot.values())
    if verbose:
        for k,x in tot.items(): print("  %-16s minimum %.4e at e=%.2f R=%.4f"%(k,*x),"" if x[0]>0 else "FAIL")
    return ok
if __name__=="__main__":
    ne,nr=int(sys.argv[1]),int(sys.argv[2]); print("region 0<=R<=%s, 0<=e<=3.6+30R, blocks %d x %d (common end points), 25 parts each"%(RMAX,ne,nr))
    C=("0.2359","0.4","0.1999","0.25")                                                      # at R = 0.16: c = 0.047984 < 0.048, c3 = 0.2399 < 0.24, the start values of zone2.cpp
    print("c = R(%s+%s R), c3 = %s+%s R"%C); assert (F(C[0])+F(C[1])*RMAX)*RMAX<F(48,1000)-F(1,10**6) and F(C[2])+F(C[3])*RMAX<F(24,100)-F(1,10**6) and F(C[2])>F(1,6)
    ok=run(*C,1e-4,2e-4,ne,nr)
    print("control 1, c = 0.9 R:"); a=run("0.9","0",*C[2:],1e-4,2e-4,6,16)
    print("control 2, c3 = 0.17:"); b=run(*C[:2],"0.17","0",1e-4,2e-4,6,16)
    print("controls rejected:",not a and not b); print("RESULT tube order","PASSED" if ok and not a and not b else "FAILED"); sys.exit(0 if ok and not a and not b else 1)
