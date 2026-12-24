# Exact check (random rational points) of the identities for two solutions at equal r. Base equations: d/dtau of (r,w,v,q,phat): r'=wr, w'=q/6-vw-w^2, v'=1-v^2-q/2, q'=phat, phat'=v phat+r^2 Q,
# 2 v phat = 2q - q^2/2 - 6 r^2 B, B = 1-2vw-3w^2, Q = q-12w^2-12vw; dot = d/dln r = (1/w) d/dtau.
from fractions import Fraction as F
import random, sys
random.seed(70); ok=True; cnt=0
def rnd(lo=1,hi=40): return F(random.randint(lo,hi),random.randint(7,29))
def state(R):
    w,v,q=rnd(1,30),rnd(-30,40),rnd(1,60)
    if v==0: v=F(1,3)
    B=1-2*v*w-3*w*w; Q=q-12*w*w-12*v*w; ph=(2*q-q*q/2-6*R*B)/(2*v)
    dw=(q/6-v*w-w*w)/w; dv=(1-v*v-q/2)/w; dq=ph/w; dph=(v*ph+R*Q)/w                       # dot
    f=w*w; df=2*w*dw; N=-2*v*w; dN=-2*(dv*w+v*dw); sg=(N+q/6)/f; dsg=(dN+dq/6)/f-sg*df/f; pi=ph/w; dpi=dph/w-pi*dw/w; n=N/f
    h=(pi+(7-2*sg)*q)/6; dh=(dpi+(7-2*sg)*dq-2*dsg*q)/6; Pt=6*R-pi
    return dict(f=f,df=df,N=N,sg=sg,dsg=dsg,pi=pi,dpi=dpi,n=n,h=h,dh=dh,Pt=Pt,q=q,dq=dq,Q=Q,B=B,w=w,v=v)
def eq(name,a,b):
    global ok,cnt
    cnt+=1
    if a!=b: ok=False; print("WRONG",name)
for _ in range(200):
    R=rnd(1,60); a,b=state(R),state(R); s=a
    eq("f.",s["df"],s["q"]/6+(s["sg"]-2)*s["f"]); eq("q.",s["dq"],s["pi"]); eq("pi.",s["dpi"],s["pi"]-12*R+s["Pt"]*s["sg"]); eq("sigma.",s["dsg"],s["sg"]+(s["h"]-2)/s["f"])
    eq("sigma=2+Q/6f",s["sg"],2+s["Q"]/(6*s["f"])); eq("(8)",(s["sg"]*s["f"]-s["q"]/6)*s["Pt"],2*s["q"]-s["q"]**2/2-6*R+18*R*s["f"]); eq("n",s["n"],s["sg"]-s["q"]/(6*s["f"]))
    eq("6h.",6*s["dh"],s["pi"]*(1-s["sg"])-6*R*(2-s["sg"])+(7-2*s["sg"])*s["pi"]-2*s["q"]*(s["sg"]+(s["h"]-2)/s["f"]))
    eq("6(h-2)",6*(s["h"]-2),s["pi"]+7*s["q"]-12*(1-s["v"]**2)-(s["q"]/s["w"]-6*s["v"])**2/3)
    eq("w(2-sigma)",s["w"]*(2-s["sg"]),2*(s["w"]+s["v"])-s["q"]/(6*s["w"]))
    D=lambda k:b[k]-a[k]; S=a["f"]*D("sg")                                                    # b = solution 2 (upper), a = solution 1
    eq("(9) f",D("df"),D("q")/6+(b["sg"]-2)*D("f")+S); eq("(9) pi",D("dpi"),(1-a["sg"])*D("pi")+b["Pt"]*D("sg"))
    eq("(9) sigma",a["f"]*D("dsg"),S*(1-a["q"]/(3*a["f"]))+(D("pi")+(7-2*b["sg"])*D("q"))/6+(2-b["h"])*D("f")/b["f"])
    eq("(10)",a["df"]*D("sg")+a["f"]*D("dsg"),S*(a["n"]-1)+(D("pi")+(7-2*b["sg"])*D("q"))/6+(2-b["h"])*D("f")/b["f"])
    # difference of (8), general form: Pt_1 [sigma_2 Df + S - Dq/6] - N_2 Dpi = (2-(q1+q2)/2) Dq + 18 R Df
    eq("D(8)",a["Pt"]*(b["sg"]*D("f")+S-D("q")/6)-b["N"]*D("pi"),(2-(a["q"]+b["q"])/2)*D("q")+18*R*D("f"))
if "control" in sys.argv: eq("control",a["df"],a["q"]/6+(a["sg"]-1)*a["f"])
print("%d identities"%cnt); print("RESULT identities","PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
