# Independent check of "zone3 point q": own integration in double precision (Runge-Kutta, small steps) and own formulas for the tests.
# usage: ./zone3 point Q > FILE ; python3 point.py FILE Q [control]      control: a changed equation (R' = 2.001 wR) must be recognized
import sys
from throat import setup
from fractions import Fraction as F
def main(name,q0,k):
    V,W,_,_=setup(); R=F(16,100); q=F(q0); val=lambda P:float(sum(x*q**i*R**j for (i,j),x in P.items()))
    w,v,q,R=val(W),val(V),float(q0),.16; x=[w,v,q,(q-q*q/4-3*R*(1-3*w*w-2*v*w))/v,R]
    def fl(y): w,v,q,p,R,c,c3=y; f=w*w; n=-2*v/w; s=n+q/(6*f); h=(p/w+(7-2*s)*q)/6; nu=max(0,12/q-6); return [q/6-v*w-f,1-v*v-q/2,p,v*p+R*(q-12*f-12*v*w),k*w*R, w*(1/6+c3-c*(2-s)), w*((7-2*s)/6+c*max(0,2-h)/f-c3*(1+nu))]
    y=x+[.048,.24]; bad=[]; n=0; big=0; m1=m2=9.; last=0
    for l in open(name):
        if not l.startswith("P "): continue
        t=l.split(); h,*b=map(float,t[1:14]); ph,ok=int(t[14]),int(t[15]); n+=1
        for _ in range(4):
            H=h/4; add=lambda u,a,s:[p+s*r for p,r in zip(u,a)]; a=fl(y); d=fl(add(y,a,H/2)); e=fl(add(y,d,H/2)); g=fl(add(y,e,H)); y=[u+H/6*(i+2*j+2*k_+m) for u,i,j,k_,m in zip(y,a,d,e,g)]; y[6]=max(y[6],1/6)
        for i in range(5):
            big=max(big,b[2*i+1]-b[2*i])
            if not b[2*i]-1e-7<=y[i]<=b[2*i+1]+1e-7: bad.append("step %d, component %d: %.12g not in [%.12g,%.12g]"%(n,i,y[i],b[2*i],b[2*i+1]))
        if not ok: bad.append("step %d: tests not passed"%n)
        w,v,q,p,R,c,c3=y; f=w*w; s=-2*v/w+q/(6*f); P=6*R-p/w; hh=(p/w+(7-2*s)*q)/6
        if ph==0:
            if b[10]<c-1e-7 or b[11]<c3-1e-7: bad.append("step %d: c, c3 of the program below the solution of the equations"%n)
            c,c3=b[10],b[11]; t2=(7-2*s)/6-c*max(0,hh-2)/f; m2=min(m2,t2*w); t1=2-q+P/6+c*min(0,18*R-P*s) if P<=0 else 9; m1=min(m1,t1)
            if t1<=0 or t2<=0: bad.append("step %d: T1 or T2"%n)
        else:
            if not(hh<2 and P>0): bad.append("step %d: phase 1"%n)
        if R<=1.2 and not(p>0 and v>0): bad.append("step %d: T5"%n)
        last=(R,p,hh,ph)
        if len(bad)>5: break
    if not n or not(last[0]>=1.2 and last[1]<0 and last[2]<2 and last[3]==1): bad.append("end: %s"%(last,))
    print("steps %d, largest box width %.1e, minima T1 %.4f T2*w %.4f, end R %.4f p %.4f h-2 %.4f"%(n,big,m1,m2,last[0],last[1],last[2]-2))
    for z in bad[:3]: print("  "+z)
    return not bad and big<1e-6
if __name__=="__main__":
    c=len(sys.argv)>3; g=main(sys.argv[1],sys.argv[2],2.001 if c else 2.); g=(not g) if c else g
    print("RESULT point %s%s"%("control " if c else "","PASSED" if g else "FAILED")); sys.exit(0 if g else 1)
