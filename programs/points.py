# Reads the output of "boxes points" and compares every printed enclosure with a direct evaluation of the definitions (README.md) with 360 digits (positions with s < 1e-140 are left out).
import sys
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext
getcontext().prec=360
def d(x): return D(x.numerator)/D(x.denominator)
def num(t): return None if 'inf' in t or 'nan' in t else d(Fr(float.fromhex(t)))
cnt=bad=skip=0; worst={}; used={}
for line in sys.stdin:
    w=line.split()
    if not w or w[0] not in 'FfNnG' or len(w[0])!=1: continue
    ty,ch=w[0],int(w[1]); x,y,t,wt=[Fr(float.fromhex(a)) for a in w[2:6]]; k=int(w[6]); pos=d(Fr(float.fromhex(w[7]))); out=int(w[8]); iv=[(num(w[9+2*i]),num(w[10+2*i])) for i in range((len(w)-9)//2)]
    if ch==1: be,ga=d(x),d(y)
    else: be,ga=d(x*y),1/d(y)
    nu=d(t); w0=d(wt); mu=be*nu; n=1/mu; N=n-1; e=1-be; B=be*n
    th=2/((n+1)*be); q=be*be*(1+e*ga); dl=q-be*be; X=2*be-dl*th; la=e*e+dl*(1+th); k1=1-q-la*(n+1)/N; K=k1/(e*be); b=N/(n+1); y0=1-b*la; c=y0*(n*X-N*be*(1+la))/(n+1-n*la)
    Lam=None
    if k==0: s=(-(1-mu)*pos/(2*nu)).exp()
    elif k in(1,2):
        L=pos if k==1 else e*pos/(1-pos)
        if L<=la: skip+=1; continue
        s=(-(N/2)*(L/la).ln()).exp()
    elif k==3: s=nu*(1-pos)/pos
    elif k==4: s=pos
    elif k==5: s=1-pos
    else: s=1-K*pos/(1-pos)
    if s<D('1e-140'): skip+=1; continue
    L=la*(-(2/N)*s.ln()).exp(); f=1-L-X*s+q*s*s
    if L>=1 or f<=0 or (k==2 and L>D('0.0625')) or (k==3 and s>D('0.03125')) or (k<=2 and nu/(nu+s)<D('0.9700000001')): skip+=1; continue
    if out: bad+=1; print('point called outside',line[:90]); continue
    v=1-s; ns=nu+s; root=(1+e*ga).sqrt() if ga>0 else D(1); bh=1/root; sg=1+B*s; g=bh/sg
    S2=lambda p:(g*((n+1)**2*(1-p)-N/sg*p*(n+1-n*p)+2*(n+1)*p*p/f)-(n+3)*p*p/f)/(bh*n)
    SA=lambda p:g*g*(n+1-n*p)**2-p*p/f
    def vert(p): return ((n+1)**2*(1-p)-N/sg*p*(n+1-n*p))/sg/n+((n+1)**2+N/sg*(n+1-2*n*p))/sg/n*p/2-be*0   # R(p)+|R'(p)|p/2
    cp=e*be*0 if ty=='G' else y0-c-w0*k1; ze=1-b*L-c*s-cp*s*s; U=ze/be; ph=(1+mu)/(1+nu)*v; fh=f/be; R=K+v; tr={}
    if ty in 'fnG':
        rf=-2*L+N*X*s-2*N*q*s*s; rz=-2*b*L+N*c*s+2*N*cp*s*s; W=(n+1)*(1-(n-2)*be*s)*ze**2+sg*(rf*ze-f*rz-N*f*ze-2*f)+2*N*n*be*s*f*ze; V=W*mu*mu/(be**3*ns*ns*s)
        if ty=='f': tr={0:V,1:V/(e+L)}
        elif ty=='n': tr={1:W*mu*mu/(be**3*e*R*R)}
        else: tr={0:V/be if ch==1 else V/(be*ga)}
    else:
        p=f/ze
        if ty=='F': tr={0:be*S2(ph)*fh/(e+L),1:be*S2(ph)*fh/(e+L),2:(fh-v*v*q/be)/(e+L),3:(fh-v*v*be)/(e+L),4:be*vert(ph),5:be*S2(p)*U*U,6:be*S2(p)*U*U/(e+L),7:SA(p)*ze*ze,8:SA(p)*ze*ze/(e+L),9:be*U*U*vert(p)}
        else: tr={0:be*S2(ph)*fh/(e*v*R),2:(fh-v*v*q/be)/(e*v*R),3:(fh-v*v*be)/(e*v*R),4:be*vert(ph),5:be*S2(p)*U*U/e/R**2,7:SA(p)*ze*ze/e/R**2,9:be*U*U*vert(p)/R**2}
        if ze<=0: tr={i:tr[i] for i in tr if i<5}
    for i,a in tr.items():
        lo,hi=iv[i]
        if ze>0 and (lo,hi)==(0,0): print('empty enclosure',ty,i,line[:90]); bad+=1; continue
        if (lo,hi)==(0,0): continue
        cnt+=1; key=ty+str(i)+'k'+str(k); used[key]=used.get(key,0)+1; tol=D('1e-40')*(1+abs(a))
        if (lo is not None and lo>a+tol) or (hi is not None and hi<a-tol): bad+=1; print('WRONG',key,float(a),lo and float(lo),hi and float(hi),line[:90]) if bad<15 else 0
        if lo is not None and hi is not None: worst[key]=max(worst.get(key,0),float((hi-lo)/(1+abs(a))))
print('comparisons',cnt,'kinds',len(used),'smallest count',min(used.values()) if used else 0,'points beyond the range',skip,'largest relative width %.2g'%(max(worst.values()) if worst else 0),'wrong',bad)
print('RESULT points','OK' if bad==0 and cnt>0 else 'FAILED'); sys.exit(bad!=0 or cnt==0)
