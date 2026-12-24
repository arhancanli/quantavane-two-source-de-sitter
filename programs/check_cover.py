"""identities used in CLAIM_COVER.md, at random points (floating point), against the independent fourth order tensor of tensors.py (six axes 0..5 = 2,3,4,2',3',4' ; axis i+3 = partner of i).  X = 2x"""
import numpy as np, sys
from tensors import both, ev
from scover import at, lin3, lin1, NE
P_=[0,1,2,3,4,5]; rng=np.random.default_rng(5); w1=w2=w3=w4=0.; par=[3,4,5,0,1,2]
def sym(M): return (M+M.T)/2
# 1. Lemma S: the 3+12 small forms are the form Rem
IN={1:(1,2),2:(0,2),3:(0,1)}; R2=2**-.5
def comps(Y):
    d=np.diag(Y); p=[(d[:3]+d[3:])*R2,(d[:3]-d[3:])*R2,np.array([Y[i,i+3] for i in range(3)])]; sc=[]
    for u in (1,2,3):
        i,j=IN[u]
        for g in (1,-1): sc+=[(Y[i,j]+g*Y[i+3,j+3])*R2,(Y[i,j+3]+g*Y[j,i+3])*R2]
    return p,np.array(sc)
for _ in range(20):
    X=rng.normal(size=4)*.8; Q,dQ=both(X/2); m=rng.normal(size=4); w=rng.normal(size=3); Y=sym(rng.normal(size=(6,6))); W=np.diag(np.r_[w,w]); A=ev(sum(m[r]*dQ[r] for r in range(4)),Y,Y)-ev(Q,Y,(W@Y+Y@W)/2)
    v=at(X); pv=np.r_[m,w]; p,sc=comps(Y); B=(lin1(v)@pv)@sc**2
    for k in range(3): c=lin3(v,k)@pv; q=p[k]; B+=c[0]*q[0]**2+c[1]*q[1]**2+c[2]*q[2]**2+2*(c[3]*q[1]*q[2]+c[4]*q[0]*q[2]+c[5]*q[0]*q[1])
    w1=max(w1,abs(A-B)/(1+abs(A)))
# 2. Theorem G: the identity (E0) and the equations of the plane (2,2') on the face X3 = X4 = 0
for _ in range(20):
    X=np.array([*(np.sort(rng.uniform(.5,3,2))[::-1]),0,0]); Q,dQ=both(X/2); c1,c2=np.cosh(X[:2]); s1,s2=np.sinh(X[:2]); C=c1*c2; p=s1*s2; H=s1*s1+s2*s2; Y=sym(rng.normal(size=(6,6))); G=np.einsum('ijkl,ij->kl',Q,Y); G=sym(G)
    u,v,h=Y[0,0],Y[3,3],Y[0,3]; A=Y[1,1]+Y[2,2]; A1=Y[4,4]+Y[5,5]; z3,z4=Y[1,4],Y[2,5]; dp,dm=(Y[1,5]+Y[2,4])*R2,(Y[1,5]-Y[2,4])*R2; GY=G@Y; D=ev(c1/s1*dQ[0]+c2/s2*dQ[1],Y,Y)
    Gm=2*(s1-s2)**2*(1-1/p); Gp=4+2*H+4*p+2*H/p
    Pos=2*C*((Y[1,1]-Y[2,2])**2+4*Y[1,2]**2+(Y[4,4]-Y[5,5])**2+4*Y[4,5]**2)+Gm*((z3+z4)**2/2+dm**2)+Gp*((z3-z4)**2/2+dp**2)+2*C*c2*(Y[0,1]**2+Y[0,2]**2+Y[3,4]**2+Y[3,5]**2)+2*C*c1*(Y[0,4]**2+Y[0,5]**2+Y[3,1]**2+Y[3,2]**2)
    w2=max(w2,abs(D-2*(GY[0,0]+GY[3,3])-(4*u*v-4*h*h+Pos))/(1+abs(D)))
    al,be=c1*(3+c2*c2)/2,c2*(3+c1*c1)/2; n=lambda a,b:a@b; Y2U,Y2V,Y3U,Y3V=Y[0,1:3],Y[0,4:6],Y[3,1:3],Y[3,4:6]
    w3=max(w3,abs(GY[0,0]-(C*u*u-u*v-u*(c1*A+c2*A1)+(4+H)/2*h*h+al*n(Y2U,Y2U)+be*n(Y2V,Y2V))),abs(GY[3,3]-(C*v*v-u*v-v*(c2*A+c1*A1)+(4+H)/2*h*h+be*n(Y3U,Y3U)+al*n(Y3V,Y3V))))
    G22=C*u-v-(c1*A+c2*A1); w4=max(w4,abs(GY[0,3]-(h*G22+(4+H)/2*h*v+al*n(Y2U,Y3U)+be*n(Y2V,Y3V))),abs(GY[3,0]-(h*(C*v-u-(c2*A+c1*A1))+(4+H)/2*h*u+be*n(Y2U,Y3U)+al*n(Y2V,Y3V))))
print('Lemma S blocks %.1e | (E0) %.1e | diagonal equations %.1e | off-diagonal equations %.1e'%(w1,w2,w3,w4)); c2=1.55; C=3.4
print('Theorem G numbers: %.4f %.4f %.4f (all < 1)'%(4/c2**4+1/(2**.5*c2**2),1/(2**.5*c2**2)+1/C,8/C**2+1/C)); ok=max(w1,w2,w3,w4)<1e-9
print('RESULT check_cover','PASSED' if ok else 'FAILED'); sys.exit(not ok)
