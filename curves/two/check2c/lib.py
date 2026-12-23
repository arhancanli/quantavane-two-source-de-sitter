# Second library, written separately. Indices 0..5 = e1..e6, E=3 (e4), n=5 (e6), e5=4, L=(1,2,5).
from itertools import combinations, permutations
from math import factorial
E=3
def sgn_sort(t):
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    return s,tuple(t)
def add(o,t,v):
    if len(set(t))<len(t): return
    s,u=sgn_sort(t); o[u]=o.get(u,0)+s*v
def form(d):
    o={}
    for k,v in d.items(): add(o,tuple(int(c)-1 for c in k),v)
    return o
def lin(*p):
    o={}
    for c,w in p:
        for k,v in w.items(): o[k]=o.get(k,0)+c*v
    return o
def wedge(a,b):
    o={}
    for k,v in a.items():
        for l,w in b.items(): add(o,k+l,v*w)
    return o
def dot(a,b): return sum((v*b[k] for k,v in a.items() if k in b),0)
def alg(d):   # {'415':x}: [e1,e5]=x e4+...
    f={}
    for k,v in d.items():
        a,b,c=(int(x)-1 for x in k)
        f[a,b,c]=f.get((a,b,c),0)+v; f[a,c,b]=f.get((a,c,b),0)-v
    return f
def d(w,f):   # de^a=-1/2 f^a_bc e^bc, antiderivation
    o={}
    for k,v in w.items():
        for i,a in enumerate(k):
            for (x,b,c),fv in f.items():
                if x==a and b<c: add(o,k[:i]+(b,c)+k[i+1:],-v*fv*(-1)**i)
    return o
def iota(w,a):
    o={}
    for k,v in w.items():
        if a in k:
            i=k.index(a); o[k[:i]+k[i+1:]]=(-v if i%2 else v)
    return o
def ricci(f):  # unimodular, orthonormal
    R=[[0]*6 for _ in range(6)]
    F=list(f.items())
    for (a,b,c),v in F:
        for (a2,b2,c2),w in F:
            if a==a2 and b==b2: R[c][c2]-=v*w/2          # -1/2 f^a_bc f^a_bd
            if a==b2 and b==a2: R[c][c2]-=v*w/2          # -1/2 f^b_ac f^a_bd
            if b==b2 and c==c2: R[a][a2]+=v*w/4
    return R
def jacobi(f):
    m=0
    for x,y,z in combinations(range(6),3):
        for a in range(6):
            s=0
            for (p,q,r) in ((x,y,z),(y,z,x),(z,x,y)):
                s+=sum(f.get((g,p,q),0)*f.get((a,g,r),0) for g in range(6))
            m=max(m,abs(s))
    return m
def eqs(f,H,F2,F4,t4,j6,sg4=1,Lam=1):
    """all ten-dimensional equations of Section 2 of the paper. j6 = 3-form of the D6 sets (dF2 = j6, t6=-|j6|). returns dict of residuals"""
    t6=-sq(dot(j6,j6)); r={}
    H2,A2,A4=dot(H,H),dot(F2,F2),dot(F4,F4)
    r['4L']=t4+t6-A2-A4-4*Lam
    r['dil']=t4+3*t6+2*H2-3*A2-A4
    R=ricci(f); B=(t4+t6+A2+A4)/4
    # projector on D6 directions: 1 - (normals), normals from j6 (decomposable): P_perp_ab = <i_a j, i_b j>/|j|^2
    for a in range(6):
        for b in range(a,6):
            v=R[a][b]-(dot(iota(H,a),iota(H,b))+dot(iota(F2,a),iota(F2,b))+dot(iota(F4,a),iota(F4,b)))/2
            if a==b==E: v-=t4/2
            v-=t6*((1 if a==b else 0)-dot(iota(j6,a),iota(j6,b))/dot(j6,j6))/2
            if a==b: v+=B
            r['Ein%d%d'%(a+1,b+1)]=v
    for k,v in d(H,f).items(): r['dH%s'%(k,)]=v
    for k,v in lin((1,d(F2,f)),(-1,j6)).items(): r['dF2%s'%(k,)]=v
    bi=lin((1,d(F4,f)),(-1,wedge(H,F2)),(-sg4*t4,{(0,1,2,4,5):1}))
    for k,v in bi.items(): r['dF4%s'%(k,)]=v
    for k,v in wedge(H,F4).items(): r['HF4%s'%(k,)]=v
    for p in combinations(range(6),2):
        B_={p:1}; r['Heq%s'%(p,)]=dot(d(B_,f),H)+dot(wedge(B_,F2),F4)
    for p in range(6):
        C={(p,):1}; r['F2eq%d'%p]=dot(d(C,f),F2)-dot(wedge(H,C),F4)
    for p in combinations(range(6),3):
        C={p:1}; r['F4eq%s'%(p,)]=dot(d(C,f),F4)
    return r
sq=lambda x: x**0.5
# --- potential along a path: metric exp(t h) on frame, d=t*dd, H+t dB, F'=e^{tB}(F+t(d-H)C); exact series to order t^2
def act(w,h):   # derivation of the frame change e_a -> e_a - h e_a on a form
    o={}
    for k,v in w.items():
        for i in range(len(k)):
            for b in range(6):
                x=h[k[i]][b]
                if x!=0: add(o,k[:i]+(b,)+k[i+1:],-v*x)
    return o
def actf(f,h):
    o={}
    for (a,b,c),v in f.items():
        for x in range(6):
            if h[x][a]!=0: o[x,b,c]=o.get((x,b,c),0)+h[x][a]*v
            if h[b][x]!=0: o[a,x,c]=o.get((a,x,c),0)-h[b][x]*v
            if h[c][x]!=0: o[a,b,x]=o.get((a,b,x),0)-h[c][x]*v
    return o
def ser(w0,w1,w2,h,A=act):
    """frame-changed w0+t w1+t^2 w2, orders 0,1,2"""
    a=A(w0,h); b=A(a,h)
    return w0, lin((1,w1),(1,a)), lin((1,w2),(1,A(w1,h)),(sq_half,b))
from fractions import Fraction as Fr
sq_half=Fr(1,2)
def nrm(s): return (dot(s[0],s[0]),2*dot(s[0],s[1]),2*dot(s[0],s[2])+dot(s[1],s[1]))
def cross(s):  # f^b_ac f^a_bc series
    def c(p,q): return sum((v*q.get((b,a,c),0) for (a,b,c),v in p.items()),0)
    return (c(s[0],s[0]),2*c(s[0],s[1]),2*c(s[0],s[2])+c(s[1],s[1]))
def mul(p,c,half):  # times exp(c t)
    return (p[0],p[1]+c*p[0],p[2]+c*p[1]+half*c*c*p[0])
def Vser(P,X):
    """P=(f,H,F2,F4,t4,T,n1,n2) n1,n2: 0-based D6 normals besides E (orthonormal frame vectors); X=(dd,h,B,C) -> V,V',V''"""
    f,H,F2,F4,t4,T,j=P; dd,h,B,C=X; half=sq_half
    C1={k:v for k,v in C.items() if len(k)==1}; C3={k:v for k,v in C.items() if len(k)==3}
    g2=d(C1,f); g4=lin((1,d(C3,f)),(-1,wedge(H,C1)))
    H1=d(B,f); F21=g2; F41=lin((1,g4),(1,wedge(B,F2))); F42=wedge(B,g2)
    BB=wedge(B,F2); 
    S=lambda a,b,c: ser(a,b,c,h)
    fs=ser(f,{},{},h,actf); hs=S(H,H1,{}); a2=S(F2,F21,{}); a4=S(F4,F41,F42)
    n=nrm(fs); x=cross(fs); q=nrm(hs)
    ns=[n[i]*half*half*half+x[i]*half*half+q[i]*half*half for i in range(3)]
    tr=sum(h[i][i] for i in range(6))
    p=nrm(a2); r=nrm(a4); rr=[(p[i]+r[i])*half*half for i in range(3)]
    js=nrm(S(j,{},{}))   # |j|=1 at t=0
    s1=js[1]*half; s2=(js[2]-s1*s1)*half
    o=[0,0,0]
    for q_,c in ((ns,2*dd),(rr,4*dd+tr),([-half*t4,0,0],3*dd-tr*half+h[E][E]),([half*T,half*T*s1,half*T*s2],3*dd+tr*half)):
        m=mul(q_,c,half)
        for i in range(3): o[i]+=m[i]
    return o[0],o[1],2*o[2]
def zero(): return [[0]*6 for _ in range(6)]
# --- rank-one class: reduced data -> tensors
def tens(v):
    """v: dict a,al,tau,b1..3,z1..3,c1..3,p1..3,u1..3 (pi=p-iu),q1..3,l1..3,g,w,h ; L=(e2,e3,e6)"""
    g=v.get
    f=alg({'145':g('a'),'415':g('al'),'425':g('b1'),'435':g('b2'),'465':g('b3')})
    H=form({'152':g('z1'),'153':g('z2'),'156':g('z3'),'536':g('c1'),'562':g('c2'),'523':g('c3'),'236':g('h')})
    F2=form({'36':g('u1'),'62':g('u2'),'23':g('u3'),'52':g('l1'),'53':g('l2'),'56':g('l3'),'15':g('w'),'16':g('tau')})
    F4=form({'4136':g('p1'),'4162':g('p2'),'4123':g('p3'),'1452':g('q1'),'1453':g('q2'),'1456':g('q3'),'2346':g('g')})
    j=form({'456':1})
    return f,H,F2,F4,j
def readpt(fn,num):
    v={}
    for l in open(fn):
        if '=' in l:
            k,x=l.strip().split('='); v[k]=num(x)
    return v

def paperpt(num):
    t="""alpha=16.806086159491 nu=-2.779260622162 c=4.396367579008 k=-1.027337516156 q=-1.259084418664 w=0.062366757896 H125=-1.667500980496 H135=-9.126632230674
H156=-2.911582891360 H235=10.283749116566 H256=5.139322075341 F15=-2.283808286405 F25=3.208383203617 F35=-0.003152113277 F16=7.612297329747 F26=10.648043720541
F36=-1.376077160587 F1245=1.713740381342 F1246=-0.414829026187 F1234=0.063636091521 F1346=0.624297352457 F2346=-14.970906100255 t4=489.009098348830 t6=-25.656155980087"""
    v={x.split('=')[0]:num(x.split('=')[1]) for x in t.split()}
    al,nu,c,k,q,w=(v[x] for x in('alpha','nu','c','k','q','w'))
    f=alg({'415':al,'145':nu,'245':c})
    H=form({**{x[1:]:v[x] for x in v if x[0]=='H'},'136':-c*k,'236':nu*k})
    F2=form({**{x[1:]:v[x] for x in v if x[0]=='F' and len(x)==3},'13':-c*q,'23':nu*q})
    F4=form({**{x[1:]:v[x] for x in v if x[0]=='F' and len(x)==5},'1345':nu*w,'2345':c*w})
    return f,H,F2,F4,v['t4'],-v['t6'],form({'456':1})
