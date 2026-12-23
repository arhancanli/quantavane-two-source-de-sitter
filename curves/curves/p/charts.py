"""Exact polynomial charts for the two ends of the three curves (O4/D6, rank one).  All coefficients are fractions; parameter t: a^2=8+t^2 (chart 'low') or a=1/t (chart 'inf').
General gauge: C=C1+iC2, P=P1+iP2 (charges (1,0),(0,1)); two gauge conditions remove two real unknowns.  The 21 equations of ../../one/p/sys21.py in covariant form."""
import sys,numpy as np
from fractions import Fraction as Fr
class Pl(dict):          # {(power of t, sorted variable tuple): Fraction}
    def __add__(s,o):
        o=pl(o); r=Pl(s)
        for k,v in o.items():
            r[k]=r.get(k,0)+v
            if r[k]==0: del r[k]
        return r
    __radd__=__add__
    def __neg__(s): return Pl({k:-v for k,v in s.items()})
    def __sub__(s,o): return s+(-pl(o))
    def __rsub__(s,o): return pl(o)-s
    def __mul__(s,o):
        if isinstance(o,Cx): return NotImplemented
        o=pl(o); r=Pl()
        for (p,a),v in s.items():
            for (q,b),w in o.items():
                k=(p+q,tuple(sorted(a+b))); r[k]=r.get(k,0)+v*w
        return Pl({k:v for k,v in r.items() if v})
    __rmul__=__mul__
def pl(x): return x if isinstance(x,Pl) else (Pl({(0,()):Fr(x)}) if x else Pl())
def V(n,p=0): return Pl({(p,(n,)):Fr(1)})
def t_(p): return Pl({(p,()):Fr(1)})
H=Fr(1,2)
class Cx:
    def __init__(s,r,i=0): s.r,s.i=pl(r),pl(i)
    def __add__(s,o): return Cx(s.r+o.r,s.i+o.i)
    def __sub__(s,o): return Cx(s.r-o.r,s.i-o.i)
    def __mul__(s,o): return Cx(s.r*o.r-s.i*o.i,s.r*o.i+s.i*o.r) if isinstance(o,Cx) else Cx(s.r*o,s.i*o)
    __rmul__=__mul__
    def c(s): return Cx(s.r,-s.i)
    def n2(s): return s.r*s.r+s.i*s.i
RE=lambda x,y:x.r*y.r+x.i*y.i
EN='V+r V+i V-r V-i Vnr Vni C+r C+i M+nr M+ni Cn I Qr Qi Mnn M++r M++i Mtr h star B4'.split()
def eqs(f):
    """f: dict of Pl for tau cn g w h aa ri (a and 1/a) and Cx for C P bn A B p q k m"""
    tau,cn,g,w,h,a,ri=[f[k] for k in 'tau cn g w h aa ri'.split()]; C,P,bn,A,B,p,q,k,m=[f[x] for x in 'C P bn A B p q k m'.split()]
    al=6*ri-a-tau; Y=a*tau+tau*tau; K=H*(k.n2()+m.n2()); PP=H*(p.n2()+q.n2()); BB=H*(A.n2()+B.n2()); t4=4+Y+PP+P.n2()+K+g*g+w*w
    Vp=(al-cn)*A+C*bn-(g+tau)*p-w*k; Vm=(al+cn)*B-C*bn.c()-(g-tau)*q-w*m; Vn=al*bn+H*(C.c()*A-C*B.c())-g*P; Cp=h*C-H*(P.c()*k-P*m); Mn=H*(A*bn.c()+B*bn)-H*(P.c()*p+P*q)-cn*C
    Q=A*B.c()+bn*bn-p*q.c()-P*P+k*m.c(); M=A*B-p*q+k*m-C*C
    # al^2-a^2 written with 1/a: 36 ri^2 -12 - 2*6*tau*ri + ... (a*ri=1 used)
    return [Vp.r,Vp.i,Vm.r,Vm.i,Vn.r,Vn.i,Cp.r,Cp.i,Mn.r,Mn.i, h*cn+w*tau+H*(RE(p,k)-RE(q,m)), H*(RE(A,k)+RE(B,m))-al*w+h*g, Q.r,Q.i, bn.n2()+8+C.n2()-P.n2(), M.r,M.i,
            BB+K-PP+16+2*cn*cn+C.n2()-2*Y, h*h-10-w*w-K, 2*Y-26-g*g-K-cn*cn-C.n2()-12*tau*ri+36*ri*ri, al*g+H*(RE(A,p)+RE(B,q))+RE(bn,P)+h*w-cn*tau+t4]
def norm(E):
    out=[]
    for e in E: m=min(p for p,_ in e); out.append(Pl({(p-m,v):c for (p,v),c in e.items()}))
    return out
def lead(e): return Pl({k:v for k,v in e.items() if k[0]==0})
def nullrows(E):
    """exact constant combinations of the leading rows that vanish identically"""
    L=[lead(e) for e in E]; mons=sorted(set(k for l in L for k in l)); n=len(E); R=[[l.get(m,Fr(0)) for m in mons]+[Fr(int(i==j)) for j in range(n)] for i,l in enumerate(L)]; r=0
    for c in range(len(mons)):
        p=next((i for i in range(r,n) if R[i][c]!=0),None)
        if p is None: continue
        R[r],R[p]=R[p],R[r]; iv=1/R[r][c]
        for i in range(n):
            if i!=r and R[i][c]!=0: f=R[i][c]*iv; R[i]=[x-f*y for x,y in zip(R[i],R[r])]
        r+=1
        if r==n: break
    return [x[len(mons):] for x in R[r:]]
def regularise(E,names,verbose=True):
    E=norm(E); log=[]
    for _ in range(30):
        N=nullrows(E)
        if not N: break
        l=N[0]; j=max((i for i in range(len(E)) if l[i]!=0),key=lambda i:len(E[i])); new=sum((c*e for c,e in zip(l,E) if c),Pl()); m=min(p for p,_ in new); log.append(' + '.join('%s*%s'%(c,names[i]) for i,c in enumerate(l) if c)+' -> /t^%d in place of %s'%(m,names[j])); E[j]=norm([new])[0]
    return E,log
def numeric(E,vs):
    iv={v:i for i,v in enumerate(vs)}; T=[(float(c),i,[iv[x] for x in v],p) for i,e in enumerate(E) for (p,v),c in e.items()]
    def ev(y,t):
        n=len(vs); G=np.zeros(len(E)); J=np.zeros((len(E),n))
        for c,i,v,p in T:
            c=c*t**p
            if len(v)==0: G[i]+=c
            elif len(v)==1: G[i]+=c*y[v[0]]; J[i,v[0]]+=c
            else:
                pr=1.
                for x in v: pr*=y[x]
                G[i]+=c*pr
                for a in range(len(v)):
                    q=c
                    for b in range(len(v)):
                        if b!=a: q*=y[v[b]]
                    J[i,v[a]]+=q
        return G,J
    return ev
ST=lambda x,c:Cx(H*(x[1]+x[0]),H*(x[3]+x[2])) 
def low(ex,gauge='CP'):
    """ex: exponents in t of Dh Sh Dc Sc Dg DA SA DB SB (1,2 for real and imaginary part) Dr Sr C1 C2 s Ds.. ; a^2=8+t^2"""
    v=lambda n: V(n,ex[n]) if n in ex else Pl(); f={}; f['aa'],f['ri']=V('aa'),V('ri'); f['h']=H*(v('Sh')+v('Dh')); f['w']=H*(v('Dh')-v('Sh')); f['cn']=H*(v('Sc')+v('Dc')); f['tau']=H*(v('Sc')-v('Dc')); f['g']=v('Dg')+f['tau']-6*f['ri']+f['aa']
    for A,p in ('Ap','Bq'): f[A]=Cx(H*(v('D'+A+'1')+v('S'+A+'1')),H*(v('D'+A+'2')+v('S'+A+'2'))); f[p]=Cx(H*(v('D'+A+'1')-v('S'+A+'1')),H*(v('D'+A+'2')-v('S'+A+'2')))
    f['bn']=Cx(H*(v('Dr')+v('Sr')),H*(v('Ds')+v('Ss'))); f['P']=Cx(H*(v('Dr')-v('Sr')),H*(v('Ds')-v('Ss')))
    if gauge=='CP': f['bn'].i=v('s'); f['P'].i=Pl()
    f['C']=Cx(v('C1'),v('C2')); f['k']=Cx(v('k1'),v('k2')); f['m']=Cx(v('m1'),v('m2')); return f
def inf(ex,sub={}):
    v=lambda n: sub[n] if n in sub else (V(n,ex[n]) if n in ex else Pl()); f={k:v(k) for k in 'tau cn g w h'.split()}; f['aa'],f['ri']=t_(-1),t_(1)
    for k in 'A B p q k m C P'.split(): f[k]=Cx(v(k+'1'),v(k+'2'))
    f['bn']=Cx(v('r'),v('s')); return f
