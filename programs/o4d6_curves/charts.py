"""First program, exact part: the 21 equations of the normal form (Section 18 of the paper) in charge components, and polynomial charts for the two ends of the three curves.
All coefficients are fractions.  Parameter t: a^2=8+t^2 (chart 'low') or a=1/t (chart 'inf').  A field with exponent k is t^k times an unknown; the exponents are data that only choose the chart.
Charge components: A=beta_1+i beta_2, B=conj(beta_1-i beta_2), the same with p,q for pi; k=i(kappa_1+i kappa_2), m=conj(i(kappa_1-i kappa_2)); C=c1+i c2, P=p3-i u3, bn=b3+i z3, cn=c3.
Two gauge conditions fix the angle phi and the rotation about e6: C and P real in families 1 and 2, A and B real in family 3."""
import numpy as np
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
# --- the charts of the three families, the vector of all field components, the change from one chart to the other
KEY=[('a',1),('al',1),('b',3),('z',3),('c',3),('h',1),('w',1),('l',3),('tau',1),('u',3),('g',1),('p',3),('q',3)]; IDX={}; _m=0
for _k,_s in KEY: IDX[_k]=_m; _m+=_s
def flux(f):
    """the numbers of the normal form in the order of KEY; beta=b+iz, pi=p-iu, kappa=q+il as in the paper (l3=q3=0)"""
    A,B,p,q,k,m=[f[x] for x in 'ABpqkm']; O=Pl(); hf=lambda x,y,s:Cx(H*(x.r+s*y.r),H*(x.i+s*y.i)); ap,am,pp,pm,kp,km=hf(A,B,1),hf(A,B,-1),hf(p,q,1),hf(p,q,-1),hf(k,m,1),hf(k,m,-1)
    return [f['aa'],6*f['ri']-f['aa']-f['tau'],ap.r,ap.i,f['bn'].r,am.i,-am.r,f['bn'].i,f['C'].r,f['C'].i,f['cn'],f['h'],f['w'],-kp.r,-kp.i,O,f['tau'],-pm.i,pm.r,-f['P'].i,f['g'],pp.r,pp.i,f['P'].r,km.i,-km.r,O]
LOW={1:dict(Dh=2,Sh=-2,Dc=2,Sc=-2,Dg=2,DA1=1,DA2=2,SA1=-3,SA2=-2,DB1=3,DB2=2,SB1=-1,SB2=-2,Dr=2,Sr=-2,C1=3,s=3,k1=3,k2=2,m1=3,m2=2),2:dict(Dh=3,Sh=-3,Dc=2,Sc=-2,Dg=2,DA1=3,DA2=2,SA1=-1,SA2=-2,DB1=1,DB2=2,SB1=-3,SB2=-2,Dr=2,Sr=-2,C1=3,s=3,k1=2,k2=3,m1=2,m2=3),
 3:dict(Dh=3,Sh=-3,Dc=2,Sc=-2,Dg=2,DA1=1,SA1=-3,DB1=1,SB1=-3,DA2=3,DB2=3,Dr=2,Sr=-2,Ds=2,Ss=-2,C1=3,C2=3,k1=2,k2=4,m1=2,m2=4)}
ex_low=lambda fam:LOW[fam]
INF={2:dict(tau=-1,cn=-1,g=-1,w=-1,h=-1,B1=-1,q1=-1,m1=-1,s=1,A1=1,p1=1,k1=1,C1=0,P1=0,r=0,A2=0,B2=0,p2=0,q2=0,k2=0,m2=0),
 3:dict(tau=-1,cn=-1,g=-1,w=-1,h=-1,A1=-1,B1=-1,p1=-1,q1=-1,k1=-1,m1=-1,p2=1,q2=1,k2=1,m2=1,C1=0,C2=0,P1=0,P2=0,r=0,s=0),
 1:dict(T0=0,tau_=1,cn_=1,g_=1,A_=1,p1=-1,k1=0,h_=2,w=2,s=2,m1=2,A2=1,B1=1,B2=1,p2=1,q1=1,q2=1,k2=0,m2=0,C1=0,P1=0,r=0)}
def chart_low(fam):
    ex=LOW[fam]; f=low(ex,'CP' if fam<3 else 'AB')
    if fam==3: f['A'].i=Pl(); f['p'].i=V('DA2',3); f['B'].i=Pl(); f['q'].i=V('DB2',3)     # gauge A2=B2=0
    E=eqs(f)+[V('aa')*V('aa')-8-t_(2),V('aa')*V('ri')-1]; nm=EN+['a2','ari']; E,log=regularise(E,nm); return E,nm,log,list(ex)+['aa','ri'],f
def chart_inf(fam):
    ex=INF[fam]; sub={}
    if fam==1: T0=V('T0'); it=t_(-1); sub=dict(tau=it*T0+V('tau_',1),cn=Fr(-1,2)*it+V('cn_',1),g=Fr(1,2)*it+V('g_',1),A1=-V('p1',-1)+V('A_',1),h=V('p1')*V('k1')+V('h_',2))
    f=inf(dict(ex),sub); E=eqs(f); nm=list(EN)
    if fam==1: E.append(V('T0')*V('T0')+V('T0')-Fr(1,4)); nm.append('T0')
    E,log=regularise(E,nm); return E,nm,log,list(ex),f
CN='Dh Sh Dc Sc Dg DA1 DA2 SA1 SA2 DB1 DB2 SB1 SB2 Dr Sr Ds Ss C1 C2 s k1 k2 m1 m2'.split()
def conv(f,ex,fam):
    """D=H-Ft, S=H+Ft as polynomials in the unknowns of the chart 'inf', times t (so that no negative power is left; t^2=1/10 there, the factor is divided out exactly: 1/t=10 t)"""
    A,B,p,q,P,bn=[f[x] for x in 'A B p q P bn'.split()]; al=6*f['ri']-f['aa']-f['tau']; L=[f['h']+f['w'],f['h']-f['w'],f['cn']-f['tau'],f['cn']+f['tau'],f['g']+al,A.r+p.r,p.i if fam==3 else A.i+p.i,A.r-p.r,A.i-p.i,B.r+q.r,q.i if fam==3 else B.i+q.i,B.r-q.r,B.i-q.i,bn.r+P.r,bn.r-P.r,bn.i+P.i,bn.i-P.i,f['C'].r,f['C'].i,bn.i,f['k'].r,f['k'].i,f['m'].r,f['m'].i]
    out=[]
    for x in L: out.append(Pl({(p_ if p_>=0 else 1,v):(c if p_>=0 else 10*c) for (p_,v),c in x.items()}) if len(set((p_ if p_>=0 else 1,v) for (p_,v) in x))==len(x) else None)
    return [x if x is not None else merge(y) for x,y in zip(out,L)]
def merge(x):
    r=Pl()
    for (p,v),c in x.items(): r=r+Pl({(p if p>=0 else 1,v):(c if p>=0 else 10*c)})
    return r
