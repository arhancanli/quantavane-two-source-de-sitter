"""the charts of the three families, the flux vector of the 33-field table, the change of charts"""
from charts import *
KEY=[('a',1),('al',1),('b',3),('z',3),('c',3),('h',1),('w',1),('l',3),('tau',1),('u',3),('g',1),('p',3),('q',3)]; IDX={}; _m=0
for _k,_s in KEY: IDX[_k]=_m; _m+=_s
def flux(f):
    """23 components in the conventions of two/p/hess.py; beta=b+iz, pi=p-iu, kappa=q+il"""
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
