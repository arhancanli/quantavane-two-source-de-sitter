"""start vectors (start.json) and the exact table of second derivatives (table.npz, read off two/p/hess.py)"""
import sys,os,json,numpy as np; B=os.environ['QG_WORK']; HERE=B+'curves/p'; sys.dont_write_bytecode=True; sys.path[:0]=[HERE,B+'two/p',B+'three/p']
from chartdefs import *; out={}
ZN='Dh Sh Dc Sc Dg DA1 DA2 SA1 SA2 DB1 DB2 SB1 SB2 Dr Sr C1 s k1 k2 m1 m2'.split()
def phases(x,A,B):   # rotate to A,B real
    pa,pb=np.angle(A),np.angle(B); return pa,pb,np.exp(-1j*(pa+pb)/2),np.exp(-1j*(pa-pb)/2)
def solve0(E,vs,y,t):
    ev=numeric(E,vs)
    for tt in (t,t,t,t/4,0.,0.):
        for _ in range(8): G,J=ev(y,tt); y=y-np.linalg.solve(J,G)
    return y,abs(ev(y,0.)[0]).max(),np.linalg.svd(ev(y,0.)[1])[1][-2:]
for fam in (1,2,3):
    z=dict(zip(ZN,np.load(HERE+'/low_%d.npy'%fam)[2])); t=10**-1.5; E,nm,log,vs,f=chart_low(fam); ex=LOW[fam]
    if fam==3:
        c={n:complex(z[n+'1'],z[n+'2']) for n in ('DA','SA','DB','SB','k','m')}; pa,pb,ra,rb=phases(z,(c['DA']+c['SA'])/2,(c['DB']+c['SB'])/2); qa,qb=np.exp(-1j*pa),np.exp(-1j*pb)
        for n,ph in (('DA',qa),('SA',qa),('DB',qb),('SB',qb),('k',qa),('m',qb)): w=c[n]*ph; z[n+'1'],z[n+'2']=w.real,w.imag
        z['DA2']=(z['DA2']-z['SA2'])/2; z['DB2']=(z['DB2']-z['SB2'])/2; bn=((z['Dr']+z['Sr'])/2+1j*z['s'])*rb; P=(z['Dr']-z['Sr'])/2*rb; z.update(Dr=(bn+P).real,Ds=(bn+P).imag,Sr=(bn-P).real,Ss=(bn-P).imag); C=z['C1']*ra; z.update(C1=C.real,C2=C.imag)
    y=np.array([z[n]*t**-ex[n] for n in ex]+[np.sqrt(8+t*t),1/np.sqrt(8+t*t)]); y,r,s=solve0(E,vs,y,t); print('low',fam,'residual at 0: %.1e'%r,'sv',s,'moved to',dict(zip(vs,y.round(3).tolist()))); L=dict(zip(vs,y.tolist()))
    x=dict(zip(['C1' if n=='C' else 'P1' if n=='P' else n for n in 'tau cn C g w h P r s A1 A2 B1 B2 p1 p2 q1 q2 k1 k2 m1 m2'.split()],np.load(HERE+'/high_%d.npy'%fam)[0 if fam==1 else 1])); a=1e2 if fam==1 else 1e3; t=1/a; ex=INF[fam]
    if fam==1: T0=(2**.5-1)/2; x.update(T0=T0,tau_=x['tau']-a*T0,cn_=x['cn']+a/2,g_=x['g']-a/2,A_=x['A1']+x['p1'],h_=x['h']-x['p1']*x['k1']/a)
    if fam==3:
        c={n:complex(x[n+'1'],x[n+'2']) for n in 'ABpqkm'}; pa,pb,ra,rb=phases(x,c['A'],c['B'])
        for n in 'Apk': w=c[n]*np.exp(-1j*pa); x[n+'1'],x[n+'2']=w.real,w.imag
        for n in 'Bqm': w=c[n]*np.exp(-1j*pb); x[n+'1'],x[n+'2']=w.real,w.imag
        for n,ph in (('P',rb),('C',ra)): w=x[n+'1']*ph; x[n+'1'],x[n+'2']=w.real,w.imag
        w=complex(x['r'],x['s'])*rb; x['r'],x['s']=w.real,w.imag
    E,nm,log,vi,f=chart_inf(fam); y=np.array([x[n]*t**-ex[n] for n in vi]); y,r,s=solve0(E,vi,y,t); print('inf',fam,'residual at 0: %.1e'%r,'sv',s,dict(zip(vi,y.round(4).tolist()))); out[fam]=dict(low=L,inf=dict(zip(vi,y.tolist())))
json.dump(out,open(HERE+'/start.json','w'))
if len(sys.argv)>1:
    os.chdir(B+'two/p'); import hess, functools; _f=hess.fields('right'); hess.fields=lambda c3='right': _f; m=sum(s for _,s in KEY)
    def td(y,t4,T): return {**{k:(y[IDX[k]:IDX[k]+s] if s==3 else y[IDX[k]]) for k,s in KEY},'t4':t4,'T':T}
    hh=lambda y,t4=0.,T=0.: hess.hess(td(y,t4,T)); I=np.eye(m); nm=hh(I[0])[3]; W=np.zeros((33,33,m,m))
    # X and A1 (first-order amplitudes) are linear in the fluxes: read them off hess.hess itself; only the Ricci part (f*f) and the term B^dC (f*F4) need pairs
    import inspect; src=inspect.getsource(hess.hess); old="    return V,g,M,[l[0] for l in L]"; assert src.count(old)==1; ns=dict(hess.__dict__); exec(src.replace("def hess(","def hx(").replace(old,"    return X,A1"),ns); XA=[ns['hx'](td(e,0.,0.)) for e in I]
    lin2=lambda i,j: 2*(XA[i][0]@XA[j][0].T+XA[j][0]@XA[i][0].T)-(XA[i][1]@XA[j][1].T+XA[j][1]@XA[i][1].T); H1=[hh(e)[2] for e in I]; gf=set(range(0,5)); g4={IDX['g'],*range(IDX['p'],IDX['p']+3),*range(IDX['q'],IDX['q']+3)}
    for i in range(m):
        W[:,:,i,i]=H1[i]
        for j in range(i):
            pair=(i in gf and j in gf) or (i in g4 and j in gf); W[:,:,i,j]=W[:,:,j,i]=(hh(I[i]+I[j])[2]-H1[i]-H1[j])/2 if pair else lin2(i,j)
    z=np.zeros(m); R=[np.round(16*x)/16 for x in (W,hh(z,0.,1.)[2],hh(z,1.,0.)[2])]; print('table: rounding to multiples of 1/16 changes by %.1e; multiples of 1/8: %s'%(max(abs(x-y).max() for x,y in zip((W,hh(z,0.,1.)[2],hh(z,1.,0.)[2]),R)),all((8*x==np.round(8*x)).all() for x in R)))
    mask=np.zeros(m); 
    for k,s in KEY:
        if k in('p','u','q','l','tau','g','w'): mask[IDX[k]:IDX[k]+s]=1
    rg=np.random.default_rng(2); y=rg.normal(size=m); t4,T=rg.normal(size=2); print('table against hess.py at a random point: %.1e'%abs(np.einsum('ijkl,k,l->ij',R[0],y,y)+R[1]*T+R[2]*t4-hh(y,t4,T)[2]).max())
    np.savez_compressed(HERE+'/table.npz',W=R[0],aT=R[1],at=R[2],KK=np.array([hess.KIN(x) for x in nm]),mask=mask,names=np.array(nm))
