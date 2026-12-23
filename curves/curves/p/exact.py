"""EXACT: the linear span over Q of ALL ten-dimensional equations (Section 2 of the paper; forms code of the second library, lib.py) on the rank-one ansatz = the span of the 21 reduced equations used in program A (charts.eqs), modulo a*(1/a)=1.
Variables: a, 1/a, tau and the other 22 flux components (general gauge).  al=6/a-a-tau, T=a tau, t4=4+T+|F2|^2+|F4|^2 inserted (these are the '4L', trace and dF2 equations)."""
import sys,os,time; HERE=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True; sys.path[:0]=[HERE,HERE+'/../../two/check2c']
import certB as b, charts as ch, lib
from fractions import Fraction as Fr
X=b.X; names=b.UN; h=Fr(1,2); t0=time.process_time()
def reduced():
    v={n:ch.V(n) for n in names}; C=ch.Cx; f=dict(tau=v['tau'],cn=v['cn'],g=v['g'],w=v['w'],h=v['h'],aa=v['a'],ri=v['ri'],C=C(v['c1'],v['c2']),bn=C(v['b3'],v['z3']),P=C(v['p3'],-v['u3']))
    f['A']=C(v['b1']-v['z2'],v['b2']+v['z1']); f['B']=C(v['b1']+v['z2'],v['b2']-v['z1'])        # beta_+, conj beta_-
    f['p']=C(v['p1']+v['u2'],v['p2']-v['u1']); f['q']=C(v['p1']-v['u2'],v['p2']+v['u1']); f['k']=C(-v['l1']-v['q2'],v['q1']-v['l2']); f['m']=C(-v['l1']+v['q2'],-v['q1']-v['l2'])
    ix={n:i for i,n in enumerate(names)}; out=[]
    for e in ch.eqs(f):
        o={}
        for (p,vs),c in e.items():
            m=[0]*len(names)
            for x in vs: m[ix[x]]+=1
            k=min(m[0],m[1]); m[0]-=k; m[1]-=k; o[tuple(m)]=o.get(tuple(m),0)+c
        out.append({k:c for k,c in o.items() if c})
    return out
red=reduced(); 
for sg4,sT,tag in ((1,1,''),(-1,1,'control: O4 orientation reversed'),(1,-1,'control: sign of t6 reversed')):
    al=6*X['ri']-X['a']-X['tau']; T=X['a']*X['tau']; ten,_=b.tendim(X,al,T,sg4,sT); kinds=len(ten); ten=[b.reduce_ari(b.R(p)) for p in ten]; nz=[p for p in ten if p]; r1,r2,r12=len(b.basis(nz)),len(b.basis(red)),len(b.basis(nz+red)); print('RESULT EXACT %s: ten-dimensional polynomials %d (not identically zero %d), dim span(10d)=%d, dim span(21 reduced)=%d, dim of the sum=%d -> equal: %s'%(tag,kinds,len(nz),r1,r2,r12,r1==r2==r12))
f,H,F2,F4=b.tensors(X,al); print('Jacobi identity of the algebra (exact):',all(not b.R(sum((f.get((g_,p,q),0)*f.get((a_,g_,r),0) for g_ in range(6) for p,q,r in ((x,y,z),(y,z,x),(z,x,y))),0)) for x in range(6) for y in range(6) for z in range(6) for a_ in range(6)),'unimodular:',all(not b.R(sum((f.get((a_,a_,c),0) for a_ in range(6)),0)) for c in range(6)))
groups=dict(dH=lib.d(H,f),HF4=lib.wedge(H,F4),dF2=lib.d(F2,f)); print('groups:',{k:(len(v),sum(1 for x in v.values() if b.R(x))) for k,v in groups.items()},'cpu %.1f'%(time.process_time()-t0))
