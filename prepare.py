# floating point: from the output of explore.py (signs.json, const.json, lemma_*.json, data_*.npz) to points.json for cert.py and second.py. usage: prepare.py
import sys,json,itertools,numpy as np
import scipy.linalg as sl
from fractions import Fraction as F
D='.'; up,sx,s2,dr,sg7=json.load(open('signs.json')); cs=json.load(open('const.json')); a,b,q1,sgn='24','1',int(cs['q']),cs['sgn']
import ops; from ops import *
ops.UP=up; X=Xtensor(1.0); B=basis_p(up); out=dict(up=up,signs=[up,sx,s2,dr,sg7],a=a,b=b,q=q1,L2V='-3/2',w='1/6',sgn=int(sgn),points={},z={})
s=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1],[1,-1,1,-1,1,-1,1,-1]]); s56=[np.r_[v,v] for v in [np.array([t[i]*t[j] for (i,j) in P]) for t in s]]
import os
for key in ['G2','a','b','c','d','e','f','so7','g','h']:
    fn=D+'/data_%s.npz'%key
    if not os.path.exists(fn): continue
    d=np.load(fn); S=d['S']; z2=3 if key not in 'gh' else 2; use=range(z2); w,U=np.linalg.eigh(S@S.T); ph=(U*np.log(w)/2)@U.T
    sec=np.array([all(abs(p*np.outer(s56[j],s56[j])-p).max()<1e-12 for j in use) for p in B])
    for it in range(4):
        phi=np.einsum('iab,ab->i',B,ph)*sec; S=sl.expm(np.tensordot(phi,B,(0,0))); r=data(X,S,up); g=r['grad']*sec; h=r['H'][np.ix_(sec,sec)]; w,U=np.linalg.eigh(h); m=abs(w)>1e-6*abs(w).max(); st=np.zeros(70); st[sec]=-(U[:,m]*((U.T@g[sec])[m]/w[m])).sum(1)
        S=S@sl.expm(np.tensordot(st,B,(0,0))); w,U=np.linalg.eigh(S@S.T); ph=(U*np.log(w)/2)@U.T; print(key,it,'gradient',np.linalg.norm(g),'step',np.linalg.norm(st))
    phi=np.einsum('iab,ab->i',B,ph)*sec; out['points'][key]=dict(phi=[float(x) for x in phi],z2=z2,gauge=int((~m).sum()),shift=1e-3)
    lm=json.load(open('lemma_%s.json'%key)); pos=[int(l) for l,v in lm.items() if v[0]>.05]; l0=min(pos) if pos else 14; out['points'][key]['N']=l0-1; out['points'][key]['lemma']={l:v[1:] for l,v in lm.items()}
    if key not in 'gh': z=d['z']; out['z'][key]=[float(t) for t in np.r_[z.real,z.imag]]
if not out['points']: sys.exit('prepare: no data_*.npz found, explore.py did not finish; points.json not written')
json.dump(out,open('points.json','w')); print({k:v['N'] for k,v in out['points'].items()})
