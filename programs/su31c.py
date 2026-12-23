# adapted basis of the 21 for SU(3,1)
import numpy as np, itertools
np.set_printoptions(precision=3,suppress=True,linewidth=200)
f=np.load('su31_coef.npz'); I=[tuple(i) for i in f['idx']]; M=dict(zip(I,f['M']))
P=M[(1,1,1,1)]; scale=np.linalg.eigvalsh(P)[-1]; M={k:v/scale for k,v in M.items()}; P=M[(1,1,1,1)]
def mk(d): return tuple(d.get(r,0) for r in range(4))
s2=[M[mk({r:3})] for r in range(4)]; one=M[(0,0,0,0)]
# finite centralizer: use the commuting set: P, one, s2_r, squares of the others
S=[P,one]+s2+[M[mk({r:1,u:1,t:3})] for r,u in itertools.combinations(range(4),2) for t in range(4) if t not in(r,u)]
S+=[M[mk({r:1,u:1})]@M[mk({r:1,u:1})] for r,u in itertools.combinations(range(4),2)]
print('commute',max(abs(a@b-b@a).max() for a in S for b in S)); rng=np.random.default_rng(0); w,B=np.linalg.eigh(sum(rng.normal()*a for a in S))
D=[np.round(np.diag(B.T@a@B),4) for a in S]; lab=['P','1']+['s2_%d'%r for r in range(4)]+['c%dc%ds2_%d'%(r,u,t) for r,u in itertools.combinations(range(4),2) for t in range(4) if t not in(r,u)]+['(c%dc%d)^2'%(r,u) for r,u in itertools.combinations(range(4),2)]
for l,x in zip(lab,D): print('%-10s'%l,' '.join('%5.2f'%v for v in x))
for r,u in ((0,1),(2,3)):
    X=B.T@M[mk({r:1,u:1})]@B; print('c%dc%d'%(r,u),[(i,j,round(X[i,j],3)) for i in range(21) for j in range(i,21) if abs(X[i,j])>1e-6])
X=B.T@M[(2,2,2,2)]@B; print('ssss',[(i,j,round(X[i,j],3)) for i in range(21) for j in range(i,21) if abs(X[i,j])>1e-6])
X=B.T@M[mk({0:2,1:2})]@B; print('s0s1',[(i,j,round(X[i,j],3)) for i in range(21) for j in range(i,21) if abs(X[i,j])>1e-6])
X=B.T@M[mk({0:2,1:2,2:3})]@B; print('s0s1s2_2',[(i,j,round(X[i,j],3)) for i in range(21) for j in range(i,21) if abs(X[i,j])>1e-6])
np.savez('su31_basis.npz',B=B,scale=scale)
