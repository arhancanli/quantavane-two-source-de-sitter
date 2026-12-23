# V(e^{x.t} Y) on the 21 for SU(3,1): coefficients in the monomials {1,c,s,s^2,cs} of each x_r (exact Fourier interpolation, 5^4 nodes)
import sys; sys.path.insert(0,'.'); from su31 import *; import itertools
f=np.load('su31.npz'); ts=f['ts']; R=f['R'].reshape(21,27,27); n=5; th=[np.pi*j/n for j in range(n)]
Es=[[np.eye(27)+1j*np.sin(a)*t+(np.cos(a)-1)*(t@t) for a in th] for t in ts]; F=np.zeros((5,)*4+(21,21),complex); Pr=Pi.T
E01=[[Es[0][a]@Es[1][b] for b in range(5)] for a in range(5)]; E23=[[Es[2][a]@Es[3][b] for b in range(5)] for a in range(5)]
for a,b,c,d_ in itertools.product(range(5),repeat=4):
    if (a,b,c,d_)>tuple((-q)%5 for q in (a,b,c,d_)): continue     # conjugate node
    E=E01[a][b]@E23[c][d_]; z=(E@R@E.T).reshape(21,729); q=z@Pr; M=z@z.T-3*q@q.T; F[a,b,c,d_]=M; F[-a%5,-b%5,-c%5,-d_%5]=M.conj()
print('nodes done %.2f'%(time.time()-t0)); G=np.fft.fftn(F,axes=(0,1,2,3))/625       # mode index n -> n mod 5 : e^{i n phi}, phi=2 theta
C=np.zeros((5,5)); # rows: monomial 1,c,s,s2,cs ; columns modes 0,1,2,-2,-1
C[0,[0,2,3]]=1; C[1,[1,4]]=1; C[2,1]=1; C[2,4]=-1; C[3,[2,3]]=2; C[4,2]=2; C[4,3]=-2
G=np.einsum('ai,bj,ck,dl,ijklmn->abcdmn',C,C,C,C,G,optimize=True); nm=['1','c','s','s2','cs']; big=np.abs(G).max(); out=[]
for i in itertools.product(range(5),repeat=4):
    M=G[i]; 
    if np.abs(M).max()>1e-10*big: out.append((i,M.real)); 
print('imag part %.1e, number of monomials %d'%(np.abs(G.imag).max(),len(out)))
grp={}
for i,M in out: key=''.join(sorted(str(q) for q in i)); w=np.linalg.eigvalsh(M)/big; grp.setdefault(key,[]).append((i,(w>1e-9).sum(),(w<-1e-9).sum()))
for k_,v in sorted(grp.items()): print([nm[int(c)] for c in k_],'count',len(v),'(pos,neg) eigenvalues',sorted(set((int(a),int(b)) for _,a,b in v)))
np.savez('su31_coef.npz',idx=np.array([i for i,_ in out]),M=np.array([M for _,M in out])); print('sum at x=0 %.1e'%np.abs(sum(M for i,M in out if all(q in(0,1) for q in i))).max(),'%.2f'%(time.time()-t0))
