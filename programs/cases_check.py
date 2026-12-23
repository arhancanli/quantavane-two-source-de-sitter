# exact check (integers) of the parametrizations used in Case B of the proof of Theorem 1: 4-cycle and complete graph satisfy (T), both forms of (3) and (4) for m = 1 up to the norms.
import numpy as np, itertools
rng=np.random.default_rng(3); ok=[]; cj=np.conj
def prod3(S):   # sigma_mn sigma*_mk - sigma_m'n sigma*_m'k
    return max(abs(S[m,n]*cj(S[m,k])-S[q,n]*cj(S[q,k])) for m,q,n,k in itertools.permutations(range(4)))
def sum3(S): return max(abs(S[n,k]*cj(S[k,n])+S[n,k]*cj(S[m,n])+S[m,k]*cj(S[k,n])) for m,n,k in itertools.permutations(range(4),3))
for _ in range(20):
    g=lambda: complex(*rng.integers(-9,10,2)); a=int(rng.integers(2,7)); A,B,C,D=g(),g(),g(),g(); S=np.zeros((4,4),complex)
    S[1,0],S[2,0],S[3,0]=-(1+a)*A,a*A,A; S[0,1],S[2,1],S[3,1]=-(1+a)*B,B,a*B; S[0,2],S[1,2],S[3,2]=a*C,C,-(1+a)*C; S[0,3],S[1,3],S[2,3]=D,a*D,-(1+a)*D
    p=np.array([0,1j*B,1j*C,1j*D]); d=max(abs(S[n,k]*cj(p[n])+p[k]*cj(S[k,n])) for n,k in itertools.permutations((1,2,3),2))
    # (4), m=1: -(p_1r sigma_nl + p_1l sigma_nr) must be the same multiple (-i C D.. pattern): lhs_n = t_n, ratio t_n * sigma_1n = const for equal moduli
    ok+=[abs(S.sum(0)).max()==0,prod3(S)==0,sum3(S)==0,d==0]
    t=[-(p[r]*S[n,l]+p[l]*S[n,r]) for n,r,l in ((1,2,3),(2,1,3),(3,1,2))]; f=[1j*x for x in (-(1+a)*C*D,a*B*D,B*C)]; ok.append(max(abs(x-y) for x,y in zip(t,f))==0)
    x1,x2,x3,x4=g(),g(),g(),g(); S=np.zeros((4,4),complex); S[1,0],S[2,0]=x1,-x1; S[0,1],S[3,1]=x2,-x2; S[0,2],S[3,2]=x3,-x3; S[1,3],S[2,3]=x4,-x4
    ok+=[abs(S.sum(0)).max()==0,prod3(S)==0,sum3(S)==0]
print('checks',len(ok),'RESULT','ALL PASSED' if all(ok) else 'FAILED', '' if all(ok) else [i%8 for i,o in enumerate(ok) if not o][:12])
