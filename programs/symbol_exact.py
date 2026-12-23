# Exact check of Lemma 5: the matrices a_4, a_3, a_2, a_1 of the commutator symbol C(E) and the constant term c_0 of tr w(s),
# for the scalar field (4 x 4) and for the electromagnetic field (6 x 6, order E1 E2 E3 B1 B2 B3). Rational arithmetic, no floating point. The entries of a_k are polynomials of total degree 4-k in kappa, tau, upsilon and c_0 is one of
# degree 4 (the coefficient of s^(-k) scales like length^(k-4)). Polynomials of degree <= 4 that agree on {0,1,2,3,4}^3 are equal.
from fractions import Fraction as Q
from itertools import product
import sys
ETA=(1,-1,-1,-1); O=6                                   # O: highest power of s that is kept in the tetrad
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
PAIRS=[(0,1),(0,2),(0,3),(2,3),(3,1),(1,2)]
def laurent(k,t,u):
    """4 pi^2 x coefficients of s^-4,...,s^0 of w(s) = vacuum two-point functions of the fields e_i.d phi and of the field strength along the worldline.
    H_ij = e_i(s)^m e_j(0)^n (-2 eta_mn/z^4 + 8 z_m z_n/z^6), z = gamma(s)-gamma(0); G_ij = e_i(s).e_j(0)"""
    K=[[0,k,0,0],[k,0,t,0],[0,-t,0,u],[0,0,-u,0]]
    P=[[[Q(int(i==j)) for j in range(4)] for i in range(4)]]
    for n in range(1,O+1): P.append([[x/n for x in r] for r in mm(P[-1],K)])   # e(s) = sum P_n s^n e(0)
    z=[[P[n][0][m]/(n+1) for m in range(4)] for n in range(O+1)]              # z(s)/s, components on e(0)
    M=5; ser=range(M)
    q=[sum(ETA[m]*z[i][m]*z[n-i][m] for i in range(n+1) for m in range(4)) for n in ser]   # z^2/s^2
    inv=[Q(1)]
    for n in range(1,M): inv.append(-sum(q[i]*inv[n-i] for i in range(1,n+1)))
    mul=lambda A,B:[sum(A[i]*B[n-i] for i in range(n+1)) for n in ser]
    i2=mul(inv,inv); i3=mul(i2,inv)
    G=[[[P[n][i][j]*ETA[j] for j in range(4)] for i in range(4)] for n in ser]
    ez=[[sum(ETA[m]*P[a][i][m]*z[n-a][m] for a in range(n+1) for m in range(4)) for i in range(4)] for n in ser]  # e_i(s).z/s
    zz=[[ETA[j]*z[n][j] for j in range(4)] for n in ser]                                                            # e_j(0).z/s
    H=[[[sum(-2*G[a][i][j]*i2[n-a] for a in range(n+1))+8*sum(ez[a][i]*zz[b][j]*i3[n-a-b] for a in range(n+1) for b in range(n+1-a))
         for j in range(4)] for i in range(4)] for n in ser]
    g=lambda n,a,b,c,d: sum(G[x][a][b]*H[n-x][c][d] for x in range(n+1))
    F=[[[g(n,b,c,a,d)+g(n,a,d,b,c)-g(n,b,d,a,c)-g(n,a,c,b,d) for c,d in PAIRS] for a,b in PAIRS] for n in ser]
    return H,F
def maxwell(k,t,u,wrong=0):
    """closed form: 2 pi C = (2/3)(P^3 + kappa^2 P) on E and B, mixed by (i kappa tau/3){P,Z}; P = E - iR, R = rotation part, Z = rotation generator about e_2"""
    r=t*t+u*u; T=Q(1,3); R=[[0,t,0],[-t,0,u],[0,-u,0]]; one=[[int(i==j) for j in range(3)] for i in range(3)]
    R2=[[sum(R[i][m]*R[m][j] for m in range(3)) for j in range(3)] for i in range(3)]
    Z=[[0,0,-1],[0,0,0],[1,0,0]]; Y=[[0,u,0],[u,0,t],[0,t,0]]      # Y = RZ + ZR
    def blk(A,X): return [A[i]+X[i] for i in range(3)]+[[-x for x in X[i]]+A[i] for i in range(3)]
    f=lambda c,A: [[Q(c)*x for x in row] for row in A]; z0=f(0,one)
    a2=[[2*R2[i][j]-Q(2,3)*k*k*one[i][j] for j in range(3)] for i in range(3)]
    return blk(f(4,one),z0),blk(f(4,R),z0),blk(a2,f(Q(2+wrong,3)*k*t,Z)),blk(f(-Q(2,3)*(k*k+r),R),f(T*k*t,Y)),Q(33*k**4+32*k*k*t*t+60*(2*k*k+r)*r,90)
def formulas(k,t,u,wrong=0):
    r=t*t+u*u; k2=k*k; T=Q(1,3)
    a4=[[6,0,0,0],[0,2,0,0],[0,0,2,0],[0,0,0,2]]
    a3=[[0,-2*k,0,0],[2*k,0,2*t,0],[0,-2*t,0,2*u],[0,0,-2*u,0]]
    a2=[[0,0,-k*t*T,0],[0,-t*t-4*k2*T,0,t*u],[-k*t*T,0,-r-k2*T,0],[0,t*u,0,-u*u-k2*T]]
    b=t*(r+(2+wrong)*k2)*T; c=u*(r+k2)*T
    a1=[[0,0,0,0],[0,0,-b,0],[0,b,0,-c],[0,0,c,0]]
    return a4,a3,a2,a1,Q(33*k**4+122*k2*t*t+60*k2*u*u+30*r*r,180)     # 4 pi^2 c_0
def main():
    bad=0; caught=0; caughtM=0; n=0
    for k,t,u in product(range(5),repeat=3):
        n+=1
        for w,f in zip(laurent(k,t,u),(formulas(k,t,u),maxwell(k,t,u))):
            bad+=sum(w[p]!=[[Q(x) for x in row] for row in f[p]] for p in range(4))+(sum(w[4][i][i] for i in range(len(w[4])))!=f[4])
        H,F=laurent(k,t,u); caught+=H[3]!=[[Q(x) for x in row] for row in formulas(k,t,u,1)[3]]; caughtM+=F[2]!=maxwell(k,t,u,1)[2]
    print('grid points',n,' mismatches, scalar and electromagnetic field:',bad)
    print('controls: a wrong coefficient in a_1 (scalar) and in a_2 (electromagnetic) is rejected at',caught,caughtM,'points (expected 80 each, those with kappa tau != 0)')
    ok=bad==0 and caught==80 and caughtM==80
    print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
if __name__=='__main__': main()
