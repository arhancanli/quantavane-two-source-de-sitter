# Certified lower bounds X_n(N) <= X_n with ball arithmetic (python-flint). N modes of the Laguerre basis; the matrices are rational after a similarity.
# X_n(N) = -2 ( sum of square roots of the eigenvalues of (A-2vv^T)(A+2vv^T) - tr A ). The eigenvalue balls are certified by flint.
from flint import acb, acb_mat, fmpq, ctx
from math import comb, factorial
import sys
ctx.prec=600
def lower(n,N):
    P=[fmpq(factorial(k+n),factorial(k)) for k in range(N)]; R=range(N)
    A=[[fmpq(2*(-1)**(k+l)*(comb(2*n+2,n+1+k-l) if abs(k-l)<=n+1 else 0),2**(n+1))*P[l] for l in R] for k in R]    # D^-1 A D with D = diag(P)^(1/2)
    v=2*fmpq(factorial(n),2**(n+1)); m=[r[:] for r in A]; p=[r[:] for r in A]; m[0][0]-=v; p[0][0]+=v
    ev=acb_mat([[acb(sum((m[i][j]*p[j][k] for j in R),fmpq(0))) for k in R] for i in R]).eig()
    return (-2*(sum((e.sqrt() for e in ev),acb(0))-sum((A[i][i] for i in R),fmpq(0)))).real
ok=True
for n,N,b in ((1,16,'0.16634'),(2,16,'0.08047'),(3,8,'0.05666'),(3,16,'0.05939'),(3,32,'0.059737')):
    x=lower(n,N); t=bool(x>fmpq(int(b[2:]),10**(len(b)-2))); ok&=t; print('n=%d, %2d modes: X_n >= %s  (certified: X_n > %s %s)'%(n,N,x.str(12),b,t)); sys.stdout.flush()
print('control: 16 modes do not certify X_3 > 0.0597:',not bool(lower(3,16)>fmpq(597,10000))); ok&=not bool(lower(3,16)>fmpq(597,10000))
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
