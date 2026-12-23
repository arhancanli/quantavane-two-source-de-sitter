# The numbers X_n of Theorem 2: X_n = -(8/pi) int_0^oo log( -4 Re m/|1-m|^2 ) ds, m = chi'(0)/chi(0), chi'' = (1 + i x^n/s) chi decaying.
# Floating point. (A) the formula, with the Riccati equation of chi'/chi and two step sizes; (B) direct diagonalisation in a Laguerre basis.
import numpy as np, math, sys
from numpy.polynomial.legendre import leggauss
def weyl(s,n,N):
    """m(s) for the decaying solution: Riccati equation u' = 1 + i x^n/s - u^2, Runge-Kutta from large x to 0, one step length for each s"""
    c=1j/s; X=np.full(s.shape,1e-9)
    for _ in range(420): X=np.where((np.sqrt(1+c*X**n)*X).real<17,X*1.06,X)
    d=X/N; q=1+c*X**n; u=-np.sqrt(q)-n*c*X**(n-1)/(4*q); f=lambda x,u: 1+c*x**n-u*u
    for j in range(N):
        x=X-j*d; h=X-(j+.5)*d; e=np.maximum(X-(j+1)*d,0)
        a=f(x,u); b=f(h,u-d/2*a); g=f(h,u-d/2*b); u=u-d/6*(a+2*b+2*g+f(e,u-d*g))
    return u
def nodes(a,b,panels,k=12):
    x,w=leggauss(k); e=np.linspace(a,b,panels+1); h=np.diff(e)/2; c=(e[1:]+e[:-1])/2
    return (c[:,None]+h[:,None]*x).ravel(),(h[:,None]*w).ravel()
T,WT=nodes(-22,9,20); S=np.exp(T)
def formula(m,n):
    """integral over s = e^t; for s > e^9 the leading term |2F| = n!/(2^(n+2) s) is integrated exactly"""
    v=-8/np.pi*np.sum(WT*S*np.log(-4*m.real/np.abs(1-m)**2)); return v+8/np.pi*(math.factorial(n)/2**(n+2))**2*np.exp(-9.)
def modes(n,N):
    """X_n(N) <= X_n from N modes: ground state energy of a quadratic Hamiltonian, Laguerre basis"""
    P=[math.factorial(k+n)/math.factorial(k) for k in range(N)]
    A=np.array([[2*(-1)**(k+l)*(math.comb(2*n+2,n+1+k-l) if abs(k-l)<=n+1 else 0)/2**(n+1)*math.sqrt(P[k]*P[l]) for l in range(N)] for k in range(N)])
    V=np.zeros((N,N)); V[0,0]=2*math.factorial(n)/2**(n+1); L=np.linalg.cholesky(A+V)
    return -2*(np.sqrt(np.linalg.eigvalsh(L.T@(A-V)@L)).sum()-np.trace(A))
if __name__=='__main__':
    ok=True; X={}
    X[0]=formula(-np.sqrt(1+1j/S),0)
    for n in (1,2,3):
        a,b=weyl(S,n,200),weyl(S,n,400); m=b+(b-a)/15; X[n]=formula(m,n); step=abs(formula(b,n)-X[n]); ok&=step<2e-7
        lows=[modes(n,N) for N in (4,8,12)]; ok&=lows[0]<lows[1]<lows[2]<X[n] and X[n]-lows[2]<.02*X[n]
        print('n=%d  X_n = %.8f  (change by the last step refinement %.0e);  4, 8, 12 modes: %.6f %.6f %.6f'%(n,X[n],step,*lows))
    print('n=0  X_0 = %.7f'%X[0])
    print('test: X_1 - 1/6 = %.1e (1/6 is the known value for the square of the field)'%(X[1]-1/6)); ok&=abs(X[1]-1/6)<1e-7
    print('X_3 / 0.0236 = %.3f,  X_3 / 0.0593338 = %.4f,  (27/128) / X_3 = %.3f'%(X[3]/.0236,X[3]/.0593338,27/128/X[3]))
    bad=formula(np.conj(weyl(S,3,200))*0-1-1j/S,3); print('control: a wrong m gives %.6f'%bad); ok&=abs(bad-X[3])>1e-3
    print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
