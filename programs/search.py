"""Floating-point choice of the parameters that intervals.py checks. Proves nothing."""
import numpy as np
from static_mode import hole,theta_end
def critical_eps(n,l,A,d,h=.08,lo=-.3,hi=.3,passes=9,k=9):
    """eps for which the static solution of U - eps k^2 is regular at both horizons (lowest state). eps < 0: unstable, eps > 0: stable"""
    A,d=np.asarray(A,float),np.asarray(d,float); a=np.full(len(A),lo); b=np.full(len(A),hi); g=np.linspace(0,1,k); r=np.arange(len(A))
    for _ in range(passes):
        X=a[:,None]+(b-a)[:,None]*g; th=theta_end(n,l,A[:,None],d[:,None],eps=X,h=h)[0].reshape(len(A),k)
        j=np.clip((th<=0).sum(1)-1,0,k-2); a,b=X[r,j],X[r,j+1]
    return (a+b)/2
def table(n,l,A,d,eps,lo,hi,side,M=6000,h=.04):
    """nodes Y (0 first, M+1 in all) and g = -d log(u)/dy of that solution, by cubic interpolation in log y; Y ends at .995 lo for
    side 'u' (lo, hi: brackets of y_c over the box) and at 1.005 hi for side 's'; beyond .97 of y_c g is continued as a parabola"""
    Y,g,yc,th=theta_end(n,l,A,d,eps=eps,h=h,path=True); J=len(yc); lim=.97*np.minimum(yc,lo); end=lo*.995 if side=='u' else hi*1.005
    out=np.zeros((J,M+1)); gg=np.zeros((J,M+1)); me=M//20
    for j in range(J):
        i=int((Y[j]<lim[j]).sum()); t=np.log(Y[j][:i]); G=g[j][:i]; q=np.linspace(0,i-1,M-me); k=np.clip(q.astype(int)-1,0,i-4); x=q-k
        w=[-(x-1)*(x-2)*(x-3)/6,x*(x-2)*(x-3)/2,-x*(x-1)*(x-3)/2,x*(x-1)*(x-2)/6]
        ya=np.exp(sum(w[r]*t[k+r] for r in range(4))); ga=sum(w[r]*G[k+r] for r in range(4))
        sel=(Y[j][:i]>.75*lim[j])[:i]; c=np.polyfit(Y[j][:i][sel]-ya[-1],G[sel],3); xe=np.linspace(ya[-1],end[j],me+1)[1:]; ge=np.polyval(c,xe-ya[-1])+ga[-1]-c[-1]
        out[j]=np.concatenate([[0.],ya,xe]); gg[j]=np.concatenate([[ga[0]],ga,ge])
    return out,gg
