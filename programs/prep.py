# Non-rigorous preparation for orbit.cpp: writes tables.txt (exact integers) and bases.txt (floating point centres and bases,
# everything about them is verified afterwards in interval arithmetic by orbit.cpp).
import numpy as np
from math import comb
P={}
for ln in open('betas.txt'):
    if ln[0]=='#': continue
    n,k,a,b,c,d,co=ln.split(); P.setdefault(n,[]).append((int(k),int(a),(int(b),int(c),int(d)),int(co)))
EQ=['us','v1','v2','v3']; T=[{},{}]        # chart 0: p=1/(lambda-1); chart 1: s=lambda-1, w=s*v
for i,n in enumerate(EQ):
    top=5 if n=='us' else 6
    for k,a,e,co in P[n]:
        for j in range(a+1):
            for ch,o in ((0,top-a+j),(1,j-sum(e))):
                q=(i,e,k,o); T[ch][q]=T[ch].get(q,0)+co*comb(a,j)
assert sum(map(len,P.values()))==3143
with open('tables.txt','w') as f:
    for ch in (0,1):
        for (i,e,k,o),c in sorted(T[ch].items()):
            if c:
                assert o>=0 and abs(c)<2**53
                f.write('%d %d %d %d %d %d %d %d\n'%(ch,i,*e,k,o,c))
def field0(x,p=0.0):
    u=x[0]; N=[0.]*4
    for (i,e,k,o),c in T[0].items(): 
        if p or o==0: N[i]+=c*p**o*u**k*x[1]**e[0]*x[2]**e[1]*x[3]**e[2]
    q=224*(3+2*p)**3*(1+u)**2*u**4*(27-3*u*(8*p-3)-2*u*u*(3+2*p)**2)
    return np.array([-u*N[0]/q,N[1]/q,2*N[2]/q,2*N[3]/q])
def jac(f,x):
    J=np.zeros((4,4))
    for j in range(4):
        h=1e-6*max(abs(x[j]),1e-14); a=x.copy();b=x.copy();a[j]+=h;b[j]-=h; J[:,j]=(f(a)-f(b))/(2*h)
    return J
def newton(f,x):
    for _ in range(12): x=x-np.linalg.solve(jac(f,x),f(x))
    return x
def basis(J,sc):
    D=np.diag(sc); K=np.linalg.inv(D)@J@D; w,V=np.linalg.eig(K); o=sorted(range(4),key=lambda i:(-w[i].real,w[i].imag)); cols=[];i=0
    while i<4:
        v=V[:,o[i]]
        if abs(w[o[i]].imag)>1e-9: 
            v=v*np.exp(-0.5j*np.angle((v*v).sum())); m=max(np.linalg.norm(v.real),np.linalg.norm(v.imag)); cols+= [v.real/m,v.imag/m]; i+=2
        else: v=v.real; cols.append(v/np.linalg.norm(v)); i+=1
    return w[o],D@np.array(cols).T
import limit2
def fq(x): return -np.array(limit2.field(0.0,list(x),True)[0])
out=[]
for name,x,f in (('A',[21.60,-17.22,-11.43,1.855],field0),('B',[440.4,-13566,-2.467,2.967],field0),('Q',[0.0021255344553481,2.784647410576568e-12,2.308064879846656e-5,0.04940443285325561],fq)):
    x=newton(f,np.array(x,float)); w,S=basis(jac(f,x),np.abs(x)); print(name,x,'rates in t=-ln(lambda-1):',np.round(w,5)); print('  column norms relative',np.linalg.cond(S/np.abs(x)[:,None]))
    out.append(' '.join(repr(float(a)) for a in x)+' '+' '.join(repr(float(a)) for a in S.flatten()))
open('bases.txt','w').write('\n'.join(out)+'\n')
assert len([1 for l in open('tables.txt')])==2544
print('RESULT ALL CHECKS PASSED')
