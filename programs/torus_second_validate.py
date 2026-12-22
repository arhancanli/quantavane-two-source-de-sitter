"""Validation of torus_second_equations.py on two solutions printed in appendix C of arXiv:2201.04152 (m+_46 1 and m+_55 1): residual of the 5-digit data, then refinement at 60 digits."""
import re,sys
from flint import arb,arb_mat,ctx
ctx.prec=220
from torus_second_equations import equations
txt=open('torus_second_published.txt').read().replace('−','-')
def load(label,nxt):
    t=txt[txt.index('\n'+label+'\n'):]; t=t[:t.index('\n'+nxt)]
    t=re.sub(r'\n(\d+\n)?=== PAGE \d+\n',' ',t).replace('\n',' ')
    I={int(a):tuple(int(x) for x in b) for a,b in re.findall(r'I = (\d+): (\d+)',t)}
    t=re.sub(r'\s*·\s*10-(\d+)',r'e-\1',t)
    X=[]
    for n,i,v in re.findall(r'(T10|F\d|H|f)\s*\[([\d, ]+)\]\s*=\s*(-?[\d.]+(?:e-\d+)?)',t): X.append((n,tuple(int(z) for z in i.split(',')),v.rstrip('.')))
    R4=re.search(r'R4 = (-?[\d.]+)',t).group(1); R6=re.search(r'R6 = (-?[\d.]+)',t).group(1)
    return I,X,R4,R6
def build(I,X,x):
    f,H,F,src={}, {}, {}, []
    from torus_second_equations import perm
    for (n,i,_),v in zip(X,x):
        if n=='T10': src.append((I[i[0]],v))
        elif n=='f': f[i]=v
        else:
            s,k=perm(i); (H if n=='H' else F.setdefault(int(n[1]),{}))[k]=v*s
    return f,H,F,src
ok=[]
def run(label,nxt,th):
    I,X,r4,r6=load(label,nxt); x=[arb(v) for _,_,v in X]; n=len(x)
    ev=lambda x: equations(*build(I,X,x),th)
    E,R4,R=ev(x); keys=sorted(E); m0=max(abs(float(E[k].mid())) for k in keys)
    print(label,'unknowns',n,'equations',len(keys),'| 5-digit data: max residual %.1e'%m0,'R4 %s (printed %s) R6 %s (printed %s)'%(R4.str(6,radius=False),r4,R.str(6,radius=False),r6))
    x0=x[:]
    for it in range(5):
        E,_,_=ev(x); b=arb_mat(len(keys),1,[E[k].mid() for k in keys]); cols=[]
        for j in range(n):
            u=x[:]; u[j]=x[j]+1; v=x[:]; v[j]=x[j]-1; A=ev(u)[0]; B=ev(v)[0]
            cols.append([((A[k]-B[k])/2).mid() for k in keys])
        J=arb_mat([[cols[j][i] for j in range(n)] for i in range(len(keys))]); Jt=J.transpose()
        M=Jt*J
        for j in range(n): M[j,j]=M[j,j]+arb('1e-14')
        M=arb_mat([[M[i,j].mid() for j in range(n)] for i in range(n)]); dx=M.solve(Jt*b)
        x=[(x[j]-dx[j,0]).mid() for j in range(n)]
    E,R4,R=ev(x); ok.append(max(abs(float(E[k].mid())) for k in keys)<1e-40); print('   refined: max residual %.1e'%max(abs(float(E[k].mid())) for k in keys),'largest shift of a variable %.1e'%max(abs(float((a-b).mid())) for a,b in zip(x,x0)),'R4',R4.str(12,radius=False),'R6',R.str(12,radius=False))
if __name__=='__main__':
    run('m+\n461'.replace('\n',' '),'m+ 462','A')
    run('m+ 551','m+ 552','B')
    print('RESULT both published solutions reproduced, residuals below 1e-40 after Newton iteration:',ok==[True,True])
