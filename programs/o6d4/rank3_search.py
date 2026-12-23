"""Rank three, floating point (decides nothing).  python3 rank3_search.py starts seed signT signL
Compiles and runs rank3_search.cpp, then puts every zero into program A: brackets and fields from matrix_form.py, F2 from the linear equation of the B-field; the largest residual of all equations is printed.
signT = 1, signL = 1 is the case of the theorem that is missing; signT = -1, signL = 1 and signT = 1, signL = -1 are controls in which zeros exist."""
import os,subprocess,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from matrix_form import *; import numpy as np; from search import B as BUILD
os.makedirs(BUILD,exist_ok=True); exe=BUILD+'/rank3_search'; subprocess.run([os.environ.get('CXX','clang++'),'-O3','-std=c++17','-o',exe,HERE+'/rank3_search.cpp'],check=True); out=BUILD+'/zeros.txt'
ns,seed,sT,sL=sys.argv[1:5]; print(subprocess.run([exe,ns,seed,sT,sL,out],capture_output=True,text=True).stdout.strip()); worst=0.; Z=[list(map(float,l.split())) for l in open(out)]
for v in Z:
    q=v[:3]; l=v[3:9]; Bm=[[l[0],l[1],l[3]],[0.,l[2],l[4]],[0.,0.,l[5]]]; sg,t,d,lam,T,L=v[9],v[10],v[11:14],v[14],v[15],v[16]; D=l[0]*l[2]*l[5]; F0=sg*abs(D); o=[[0.]*3 for _ in r3]; Q=[[q[i]*(i==j) for j in r3] for i in r3]; P=mm(tp(Bm),Bm)
    av=[(lam-q[(i+1)%3]*q[(i+2)%3])*d[i]/abs(D) for i in r3]; G=[[sum(eps(i,j,k)*av[k] for k in r3)/q[j] for j in r3] for i in r3]; chi=lc((D*D,mm(G,inv3(P)))); src=sources(t,T,d)
    def eH(phi): f,H,Fs,_,_=fields(Bm,Q,phi,chi,0.,F0,t); r=EA.residuals(6,4,f,L,H,Fs,src,.5); return r,np.array([r[('eH',i,j)] for i in range(1,7) for j in range(i+1,7)],float)
    c0=eH(o)[1]; A=np.array([eH([[float((i,j)==divmod(k,3)) for j in r3] for i in r3])[1]-c0 for k in range(9)]).T; phi=np.linalg.lstsq(A,-c0,rcond=None)[0].reshape(3,3).tolist(); r,_=eH(phi); size=max(abs(t),abs(T),F0*F0,1.)
    b3=abs(abs(r.pop(('BI',4,5,6)))-abs(t)); y=[r.pop(('BI',1,2,3,5,6),0.),-r.pop(('BI',1,2,3,4,6),0.),r.pop(('BI',1,2,3,4,5),0.)]; b5=min(max(abs(y[i]-s_*T*d[i]) for i in r3) for s_ in (-1,1)); worst=max(worst,b3/size,b5/size,max(abs(x) for x in r.values())/size)
print('RESULT starts',ns,'zeros',len(Z),'largest relative residual of program A at the zeros below 1e-6:',worst<1e-6 and (len(Z)>0 or (sT,sL)==('1','1')))
