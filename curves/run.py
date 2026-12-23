"""Interval-arithmetic certificate for three one-parameter families of solutions of a polynomial system; two programs, controls."""
import os,subprocess,sys,time,base64
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[v]='1'
W=os.path.dirname(os.path.abspath(__file__))+'/'; os.environ['QG_WORK']=W; F={}
for k,v in F.items(): os.makedirs(os.path.dirname(W+k),exist_ok=True); open(W+k,'wb').write(base64.b64decode(v))
D=W+'curves/p/'; T=time.time()
def chain(log,*cmds): return subprocess.Popen(['bash','-c',' ; '.join('echo "== %s"; %s -I %s 2>&1'%(c,sys.executable,D+c) for c in cmds)],cwd=D,stdout=open(D+log,'w'))
print(sys.version); chain('t.log','exact.py','prep.py table').wait(); print(open(D+'t.log').read()[-5000:],flush=True)
a=chain('a.log','certA.py 1','certA.py 2','certA.py 3','certA.py 1 eq','certA.py 2 eq','certA.py 3 eq','certA.py 1 dir','certA.py 2 dir','certA.py 3 dir','certA.py 1 link','certA.py 2 link','certA.py 3 link'); b=[chain('b%d.log'%i,'certB.py %d'%i) for i in (1,2,3)]
a.wait(); print(open(D+'a.log').read(),flush=True)
for i,x in enumerate(b): x.wait(); print(open(D+'b%d.log'%(i+1)).read(),flush=True)
c=[chain('c%d.log'%i,*('certB.py %d %s'%(i,k) for k in ('eq','tsign','dir'))) for i in (1,2,3)]
for i,x in enumerate(c): x.wait(); print(open(D+'c%d.log'%(i+1)).read(),flush=True)
print('RESULT all done %.0f s'%(time.time()-T))
