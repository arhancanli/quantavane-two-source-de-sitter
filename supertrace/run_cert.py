#!/usr/bin/env python3
# Driver for cert.cpp (same folder). Needs g++ or clang++. Prints one summary; full output in cert_run.log. No network, no other files.
# usage: python3 run_cert.py [processes]     expected: about 0.5 to 1 core hour in total
import subprocess, sys, os, hashlib, time, shutil
from multiprocessing.pool import ThreadPool
here=os.path.dirname(os.path.abspath(__file__)); os.chdir(here); np=int(sys.argv[1]) if len(sys.argv)>1 else os.cpu_count()
cc=shutil.which("clang++") or shutil.which("g++"); subprocess.check_call([cc,"-O3","-march=native","-std=c++17","cert.cpp","-o","cert"])
log=open("cert_run.log","w"); t0=time.time()
def run(*a):
    r=subprocess.run(["./cert",*map(str,a)],capture_output=True,text=True); log.write(r.stdout+r.stderr); log.flush(); return r.stdout
print("source sha256",hashlib.sha256(open("cert.cpp","rb").read()).hexdigest()); print("compiler",subprocess.run([cc,"--version"],capture_output=True,text=True).stdout.splitlines()[0])
print("self test:\n"+run(9)); print("two-variable lemma:",run(5).strip()); c=run(2,0,1,600); print("control (must say FAILED):",c.strip().splitlines()[-1][-120:])
print("three-charge case:",run(1,0,1,1e6).strip()); P=256
with ThreadPool(np) as pool: out=pool.map(lambda i:run(0,i,P,1e6),range(P))
ok=sum("RESULT CERTIFIED" in o for o in out); leaves=sum(int(o.split("leaves ")[1].split()[0]) for o in out if "leaves " in o); mn=min(float(o.split("certified bound ")[1].split()[0]) for o in out if "certified bound " in o)
print("main case: %d of %d parts certified, %d accepted boxes, smallest certified bound %.3g, %.0f s"%(ok,P,leaves,mn,time.time()-t0)); print("RESULT","CERTIFIED" if ok==P else "FAILED")
