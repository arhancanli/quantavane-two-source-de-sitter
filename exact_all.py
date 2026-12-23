# runs every case of the class analysis with rational arithmetic only (EXACT=1) and compares the summary with the expected one
import subprocess, sys, os, re
b0='17=0,20=0,21=0,42=0,45=0,50=0'
cases=[('A4',['0'],[(1,0,1)]),('A3+A1',['0'],[(0,0,0)]),('A2+2A1',['0'],[(0,0,0)]),('2A2+A1',['1','2'],None),('2A2',['3','6'],[(1,0,1),(1,0,1)]),('A2+A1',['0','2','0,2'],[(13,10,3),(10,5,5),(0,0,0)]),
('A2',['0;17=0,20=1,21=0,42=0,45=0,50=1','0;17=0,20=1,21=0,42=0,45=0,50=0','0;17=1,20=0,21=0,42=0,45=0,50=0'],[(1,0,1)]*3),('A2',['0;%s,2=0,7=0,23=0,26=0,29=0,32=0'%b0,'0;%s,2=1,7=0,23=0,26=0,29=0,32=0'%b0,'0;%s,2=1,7=0,23=0,26=0,29=1,32=0'%b0,'0,1'],[(1,0,1),(1,0,1),(0,0,0),(1,0,1)]),
('3A1',['0;7=0,10-11=0','0;7=0,10-11=-2','0;7=-2/3,10-11=2/3','0;7=-2/3,10-11=-2'],[(1,0,1),(1,1,0),(1,0,1),(1,0,1)])]
env=dict(os.environ,EXACT='1'); bad=0
for name,forms,exp in cases:
    r=subprocess.run([sys.executable,'uorb.py',name]+forms,capture_output=True,text=True,env=env); print(r.stdout,r.stderr[-800:]); got=[tuple(map(int,m)) for m in re.findall(r'families (\d+), scaled by the torus (\d+), left (\d+)',r.stdout)]
    ok=r.returncode==0 and len(got)==len(forms) and (exp is None or got==exp); bad+=not ok; print('CASE',name,'OK' if ok else 'MISMATCH',got,exp,flush=True)
print('ALL OK' if not bad else 'MISMATCHES %d'%bad); sys.exit(bad>0)
