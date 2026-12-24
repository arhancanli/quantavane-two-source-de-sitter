# splits the points k/m that sampling.py needs for [lo,hi] into jobs of similar cost; prints for one job one line of labels per process
# usage: points.py lo hi m jobs index processes [chunk]
import sys, math
from fractions import Fraction as Fr
lo,hi=Fr(sys.argv[1]),Fr(sys.argv[2]); m,J,i,n=map(int,sys.argv[3:7]); w=math.ceil(1.7*m)
ks=list(range(math.floor(lo*m)-w,math.ceil(hi*m)+w+1)); cost=lambda k:(k/m/100)**4.8*150+(k/m/100)**2*10+2
load=[[0.,[]] for _ in range(J*n)]
for k in reversed(ks): b=min(load,key=lambda t:t[0]); b[0]+=cost(k); b[1].append(k)
for b in load[i*n:(i+1)*n]: print(' '.join(str(Fr(k,m)) for k in sorted(b[1])))
sys.stderr.write('%d points, estimated seconds per process %.0f\n'%(len(ks),max(b[0] for b in load)))
