# Last job: reads the files of all parts and checks exactly (17 digits, no tolerance) that the cells cover 0.32 <= q <= 1 with the full widths. Standard library only.
# usage: complete.py DIR (zone_KIND_PART.txt, test.txt)  |  complete.py control   (lists with one fault must be rejected).    "LEFT ..." = missing or open
import sys, os, re, tempfile, shutil
from fractions import Fraction as F
KINDS=[("low",40,8,"0.3199999","0.6430"),("mid",36,4,"0.6430","0.6466"),("high",40,7,"0.6466","1.0000001")]     # name, cells, parts, range
TEST=["RESULT zone3 control PASSED","RESULT zone3 point PASSED","RESULT point PASSED","RESULT point control PASSED"]
def check(d,say=print):
    left=[]; allc=[]
    def lines(name):
        try: return open(os.path.join(d,name)).read().splitlines()
        except OSError: left.append("file %s is missing"%name); return []
    for kind,N,P,a,b in KINDS:
        cells={}
        for p in range(P):
            name="zone_%s_%d.txt"%(kind,p); L=lines(name); r=[x for x in L if x.startswith("RESULT")]; want="RESULT zone3 %s part %d of %d PASSED: %d cells, 0 open"%(kind,p,P,len(range(p,N,P)))
            if r!=[want]: left.append("%s: %s"%(name,r[:1] or "no result"))
            if any("OPEN" in x for x in L): left.append("%s: OPEN lines"%name)
            for x in L:
                w=x.split()
                if not w or w[0]!="CELL": continue
                i=int(w[2]); q0,q1,A,W=map(float,w[3:7])
                if w[1]!=kind or i%P!=p or i in cells or w[7]!="OK" or not re.search(r" open 0 ",x): left.append("%s: cell %s %s %s"%(name,w[1],w[2],w[7]))
                S=(F(q1)+F(48,100))**4
                if not(q0<q1 and F(A)>=S/10000 and F(W)>=S/5000): left.append("%s: cell %d, widths"%(name,i))
                cells[i]=(q0,q1)
        c=[cells.get(i) for i in range(N)]
        if None in c or len(cells)!=N: left.append("%s: %d of %d cells"%(kind,N-c.count(None),N)); continue
        if c[0][0]!=float(a) or c[-1][1]!=float(b): left.append("%s: end points"%kind)
        allc+=c
    if any(x[1]!=y[0] for x,y in zip(allc,allc[1:])): left.append("the cells do not join")
    if not allc or not(F(allc[0][0])<=F(32,100) and F(allc[-1][1])>=1): left.append("range")
    L=lines("test.txt")
    for t in TEST:
        if L.count(t)!=1: left.append("test.txt: "+t)
    if any(x.startswith("RESULT") and x not in TEST for x in L): left.append("test.txt: another RESULT line")
    for x in left[:25]: say("LEFT "+x)
    if allc: say("COMPLETE cells: %d of 116, q from %.17g to %.17g; left open: %d"%(len(allc),allc[0][0],allc[-1][1],len(left)))
    return not left
def artificial(d):
    for kind,N,P,a,b in KINDS:
        q0,q1=float(a),float(b); e=lambda i:q0 if i==0 else q1 if i==N else q0+(q1-q0)*i/N
        for p in range(P):
            out=[]
            for i in range(p,N,P): S=(e(i+1)+.48000001)**4; out.append("CELL %s %d %.17g %.17g %.17g %.17g OK | E2,E3 1 E1 1 T 1 open 0 steps 9 time 0.1"%(kind,i,e(i),e(i+1),1e-4*S,2e-4*S))
            out.append("RESULT zone3 %s part %d of %d PASSED: %d cells, 0 open"%(kind,p,P,len(out))); open(os.path.join(d,"zone_%s_%d.txt"%(kind,p)),"w").write("\n".join(out)+"\n")
    open(os.path.join(d,"test.txt"),"w").write("\n".join(TEST)+"\n")
def control():
    def edit(name,f):
        def g(d):
            n=os.path.join(d,name); s=open(n).read(); t=f(s); assert t!=s; open(n,"w").write(t)
        return g
    def number(k,f):                       # changes the number in column k of the first line
        def g(s): l,r=s.split("\n",1); w=l.split(" "); w[k]="%.17g"%f(float(w[k])); return " ".join(w)+"\n"+r
        return g
    faults=[("nothing",None,True),("a cell is missing",edit("zone_mid_2.txt",lambda s:s.split("\n",1)[1]),False),("an end point is moved by 2e-16",edit("zone_mid_1.txt",number(3,lambda x:x+2.3e-16)),False),
        ("a file is missing",lambda d:os.remove(os.path.join(d,"zone_high_6.txt")),False),("a cell is open",edit("zone_low_0.txt",lambda s:s.replace(" OK "," NOT ",1)),False),("a width is too small",edit("zone_low_3.txt",number(5,lambda x:x*.9999)),False),
        ("a failed part",edit("zone_high_0.txt",lambda s:s.replace("PASSED","FAILED")),False),("a cell twice",edit("zone_mid_0.txt",lambda s:s.split("\n",1)[0]+"\n"+s),False),("a failed control",edit("test.txt",lambda s:s.replace("control PASSED","control FAILED",1)),False)]
    bad=0
    for text,f,want in faults:
        d=tempfile.mkdtemp(); artificial(d); f and f(d); got=check(d,lambda x:None); shutil.rmtree(d); bad+=got!=want; print("%-35s %s"%(text,"as it must be" if got==want else "WRONG"))
    print("RESULT complete control","FAILED" if bad else "PASSED"); return 1 if bad else 0
if __name__=="__main__":
    if len(sys.argv)!=2: print("RESULT no command"); sys.exit(2)
    if sys.argv[1]=="control": sys.exit(control())
    g=check(sys.argv[1]); print("RESULT complete","PASSED" if g else "OPEN"); sys.exit(0 if g else 1)
